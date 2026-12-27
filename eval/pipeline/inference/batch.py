"""One batch in place of many requests: OpenAI's Batch API and Claude's Message Batches.

A batch holds the same requests as the normal API and costs half as much. The provider answers all of them together,
often within an hour and at most 24 hours later.
"""

from __future__ import annotations

from datetime import datetime, timezone
import json
import time

from .client import (
    InferenceError, _api_error, _api_options, _api_request, _api_result, _claude_request, _claude_result, _claude_sdk,
    _field,
)
from .config import InferenceConfig, digest

CHECK_S = 60  # The time between two looks at a batch.
SHOW_S = 600  # A waiting run shows at least this often that it is alive.
QUEUE_FULL = "token_limit_exceeded"  # OpenAI limits the tokens that wait in all batches of an account together.
QUEUE_S = 600
SMALLEST_PART = 10


class _Gone(Exception):
    """The provider no longer has the batch or its answers."""


class _QueueFull(Exception):
    """OpenAI has refused the whole batch, because too many tokens are waiting already."""


class BatchRefused(InferenceError):
    """OpenAI has refused the whole batch for another reason, before any request."""


def _request_error(code, status=None):
    """The error of one request in a batch. Its message can repeat the prompt, so only the code is kept."""
    metadata = {"backend": "api", "error_type": code}
    if isinstance(status, int):
        metadata["status_code"] = status
    if code in ("context_length_exceeded", "context_window_exceeded"):
        metadata["failure_category"] = "prompt_context_overflow"
        return InferenceError("API prompt exceeds the configured context limit", metadata=metadata)
    if code in ("expired", "batch_expired"):
        return InferenceError("The batch expired before the provider came to this request", metadata=metadata)
    return InferenceError(f"API request failed in the batch: {code}", metadata=metadata)


def _read(read, response, config):
    try:
        return read(response, config)
    except InferenceError as exc:
        return exc


class _Claude:
    def __init__(self, config):
        self.sdk, self.config = _claude_sdk(), config
        self.client = self.sdk.Anthropic(**_api_options(config))
        self.batches = self.client.messages.batches

    def request(self, prompt):
        # Requests of one batch can be more than five minutes apart, the normal lifetime of the cached rules.
        return _claude_request(self.config, prompt.system_prompt, prompt.user_prompt, cache_ttl="1h")

    def create(self, requests):
        return self.batches.create(requests=[
            {"custom_id": name, "params": request} for name, request in requests.items()]).id

    def look(self, batch_id):
        """Return the batch, its status and whether it has ended. Claude counts the answers only at the end."""
        batch = self.batches.retrieve(batch_id)
        return batch, batch.processing_status, batch.processing_status == "ended"

    def answers(self, batch):
        if not batch.results_url:
            raise _Gone  # Claude deletes the answers after 29 days.
        found = {}
        for row in self.batches.results(batch.id):
            result = row.result
            if result.type == "succeeded":
                found[row.custom_id] = _read(_claude_result, result.message, self.config)
            else:
                error = _field(_field(result, "error"), "error")
                found[row.custom_id] = _request_error(_field(error, "type") or result.type)
        return found


class _OpenAI:
    def __init__(self, config):
        import openai

        self.sdk, self.config = openai, config
        self.client = openai.OpenAI(**_api_options(config))

    def request(self, prompt):
        return _api_request(self.config, prompt.system_prompt, prompt.user_prompt)

    def create(self, requests):
        lines = "".join(json.dumps({"custom_id": name, "method": "POST", "url": "/v1/responses", "body": request}) + "\n"
                        for name, request in requests.items())
        file = self.client.files.create(file=("requests.jsonl", lines.encode("utf-8")), purpose="batch")
        return self.client.batches.create(input_file_id=file.id, endpoint="/v1/responses", completion_window="24h").id

    def look(self, batch_id):
        batch = self.client.batches.retrieve(batch_id)
        counts, status = batch.request_counts, batch.status
        if counts and counts.total:
            status += f", {counts.completed + counts.failed}/{counts.total} requests done"
        return batch, status, batch.status in {"completed", "failed", "expired", "cancelled"}

    def answers(self, batch):
        if batch.status == "failed":  # At its validation, before any request.
            errors = (batch.errors and batch.errors.data) or []
            codes = {error.code for error in errors}
            if QUEUE_FULL in codes:
                raise _QueueFull
            print(*(f"BATCH {batch.id}: {error.message}" for error in errors[:5]), sep="\n", flush=True)
            raise BatchRefused(", ".join(sorted(map(str, codes))) or "OpenAI gave no reason")
        found = {}
        for file_id in (batch.output_file_id, batch.error_file_id):
            text = self.client.files.content(file_id).content.decode("utf-8") if file_id else ""
            for line in filter(str.strip, text.split("\n")):
                row = json.loads(line)
                response = row.get("response") or {}
                body, status = response.get("body") or {}, response.get("status_code")
                if status == 200:
                    found[row["custom_id"]] = _read(_api_result, body, self.config)
                else:
                    error = row.get("error") or body.get("error") or {}
                    found[row["custom_id"]] = _request_error(error.get("code") or error.get("type") or "unknown", status)
        return found


def _patiently(provider, call, *args):
    """Repeat a look at the provider while the connection is down. A batch goes on without this computer."""
    while True:
        try:
            return call(*args)
        except (_Gone, _QueueFull, BatchRefused):
            raise
        except Exception as exc:
            status = getattr(exc, "status_code", None)
            if status == 404:
                raise _Gone from None
            passing = (status in {408, 409, 429} or status >= 500 if isinstance(status, int) else
                       # The answers of Claude are a stream, whose errors come from the HTTP library itself.
                       isinstance(exc, provider.sdk.APIConnectionError) or type(exc).__module__.startswith("http"))
            if not passing:
                raise _api_error(exc) from None
            print(f"BATCH The provider does not answer ({type(exc).__name__}). Next try in {CHECK_S} s", flush=True)
            time.sleep(CHECK_S)


def _wait(provider, batch_id):
    """Return the answers of a batch by request once it has ended."""
    started, shown, shown_at = time.monotonic(), None, 0.0
    while True:
        batch, status, ended = _patiently(provider, provider.look, batch_id)
        minutes = (time.monotonic() - started) / 60
        if ended or status != shown or time.monotonic() - shown_at >= SHOW_S:
            print(f"BATCH {batch_id} {status} after {minutes:.0f} min", flush=True)
            shown, shown_at = status, time.monotonic()
        if ended:
            return _patiently(provider, provider.answers, batch)
        time.sleep(CHECK_S)


def _open_batches(log, waiting):
    """The batches of stopped runs that hold requests of this one, the newest first."""
    rows = [json.loads(line) for line in log.read_text(encoding="utf-8").split("\n") if line] if log.is_file() else []
    closed = {row["batch"] for row in rows if "closed" in row}
    found, covered = [], set()
    for row in reversed(rows):
        if "requests" in row and row["batch"] not in closed:
            names = [name for name in row["requests"] if name in waiting and name not in covered]
            covered.update(names)
            if names:
                found.append((row["batch"], names))
    return found


def answer_in_batches(jobs, config: InferenceConfig, *, log, resume, finish):
    """Send the prompt of every (item, prompt) as one batch and call finish(item, answer, error, None) for each item.

    An item is a string that identifies its request. The file `log` lists every batch as soon as the provider has it.
    A stopped run thus finds its batch again (`resume`) and doesn't pay for the same requests twice.
    """
    if config.backend != "api":
        raise ValueError("a batch needs an OpenAI or Claude model")
    provider = (_Claude if config.provider == "anthropic" else _OpenAI)(config)

    def note(**row):
        log.parent.mkdir(parents=True, exist_ok=True)
        with log.open("a", encoding="utf-8", newline="\n") as stream:
            stream.write(json.dumps(row) + "\n")

    def now():
        return datetime.now(timezone.utc).isoformat()

    def send(names):
        try:
            batch_id = provider.create({name: waiting[name][1] for name in names})
        except Exception as exc:
            raise _api_error(exc) from None
        note(batch=batch_id, provider=config.provider, model=config.model, sent=now(), requests=names)
        print(f"BATCH {batch_id} sent with {len(names)} requests. Their answers come together, at most 24 hours from "
              "now. You can stop this run and repeat its command later to pick the batch up again", flush=True)
        return batch_id

    with provider.client:
        waiting = {}  # The name holds the whole request, so a saved batch can only answer exactly the same request.
        for item, prompt in jobs:
            request = provider.request(prompt)
            waiting[digest([item, request])] = item, request
        parts = _open_batches(log, waiting) if resume else []
        for batch_id, names in parts:
            print(f"BATCH {batch_id} picked up again for {len(names)} requests", flush=True)
        picked_up = {batch_id for batch_id, _ in parts}
        sent = {name for _, names in parts for name in names}
        if rest := [name for name in waiting if name not in sent]:
            parts.append((send(rest), rest))
        while parts:
            batch_id, names = parts.pop(0)
            batch_id = batch_id or send(names)
            try:
                answers = _wait(provider, batch_id)
            except BatchRefused:
                note(batch=batch_id, closed=now())
                raise
            except _Gone:
                if batch_id not in picked_up:  # Sending it once more could pay for it twice.
                    raise InferenceError(f"the provider does not find the new batch {batch_id}. "
                                         "Repeat the command later") from None
                print(f"BATCH {batch_id} is no longer available. Its requests are sent again", flush=True)
                parts.append((None, names))
            except _QueueFull:
                # Smaller batches fit, one after another. Below a certain size, other batches must be in the way.
                if len(names) > SMALLEST_PART:
                    print("BATCH OpenAI's limit of waiting tokens is exceeded. Sending two smaller batches", flush=True)
                    middle = len(names) // 2
                    parts[:0] = [(None, names[:middle]), (None, names[middle:])]
                else:
                    print(f"BATCH OpenAI's queue is full of other batches. Next try in {QUEUE_S // 60} min", flush=True)
                    time.sleep(QUEUE_S)
                    parts.insert(0, (None, names))
            else:
                missing = InferenceError("The batch ended without an answer to this request",
                                         metadata={"backend": "api"})
                for name in names:
                    answer = answers.get(name, missing)
                    answer.metadata["batch_id"] = batch_id
                    failed = isinstance(answer, InferenceError)
                    finish(waiting[name][0], None if failed else answer, answer if failed else None, None)
            note(batch=batch_id, closed=now())

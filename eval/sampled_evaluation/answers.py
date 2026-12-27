"""One saved model answer per theorem, reused whenever the same request comes up again."""

from __future__ import annotations

from datetime import datetime, timezone
from functools import partial

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import (
    append_jsonl, fingerprint, key, prompt_hash, repo_path,
)
from eval.pipeline.hol_light_to_isabelle.context_helpers.diagnostics import request_failure
from eval.pipeline.proof_transfer.llm import call_batched_models, call_draft_models

from .reuse import rows

IDENTITY = ("source", "theorem_id", "topic", "target_key")


def collect_answers(jobs, *, name, llm, concurrency, folders, output, batch=False):
    """Return one row per (record, prompt), in order, with the model's answer or the error of its request.

    An answer that a folder already holds in `name`.jsonl is reused. Every other prompt goes to the model once.
    A failed request leaves no answer, so the next run sends it again. `batch` sends all prompts together through
    the provider's batch API, whatever the concurrency.
    """
    path = output / f"{name}.jsonl"
    model = llm.to_metadata()
    requests = {}
    for record, prompt in jobs:
        digest = prompt_hash(prompt.system_prompt, prompt.user_prompt)
        row = {field: record[field] for field in IDENTITY}
        row.update(prompt_version=prompt.version, prompt_sha256=digest, model=model)
        requests[fingerprint([key(record), prompt.version, digest, model])] = (row, prompt)

    answers = {}
    for folder in folders:
        found = {row["fingerprint"]: row for row in rows(folder / f"{name}.jsonl")
                 if row.get("fingerprint") in requests and row.get("answer")}
        for stamp, row in found.items():
            if stamp not in answers:
                if folder != output:
                    append_jsonl(path, row)
                answers[stamp] = {**row, "reused_from": folder.relative_to(repo_path(".")).as_posix()}

    def finish(stamp, answer, error, seconds):
        row = {**requests[stamp][0], "fingerprint": stamp, "answer": "" if error else str(answer), "error": None,
               "response": getattr(error or answer, "metadata", {}), "duration_seconds": seconds and round(seconds, 3),
               "generated_at": datetime.now(timezone.utc).isoformat()}
        if error:
            row["error"] = request_failure(f"{type(error).__name__}: {error}", row["response"])
        append_jsonl(path, row)
        answers[stamp] = row
        print(f"{name.upper().removesuffix('S')} {'FAILED' if error else 'SAVED'} {row['topic']}/{row['target_key']}",
              flush=True)

    # A run that starts afresh has no folders to reuse.
    send = (partial(call_batched_models, log=output / "batches.jsonl", resume=output in folders) if batch
            else partial(call_draft_models, concurrency=concurrency))
    send([(stamp, prompt) for stamp, (_, prompt) in requests.items() if stamp not in answers], llm, finish=finish)
    return [answers[stamp] for stamp in requests]

"""Generate Isabelle2026 Sketches from saved Drafts or completed HOL Light proofs."""

from __future__ import annotations

import argparse
import asyncio
from contextlib import AsyncExitStack, contextmanager
import json
import time
from datetime import datetime, timezone

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import (
    LAB_REPO_ROOT, RESULTS_DIR, append_jsonl, fingerprint, key,
    prompt_hash, public_record, read_jsonl, repo_path, require_source, validate_layout,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.prompt import normalize_visible_content
from .input_contract import (cli_mode, MODES, envelope, clean_record, input_metadata, load_inputs,
                             validate_artifacts, normalize_proof, SKETCH_VALIDATOR_VERSION, draft_provenance,
                             output_path as native_output_path)
from .direct_sketch_prompt import build_direct_sketch_prompt, DIRECT_PROMPT_VERSION
from .export_dsp import DEFAULT_OUTPUT as DEFAULT_INPUT, export_record
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.sketch_prompt import (
    SKETCH_PROMPT_VERSION, build_sketch_prompt,
)
from eval.pipeline.proof_transfer.llm import (
    async_draft_model, call_batched_models, call_draft_model, resolve_model_config,
)
from eval.pipeline.inference.client import visible_text
from ...context_helpers.prompts import direct_prompt_version


DEFAULT_OUTPUT = native_output_path(None, results_dir=RESULTS_DIR, filename="sketches.jsonl", mode="draft")


def sketch_identity(record, mode, prompt_sha, model_metadata, sample_idx, *, input_fingerprint):
    return fingerprint({
        **envelope(mode), "target": key(record),
        "input": input_fingerprint, "prompt": prompt_sha,
        "model": model_metadata, "sample_idx": sample_idx,
        "sketch_validator_version": SKETCH_VALIDATOR_VERSION,
        "draft_provenance": draft_provenance(record) if mode == "draft" else None,
    })


def completed_generation(row, *, keep_rejections=False):
    if row.get("pipeline") != "v2-dsp" or row.get("sketch_validator_version") != SKETCH_VALIDATOR_VERSION:
        return False
    if row.get("sketch_error"):
        # A visible model answer that the guard refused is a real sample.
        # Transport failures have no answer and may be retried.
        return keep_rejections and bool(row.get("sketch_response_content"))
    return bool(row.get("isabelle_sketch"))


def validate_sketch_concurrency(concurrency, config):
    if type(concurrency) is not int or concurrency < 1:
        raise ValueError("sketch concurrency must be a positive integer")
    if concurrency > 1 and config.backend != "api":
        raise ValueError("parallel Sketch generation requires an OpenAI API profile")


def _store_response(result, response, read_answer=None):
    result["sketch_response"] = getattr(response, "metadata", {})
    # Retain final text and usage even if the guard refuses the Sketch.
    result["sketch_response_content"] = visible_text(response)
    body = normalize_visible_content(result["sketch_response_content"])
    result["isabelle_sketch"] = normalize_proof(read_answer(body) if read_answer else body, allow_hammer=True)
    result["sketch_error"], result["failure_category"] = None, None


def _sketch_failure(result, exc, *, category=None):
    result["isabelle_sketch"] = ""
    metadata = getattr(exc, "metadata", {})
    result.setdefault("sketch_response", metadata)
    result["sketch_error"] = f"{type(exc).__name__}: {exc}"
    result["failure_category"] = category or metadata.get("failure_category", "sketch_error")


@contextmanager
def _sketch_attempt(result, continue_on_error):
    result["sketch_generated_at"] = datetime.now(timezone.utc).isoformat()
    started = time.monotonic()
    try:
        yield
    except Exception as exc:
        if not continue_on_error:
            raise
        _sketch_failure(result, exc)
    finally:
        result["sketch_duration_seconds"] = round(time.monotonic() - started, 3)


async def _generate_async(jobs, config, concurrency, finish, continue_on_error, *,
                          worker_limit, on_sketch_ready, read_answer=None):
    sketch_slots = asyncio.Semaphore(concurrency)
    async with AsyncExitStack() as resources:
        generate = None

        async def process(result, prompt):
            if prompt is not None:
                async with sketch_slots:
                    with _sketch_attempt(result, continue_on_error):
                        response = await generate(system_prompt=prompt.system_prompt, user_prompt=prompt.user_prompt)
                        _store_response(result, response, read_answer)
                    finish(result)
            if on_sketch_ready is not None:
                await on_sketch_ready(result)

        pending = set()
        try:
            while True:
                while len(pending) < worker_limit:
                    job = next(jobs, None)
                    if job is None:
                        break
                    if job[1] is not None and generate is None:
                        generate = await resources.enter_async_context(async_draft_model(config))
                    # A theorem holds one slot through Sketch and, when supplied,
                    # its native check. The sketch semaphore limits only API calls.
                    pending.add(asyncio.create_task(process(*job)))
                if not pending:
                    break
                done, pending = await asyncio.wait(pending, return_when=asyncio.FIRST_COMPLETED)
                await asyncio.gather(*done)
        finally:
            for task in pending:
                task.cancel()
            if pending:
                await asyncio.gather(*pending, return_exceptions=True)


def generate_sketches(*, input_path: str = DEFAULT_INPUT, output_path: str | None = None,
                      topic: str | None = None, target_key: str | None = None,
                      limit: int | None = None, samples: int = 1,
                      model: str | None = None, reasoning_effort: str | None = None,
                      max_output_tokens: int | None = None, resume: bool = True,
                      continue_on_error: bool = True, dry_run: bool = False,
                      blocked_targets: dict | None = None,
                      prompt_builder=None, prompt_version: str | None = None,
                      expected_source: str = "babel-formal", llm_config=None,
                      default_output: str = DEFAULT_OUTPUT, sketch_source: str = "draft",
                      results_dir: str = RESULTS_DIR, concurrency: int = 1,
                      worker_limit: int | None = None, on_sketch_ready=None,
                      keep_rejections: bool = False, read_answer=None, batch: bool = False) -> int:
    """Generate sketches and optionally await a consumer after each saved sample.

    `read_answer` takes the Sketch out of an answer that is more than the Sketch itself.
    `batch` sends all requests together through the provider's batch API, whatever the concurrency.
    """
    if samples < 1:
        raise ValueError("samples must be positive")
    records = load_inputs(input_path, mode=sketch_source, topic=topic, target_key=target_key, limit=limit)
    require_source(records, expected_source)
    if prompt_builder is None and expected_source in {"hundred-theorems", "hol-most-match"}:
        import importlib
        dataset = "most_match_pipeline" if expected_source == "hol-most-match" else "hundred_theorems_pipeline"
        module = importlib.import_module("eval.pipeline.hol_light_to_isabelle." + dataset + ".v2_dsp." +
                                        ("direct_sketch_prompt" if sketch_source == "hol-light-proof" else "sketch_prompt"))
        prompt_builder = module.build_direct_sketch_prompt if sketch_source == "hol-light-proof" else module.build_sketch_prompt
        prompt_version = module.DIRECT_PROMPT_VERSION if sketch_source == "hol-light-proof" else module.SKETCH_PROMPT_VERSION
    builder = prompt_builder or (build_direct_sketch_prompt if sketch_source == "hol-light-proof" else build_sketch_prompt)
    version = prompt_version or (DIRECT_PROMPT_VERSION if sketch_source == "hol-light-proof" else SKETCH_PROMPT_VERSION)
    if not records:
        raise ValueError("no matching Sketch inputs")
    config = resolve_model_config(
        llm_config, model=model, reasoning_effort=reasoning_effort,
        max_output_tokens=max_output_tokens, dry_run=dry_run)
    validate_sketch_concurrency(concurrency, config)
    if worker_limit is None:
        worker_limit = concurrency
    if type(worker_limit) is not int or worker_limit < 1:
        raise ValueError("Sketch worker limit must be a positive integer")
    if on_sketch_ready is not None and config.backend != "api":
        raise ValueError("overlapping Sketch and Prove requires an OpenAI API profile")
    output_path = native_output_path(output_path, results_dir=results_dir, filename="sketches.jsonl",
                                     mode=sketch_source, config=config, records=records)
    if dry_run:
        preview = export_record(records[0], expected_source=expected_source, sketch_source=sketch_source)
        prompt = builder(preview)
        print(json.dumps({"llm_config": config.to_metadata(), "output_path": str(output_path),
            "selected_records": len(records), "samples": samples,
                          **envelope(sketch_source), "prompt_version": prompt.version,
                          "system_prompt": prompt.system_prompt,
                          "user_prompt": prompt.user_prompt}, indent=2))
        return 0
    output = repo_path(output_path)
    if output == repo_path(input_path):
        raise ValueError("exported input and Sketch output must be distinct")
    if output.is_file():
        validate_artifacts(read_jsonl(output_path), sketch_source)
    if not resume:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text("", encoding="utf-8")
    previous = read_jsonl(output_path) if resume and output.is_file() else []
    completed = {(row.get("sketch_fingerprint"), row.get("sketch_prompt_version")): row
                 for row in previous if completed_generation(row, keep_rejections=keep_rejections)}
    latest_sample = {(key(row), row["sample_idx"]): row for row in previous}
    model_metadata = config.to_metadata()
    written = 0

    def finish(result):
        nonlocal written
        append_jsonl(output_path, result)
        latest_sample[(key(result), result["sample_idx"])] = result
        written += 1
        print(f"DSP sketch {result['topic']}/{result['target_key']} sample={result['sample_idx']}", flush=True)

    def pending_jobs():
        for raw_record in records:
            try:
                record = export_record(raw_record, expected_source=expected_source, sketch_source=sketch_source)
            except ValueError as exc:
                record = {**clean_record(raw_record, sketch_source), **envelope(sketch_source), "input_error": str(exc)}
            input_category = "input_error"
            try:
                if blocked_targets and key(record) in blocked_targets:
                    blocked = blocked_targets[key(record)]
                    input_category = blocked.get("failure_category", "context_error") if isinstance(blocked, dict) else "context_error"
                    raise ValueError(blocked.get("error", str(blocked)) if isinstance(blocked, dict) else blocked)
                if record.get("pipeline") != "v2-dsp":
                    raise ValueError("use export_dsp before generating DSP sketches")
                metadata = input_metadata(record, sketch_source)
                prompt = builder(record)
                digest = prompt_hash(prompt.system_prompt, prompt.user_prompt)
                input_error = None
            except ValueError as exc:
                if not continue_on_error:
                    raise
                metadata, prompt, digest, input_error = {}, None, "", str(exc)
            sample_version = direct_prompt_version(record, version)
            for sample_idx in range(samples):
                identity = sketch_identity(record, sketch_source, digest, model_metadata, sample_idx,
                                           input_fingerprint=metadata.get("input_fingerprint"))
                generation = (identity, sample_version)
                if not input_error and generation in completed:
                    saved = completed[generation]
                    if latest_sample.get((key(record), sample_idx)) is not saved:
                        append_jsonl(output_path, public_record(saved))
                        latest_sample[(key(record), sample_idx)] = saved
                    yield saved, None
                    continue
                result = {**clean_record(record, sketch_source), **metadata, **envelope(sketch_source),
                          "sample_idx": sample_idx, "sketch_fingerprint": identity,
                          "sketch_prompt_version": sample_version,
                          "sketch_validator_version": SKETCH_VALIDATOR_VERSION,
                          "sketch_prompt_sha256": digest, "sketch_model": model_metadata}
                if input_error:
                    result["sketch_generated_at"] = datetime.now(timezone.utc).isoformat()
                    result["sketch_duration_seconds"] = 0.0
                    _sketch_failure(result, ValueError(input_error), category=input_category)
                    finish(result)
                yield result, prompt

    jobs = pending_jobs()
    if on_sketch_ready is None:
        jobs = (job for job in jobs if job[1] is not None)
    if batch:
        waiting = {result["sketch_fingerprint"]: (result, prompt) for result, prompt in jobs}

        def received(identity, answer, error, seconds):
            result, _ = waiting[identity]
            with _sketch_attempt(result, continue_on_error):
                if error is not None:
                    raise error
                _store_response(result, answer, read_answer)
            result["sketch_duration_seconds"] = seconds
            finish(result)

        call_batched_models([(identity, prompt) for identity, (_, prompt) in waiting.items()], config,
                            log=output.with_name("batches.jsonl"), resume=resume, finish=received)
    elif concurrency == 1 and on_sketch_ready is None:
        for result, prompt in jobs:
            with _sketch_attempt(result, continue_on_error):
                response = call_draft_model(system_prompt=prompt.system_prompt, user_prompt=prompt.user_prompt,
                                            config=config)
                _store_response(result, response, read_answer)
            finish(result)
    else:
        asyncio.run(_generate_async(jobs, config, concurrency, finish, continue_on_error,
                                    worker_limit=worker_limit, on_sketch_ready=on_sketch_ready,
                                    read_answer=read_answer))
    return written


def main(*, legacy: bool = False, default_input: str = DEFAULT_INPUT,
         default_output: str = DEFAULT_OUTPUT, prompt_builder=None, results_dir: str = RESULTS_DIR,
         prompt_version: str | None = None, expected_source: str = "babel-formal") -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected-root", help=f"Lab repo: {LAB_REPO_ROOT}")
    parser.add_argument("--sketch-source", choices=MODES,
                        help="Default: hol-light-proof; --drafts selects draft unless overridden")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--input")
    group.add_argument("--drafts")
    group.add_argument("--records")
    parser.add_argument("--output")
    parser.add_argument("--topic")
    parser.add_argument("--target-key")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--samples", type=int, default=1)
    parser.add_argument("--sketch-concurrency", type=int, default=1, help="Concurrent OpenAI Sketch requests")
    parser.add_argument("--llm-config", help="API or vLLM JSON profile; omitted means the existing API defaults.")
    parser.add_argument("--model", default=None)
    parser.add_argument("--reasoning-effort", default=None)
    parser.add_argument("--max-output-tokens", type=int, default=None)
    parser.add_argument("--no-resume", action="store_true")
    parser.add_argument("--fail-fast", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()
    args.sketch_source = cli_mode(args.sketch_source, drafts=getattr(args, "drafts", None))
    validate_layout(args.expected_root)
    if args.records and args.sketch_source != "hol-light-proof" or args.drafts and args.sketch_source != "draft":
        parser.error("--records requires hol-light-proof; --drafts requires draft")
    if args.sketch_source == "hol-light-proof" and not (args.records or args.input):
        parser.error("direct mode requires --records or --input")
    args.input = args.input or args.records or args.drafts or default_input
    chosen_config = resolve_model_config(
        args.llm_config, model=args.model, reasoning_effort=args.reasoning_effort,
        max_output_tokens=args.max_output_tokens, dry_run=args.dry_run)
    generate_sketches(input_path=args.input, output_path=args.output, topic=args.topic,
                      target_key=args.target_key, limit=args.limit, samples=args.samples,
                      model=args.model, reasoning_effort=args.reasoning_effort,
                      max_output_tokens=args.max_output_tokens, resume=not args.no_resume,
                      continue_on_error=not args.fail_fast, dry_run=args.dry_run, prompt_builder=prompt_builder,
        prompt_version=prompt_version, expected_source=expected_source,
        llm_config=chosen_config, default_output=default_output, results_dir=results_dir, sketch_source=args.sketch_source,
        concurrency=args.sketch_concurrency)


if __name__ == "__main__":
    main()

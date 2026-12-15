"""Fill DSP sketches and check completion in one native Isabelle2026 job."""

from __future__ import annotations

import argparse
import json
from dataclasses import replace
from functools import partial

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import (
    LAB_REPO_ROOT, RESULTS_DIR, fingerprint, key, read_jsonl,
    repo_path, require_source, validate_layout,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.checker import CHECKER_VERSION, Checker, verification_input
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.generate_sketch import DEFAULT_OUTPUT as DEFAULT_INPUT
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.runtime import DspConfig
from .parallel import add_parallel_arguments, parallel_options, plan_parallel, prepare_batch, completed_jobs
from .input_contract import (cli_mode, MODES, align_samples, envelope, load_inputs, output_path as native_output_path,
                             validate_artifacts, save_results)
from .proof_completion import ProofCompletion
from .completion_config import add_completion_arguments, resolve_completion


DEFAULT_OUTPUT = native_output_path(None, results_dir=RESULTS_DIR, filename="verified.jsonl", mode="draft")
DEFAULT_PROVE_OUTPUT = native_output_path(None, results_dir=RESULTS_DIR, filename="prove.jsonl", mode="draft")
_DEFAULT_PROVE = object()


def verification_cache(output, mode, *, resume):
    previous = read_jsonl(output) if repo_path(output).is_file() else []
    validate_artifacts(previous, mode)
    return {row.get("verify_fingerprint"): row for row in previous
            if resume and row.get("verified") and row.get("checker_version") == CHECKER_VERSION}


def verification_identity(record, config, backend, sketch_source, proof_completion):
    settings = {**envelope(sketch_source), "record": record, "backend": backend,
                "config": config.__dict__, "checker_version": CHECKER_VERSION}
    if proof_completion is not None:
        settings["proof_completion"] = proof_completion.metadata()
    return fingerprint(settings)


def check_sketch(record, *, config, backend, native_factory, results_dir, sketch_source,
                 completed, backend_error=None, proof_completion=None):
    identity = verification_identity(record, config, backend, sketch_source, proof_completion)
    if backend_error is None and identity in completed:
        return completed[identity]
    if backend_error is not None and not record.get("sketch_error"):
        result = {**verification_input(record, sketch_source), **envelope(sketch_source), "verified": False,
                  "prove_success": False, "verification_method": "isabelle2026_native_completion",
                  "checker_version": CHECKER_VERSION, "step_results": [],
                  "failure_category": "toolchain_error",
                  "verify_error": f"{type(backend_error).__name__}: {backend_error}"}
    else:
        result = Checker(config, results_dir=results_dir, native_factory=native_factory).check(
            record, backend_metadata=backend, proof_completion=proof_completion)
    result["verify_fingerprint"] = identity
    return result


def prove_sketches(*, config: DspConfig, input_path: str = DEFAULT_INPUT,
                   output_path: str | None = None, prove_output=_DEFAULT_PROVE,
                   topic: str | None = None, target_key: str | None = None,
                   limit: int | None = None, resume: bool = True,
                   expected: list[dict] | None = None,
                   expected_samples: int | None = None, results_dir: str = RESULTS_DIR,
                   expected_source: str = "babel-formal", sketch_source: str = "draft",
                   workers: int = 1, threads_per_worker: int | None = None,
                   memory_per_worker_gb: float = 4.0,
                   dependency_jobs: int | None = None, dependency_threads: int | None = None,
                   prepared_native=None, proof_completion: ProofCompletion | None = None,
                   cached_results=None) -> list[dict]:
    """Accept this run's prepared backend and worker factory after a context gate."""
    records = load_inputs(input_path, mode=sketch_source, artifacts=True, samples=True, topic=topic, target_key=target_key, limit=limit)
    records = align_samples(records, expected, expected_samples, mode=sketch_source)
    if not records:
        raise ValueError("no matching DSP Sketch records")
    require_source(records, expected_source)
    output_path = native_output_path(output_path, results_dir=results_dir, filename="verified.jsonl",
                                     mode=sketch_source, records=records)
    if prove_output is _DEFAULT_PROVE:
        prove_output = native_output_path(None, results_dir=results_dir, filename="prove.jsonl",
                                          mode=sketch_source, records=records)
    if repo_path(input_path) == repo_path(output_path) or prove_output and repo_path(input_path) == repo_path(prove_output):
        raise ValueError("Sketch/Prove input and verification outputs must be distinct")
    output = repo_path(output_path)
    completed = (cached_results if cached_results is not None and resume
                 else verification_cache(output, sketch_source, resume=resume))
    if prove_output and repo_path(prove_output).is_file():
        validate_artifacts(read_jsonl(prove_output), sketch_source)
    plan = plan_parallel(config, workers=workers, threads_per_worker=threads_per_worker,
                         memory_per_worker_gb=memory_per_worker_gb,
                         dependency_jobs=dependency_jobs, dependency_threads=dependency_threads)
    config = replace(config, threads=plan.threads_per_worker)
    print("Native parallelism: " + json.dumps(plan.metadata()), flush=True)
    native_factory = None
    try:
        valid = [r for r in records if not r.get("input_error") and not r.get("sketch_error")]
        if prepared_native is not None:
            backend, native_factory = prepared_native
        elif valid and (plan.workers > 1 or expected_source in {"hol-most-match", "hundred-theorems"}):
            config, backend, native_factory = prepare_batch(config, valid, plan)
        else:
            backend = config.metadata()
        backend_error = None
    except Exception as exc:
        backend, backend_error = None, exc
    check_one = partial(check_sketch, config=config, backend=backend, native_factory=native_factory,
                        results_dir=results_dir, sketch_source=sketch_source, completed=completed,
                        backend_error=backend_error, proof_completion=proof_completion)

    indexed = {}
    try:
        for index, result in completed_jobs(check_one, records, workers=plan.workers):
            indexed[index] = result
            record = records[index]
            print(f"DSP {'PASS' if result['verified'] else 'FAIL'} "
                  f"{record['topic']}/{record['target_key']} sample={record['sample_idx']}", flush=True)
            if len(indexed) % 10 == 0:
                save_results(output_path, [indexed[i] for i in sorted(indexed)], expected=expected,
                    expected_samples=expected_samples, preserve_unselected=resume, mode=sketch_source)
    finally:
        results = [indexed[i] for i in sorted(indexed)]
        if results:
            save_results(output_path, results, expected=expected, expected_samples=expected_samples,
                         preserve_unselected=resume, mode=sketch_source)
    if prove_output and repo_path(prove_output) != output:
        save_results(prove_output, results, expected=expected, expected_samples=expected_samples,
                     preserve_unselected=resume, mode=sketch_source)
    save_results(output_path, results, expected=expected, expected_samples=expected_samples,
                 preserve_unselected=resume, mode=sketch_source)
    return results


def main(*, default_input: str = DEFAULT_INPUT, default_output: str = DEFAULT_OUTPUT,
         default_prove_output: str = DEFAULT_PROVE_OUTPUT, results_dir: str = RESULTS_DIR,
         expected_source: str = "babel-formal") -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected-root", help=f"Lab repo: {LAB_REPO_ROOT}")
    parser.add_argument("--config", required=True)
    parser.add_argument("--sketch-source", choices=MODES,
                        help="Default: hol-light-proof; use draft for saved Draft-to-Sketch artifacts")
    parser.add_argument("--input")
    parser.add_argument("--output")
    parser.add_argument("--prove-output", default=_DEFAULT_PROVE)
    parser.add_argument("--topic")
    parser.add_argument("--target-key")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--no-resume", action="store_true")
    add_completion_arguments(parser, standalone=True)
    add_parallel_arguments(parser)
    if expected_source in {"hol-most-match", "hundred-theorems"}:
        parser.set_defaults(memory_per_worker_gb=12.0)
    args = parser.parse_args()
    args.sketch_source = cli_mode(args.sketch_source, drafts=getattr(args, "drafts", None))
    validate_layout(args.expected_root)
    if not args.input:
        if args.sketch_source == "hol-light-proof":
            parser.error("direct mode requires --input with saved direct sketches")
        args.input = default_input
    try:
        completion = resolve_completion(args)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    records = prove_sketches(
        proof_completion=completion, config=DspConfig.load(args.config), input_path=args.input, output_path=args.output,
        prove_output=args.prove_output, topic=args.topic, target_key=args.target_key,
        limit=args.limit, resume=not args.no_resume, results_dir=results_dir, expected_source=expected_source, sketch_source=args.sketch_source, **parallel_options(args))
    print(json.dumps({"targets": len({key(row) for row in records}),
                      "verified_samples": sum(bool(row["verified"]) for row in records)}, indent=2))


if __name__ == "__main__":
    main()

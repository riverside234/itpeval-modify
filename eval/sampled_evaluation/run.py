"""Sample one dataset and run the expanded HOL Light to Isabelle2026 workflow."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import random
import secrets
import time

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import (
    LAB_REPO_ROOT, fingerprint, key, read_jsonl, repo_path, require_source, validate_layout, write_jsonl,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.extract_hol_light import extract_records as extract_babel
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.preflight_storage import replace_file, write_json
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.completion_config import (
    DEFAULT_PROFILE, add_completion_arguments, resolve_completion,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search import NativeFailure
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.parallel import (
    MAX_WORKERS, add_parallel_arguments, parallel_options,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.runtime import DspConfig
from eval.pipeline.hol_light_to_isabelle.context_helpers.contracts import ContextConfig, context_arm
from eval.pipeline.hol_light_to_isabelle.context_helpers.datasets import DATASETS
from eval.pipeline.hol_light_to_isabelle.context_helpers.workflow import run_experiment, verification_directory
from eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.extract_hol_light import extract_records as extract_hundred
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.common import DATASET_ROOT
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.extract_hol_light import extract_records as extract_most_match
from eval.pipeline.proof_transfer.llm import resolve_model_config

from .export_theories import export_theories
from .failure_report import write_failure_report
from .reuse import SampleCache, sibling_samples
from .summary_report import write_report

EXTRACT = {
    "babel-formal": extract_babel,
    "hundred-theorems": extract_hundred,
    "most-match": extract_most_match,
}
CONFIGS = Path("eval/configs/hol_light_to_isabelle")
REPORTS = Path("eval-res")


def load_sample(run, *, dataset, count, seed):
    """Freeze a uniform sample of distinct extracted theorems without replacement."""
    inputs = run / "records.jsonl"
    manifest = run / "sample.json"
    spec = {"version": 1, "dataset": dataset, "count": count, "seed": seed}
    source = DATASETS[dataset].source
    if manifest.is_file():
        sample = json.loads(manifest.read_text(encoding="utf-8"))
        if not isinstance(sample, dict):
            raise ValueError(f"invalid sample manifest: {manifest}")
        records = read_jsonl(inputs)
        require_source(records, source)
        if (any(sample.get(name) != value for name, value in spec.items())
                or len(records) != count or len({key(row) for row in records}) != count
                or fingerprint(records) != sample.get("records_sha256")):
            raise ValueError(f"saved sample is inconsistent: {manifest}")
        return records, sample

    extracted = EXTRACT[dataset]()
    require_source(extracted, source)
    population = {key(row): row for row in extracted}
    if count > len(population):
        raise ValueError(f"requested {count} distinct targets, but {dataset} has {len(population)} extracted targets")
    # Request a fixed permutation. random.sample(population, k) can change
    # algorithms when k increases, so two different counts need not nest.
    order = random.Random(seed).sample(sorted(population), len(population))
    parent = None
    for other, size in sibling_samples(run, dataset, seed):
        # Preserve a frozen legacy cohort even if it used the old sampler.
        previous, saved = load_sample(other, dataset=dataset, count=size, seed=seed)
        prefix = list(map(key, previous))
        if saved["population"] == len(population) and all(item in population for item in prefix):
            seen = set(prefix)
            order = prefix + [item for item in order if item not in seen]
            parent = other.name
            break
    records = [population[identity] for identity in order[:count]]
    sample = {**spec, "population": len(population), "records_sha256": fingerprint(records),
              "sampling": "nested_v1", "parent_sample": parent}
    temporary = write_jsonl(inputs.with_suffix(".jsonl.tmp"), records)
    replace_file(temporary, inputs)
    write_json(manifest, sample)
    return records, sample


def native_config_path(dataset):
    if dataset == "most-match":
        return CONFIGS / "v2_dsp_most_match_2026.example.json"
    local = CONFIGS / "v2_dsp_2026.local.json"
    return local if repo_path(local).is_file() else CONFIGS / "v2_dsp_2026.example.json"


def run(args):
    validate_layout(args.expected_root)
    started = time.monotonic()
    seed = secrets.randbits(32) if args.seed is None else args.seed
    dataset = DATASETS[args.dataset]
    run_dir = repo_path(Path(dataset.results_dir) / "context_helpers" / "sampled" / f"n{args.count}-seed-{seed}")
    helper = ContextConfig.load(args.helper_config)
    arm = context_arm(mode="expand", native=False, cross_file=helper.cross_file)
    output = repo_path(run_dir / arm)
    use_completion = args.proof_completion and not args.inspect_only
    proof_output = verification_directory(output, use_completion)
    if use_completion and args.completion_llm_config != "sketch":
        profile = args.completion_llm_config
        name = "qwen4-xhigh"
        if profile and repo_path(profile) != repo_path(DEFAULT_PROFILE):
            name = fingerprint(json.loads(repo_path(profile).read_text(encoding="utf-8")))[:10]
        proof_output = output / f"proof-completion-{name}"
    suffix = "-inspection" if args.inspect_only else ("-staged" if args.staged else "")
    if use_completion:
        suffix += "-" + proof_output.name
    summary_path = repo_path(REPORTS / f"{args.dataset}-{run_dir.name}-{arm}{suffix}.md")
    sketch_limit = min(args.sketch_concurrency, args.workers)
    print(f"Sampling {args.count} {args.dataset} targets with seed {seed} in {run_dir}", flush=True)
    records, sample = load_sample(run_dir, dataset=args.dataset, count=args.count, seed=seed)

    summary, outcomes, llm, error, status = None, [], None, None, 0
    completion = cache = None
    try:
        if args.inspect_only:
            native = None
        else:
            native = DspConfig.load(args.config or native_config_path(args.dataset))
            llm = resolve_model_config(args.llm_config, default_effort="high")
            completion = resolve_completion(args, llm)
            cache = SampleCache(output, proof_output, sample, resume=not args.no_resume)
        summary = run_experiment(records, output=output, arm=arm, helper_config=helper, dataset_root=DATASET_ROOT,
                                 inspect_only=args.inspect_only, native_config=native, llm=llm,
                                 parallel=parallel_options(args), sketch_concurrency=sketch_limit,
                                 overlap=not args.staged, resume=not args.no_resume, proof_completion=use_completion,
                                 completion=completion, sample_cache=cache)
        if args.inspect_only:
            status = int(summary["blocked_targets"] > 0)
        else:
            outcomes = read_jsonl(proof_output / "outcomes.jsonl")
            if len(outcomes) != len(records) or {tuple(row["target"]) for row in outcomes} != {key(row) for row in records}:
                raise ValueError("verification outcomes do not match the saved sample")
    except KeyboardInterrupt:
        status, error = 130, "Interrupted. Reuse this seed to resume."
    except (ImportError, OSError, ValueError, RuntimeError) as exc:
        description = str(exc).partition("\n")[0][:500]
        status, error = 1, f"{type(exc).__name__}. {description}"
    if error and summary_path.exists():
        # A failed invocation must not replace an earlier completed report.
        summary_path = summary_path.with_name(summary_path.stem + "-stopped.md")
    failure_path = repo_path(summary_path.parent / "failure" / summary_path.name)
    write_failure_report(failure_path, output=proof_output, total=len(records), outcomes=outcomes,
                         inspect_only=args.inspect_only, error=error)
    write_report(summary_path, sample=sample, arm=arm, output=proof_output, duration=time.monotonic() - started,
                 summary=summary if error is None else None, outcomes=outcomes, llm=llm,
                 workers=args.workers, concurrency=sketch_limit, error=error)
    print(f"Summary written to {summary_path}", flush=True)
    print(f"Failure summary written to {failure_path}", flush=True)
    if error:
        print(error, flush=True)
    if not status and not args.inspect_only and args.export_theories:
        try:
            theories = export_theories(proof_output / "verified.jsonl", args.export_theories, config=native)
        except (KeyError, OSError, ValueError, NativeFailure) as exc:
            print(f"Isabelle theory export failed: {exc}", flush=True)
            return 1
        print(f"Exported {len(theories)} Isabelle theories to {repo_path(args.export_theories)}", flush=True)
    return status


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dataset", choices=DATASETS, required=True)
    parser.add_argument("--count", type=int, default=50, help="Number of distinct extracted targets")
    parser.add_argument("--seed", type=int, help="Sampling seed. A seed is generated and saved when omitted.")
    parser.add_argument("--expected-root", help=f"Lab repo {LAB_REPO_ROOT}")
    parser.add_argument("--config", help="Native Isabelle2026 JSON config")
    parser.add_argument("--llm-config", default="eval/configs/inference/api.example.json", help="Sketch inference profile")
    parser.add_argument("--helper-config", help="Mode B selection settings JSON")
    parser.add_argument("--sketch-concurrency", type=int, default=8, help="Maximum in-flight Sketch requests")
    add_completion_arguments(parser)
    parser.add_argument("--staged", action="store_true", help="Finish all Sketch requests before Isabelle proof checking")
    parser.add_argument("--no-resume", action="store_true", help="Regenerate Sketches and recheck proofs for the saved sample")
    parser.add_argument("--inspect-only", action="store_true", help="Sample and inspect references offline")
    parser.add_argument("--export-theories", metavar="DIR", help="Export passed proofs as Isabelle/jEdit theories")
    add_parallel_arguments(parser, worker_help="Shared Sketch and Isabelle worker limit (default 55)")
    parser.set_defaults(workers=55, memory_per_worker_gb=None)
    args = parser.parse_args()
    if args.count < 1 or args.seed is not None and args.seed < 0:
        parser.error("--count must be positive and --seed must be nonnegative")
    if not 1 <= args.workers <= MAX_WORKERS:
        parser.error(f"--workers must be between 1 and {MAX_WORKERS}")
    if args.completion_concurrency is not None and args.completion_concurrency < 1:
        parser.error("--completion-concurrency must be positive")
    if not args.proof_completion and (args.completion_llm_config or args.completion_concurrency):
        parser.error("completion settings require --proof-completion")
    if args.sketch_concurrency < 1:
        parser.error("--sketch-concurrency must be positive")
    if args.inspect_only and args.export_theories:
        parser.error("--export-theories needs a completed verification run")
    if args.memory_per_worker_gb is None:
        args.memory_per_worker_gb = 4.0 if args.dataset == "babel-formal" else 12.0
    try:
        return run(args)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    raise SystemExit(main())

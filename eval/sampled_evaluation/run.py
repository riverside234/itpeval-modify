"""Sample one dataset and run the expanded HOL Light to Isabelle2026 workflow or a comparison experiment."""

from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import random
import secrets
import time
import traceback

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import (
    LAB_REPO_ROOT, fingerprint, key, read_jsonl, repo_path, require_source, validate_layout, write_jsonl,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.extract_hol_light import extract_records as extract_babel
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.preflight_storage import replace_file, write_json
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.completion_config import (
    add_completion_arguments, prover_name, resolve_completion,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search import NativeFailure, already_loaded
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.parallel import (
    MAX_WORKERS, add_parallel_arguments, parallel_options,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.runtime import DspConfig
from eval.pipeline.hol_light_to_isabelle.context_helpers.contracts import ContextConfig, context_arm
from eval.pipeline.hol_light_to_isabelle.context_helpers.datasets import DATASETS
from eval.pipeline.hol_light_to_isabelle.context_helpers.diagnostics import stop_reason
from eval.pipeline.hol_light_to_isabelle.context_helpers.workflow import run_experiment, verification_directory
from eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.extract_hol_light import extract_records as extract_hundred
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.common import DATASET_ROOT
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.context import theory_header
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.extract_hol_light import extract_records as extract_most_match
from eval.pipeline.proof_transfer.llm import DEFAULT_DRAFT_MODEL, DEFAULT_REASONING_EFFORT, resolve_model_config

from .direct_translation import run_direct_translation
from .draft import DraftStage, draft_arm
from .export_theories import export_theories
from .failure_report import write_failure_report
from .finished_proof import FINISHED_PROOFS
from .original_dsp import OriginalDsp
from .reuse import SampleCache, sibling_samples
from .summary_report import write_report

EXTRACT = {
    "babel-formal": extract_babel,
    "hundred-theorems": extract_hundred,
    "most-match": extract_most_match,
}
# Every experiment evaluates the sample that --dataset, --count and --seed name.
EXPERIMENTS = {
    "sketch": "the pipeline (default)",
    "draft": "the pipeline with a mathematical Draft between the HOL Light proof and the Sketch",
    "dsp": "the original Draft, Sketch, and Prove from the Isabelle statement and its definitions, with this "
           "pipeline's search",
    "atp": "one request for the proof of the Isabelle statement, given with its definitions, without search",
    "itpeval": "ITPEval's one-step translation without context, Sketch or search",
    "itpeval-statement": "ITPEval's translation of the proof for the given Isabelle statement and context",
}
# The first prompts of these two showed the statement alone. The results of the second ones have their own folders
# and reports, so that the earlier results stay as they are.
REVISED = {"dsp": "dsp-p2", "atp": "atp-p2"}
UNUSED_OPTIONS = {
    "dsp": ("helper_config", "proof_completion"),
    "atp": ("helper_config", "proof_completion"),
    "itpeval": ("helper_config", "proof_completion", "staged", "export_theories"),
    "itpeval-statement": ("proof_completion",),
}
# The choices of --model. All use the default thinking level, because their profiles name none.
MODELS = {
    DEFAULT_DRAFT_MODEL: "eval/configs/inference/api.example.json",
    "claude-sonnet-5-5": "eval/configs/inference/claude_sonnet_5_5.example.json",
}
# No experiment samples these theorems. Each uses most of a very long HOL Light file, so that ITPEval's request
# would hold 640,000 to 936,000 characters.
TOO_LONG = {
    ("053_pi_is_transcendental", "transcendental_pi"),
    ("056_the_hermite-lindemann_transcendence_theorem", "Hermite_Lindemann_aux4"),
    ("056_the_hermite-lindemann_transcendence_theorem", "Hermite_Lindemann'"),
}
CONFIGS = Path("eval/configs/hol_light_to_isabelle")
REPORTS = Path("eval-res")


def evaluable_targets(extracted):
    """Leave out targets whose own theory Isabelle already loads with its proofs."""
    population, excluded = {}, Counter()
    for row in extracted:
        theory, imports = theory_header(row["isabelle_theory_template"])
        if already_loaded(theory, imports):
            excluded[theory] += 1
        else:
            population[key(row)] = row
    return population, dict(excluded)


def read_sample(run, spec):
    manifest = run / "sample.json"
    sample = json.loads(manifest.read_text(encoding="utf-8"))
    if not isinstance(sample, dict):
        raise ValueError(f"invalid sample manifest: {manifest}")
    records = read_jsonl(run / "records.jsonl")
    require_source(records, DATASETS[spec["dataset"]].source)
    if (any(sample.get(name) != value for name, value in spec.items())
            or len(records) != spec["count"] or len({key(row) for row in records}) != spec["count"]
            or fingerprint(records) != sample.get("records_sha256")):
        raise ValueError(f"saved sample is inconsistent: {manifest}")
    return records, sample


def write_sample(run, records, sample):
    # Another experiment may be saving the same sample at this moment, so give each process its own files.
    for name, write, value in (("records.jsonl", write_jsonl, records), ("sample.json", write_json, sample)):
        temporary = run / f"{name}.{os.getpid()}.tmp"
        write(temporary, value)
        replace_file(temporary, run / name)


def resume_sample(run, extracted, spec):
    """Keep a saved cohort and bring its records up to date with the extraction."""
    records, sample = read_sample(run, spec)
    current = {key(row): row for row in extracted}
    missing = ["/".join(key(row)[2:]) for row in records if key(row) not in current]
    if missing:
        raise ValueError(f"the saved sample {run.name} has {len(missing)} targets that are no longer extracted or sampled "
                         f"({', '.join(missing[:5])}{', ...' if len(missing) > 5 else ''}). "
                         f"Choose another --seed or --count, or move {run} away to draw a new sample")
    latest = [current[key(row)] for row in records]
    if fingerprint(latest) != sample["records_sha256"]:
        changed = sum(fingerprint(new) != fingerprint(old) for new, old in zip(latest, records))
        print(f"The extraction changed. Updating {changed} of {len(records)} saved records", flush=True)
        records, sample = latest, {**sample, "records_sha256": fingerprint(latest)}
        write_sample(run, records, sample)
    return records, sample


def load_sample(run, *, dataset, count, seed):
    """Freeze a uniform sample of distinct evaluable theorems without replacement."""
    spec = {"version": 1, "dataset": dataset, "count": count, "seed": seed}
    extracted = EXTRACT[dataset]()
    require_source(extracted, DATASETS[dataset].source)
    if (run / "sample.json").is_file():
        return resume_sample(run, [row for row in extracted if key(row)[2:] not in TOO_LONG], spec)

    population, excluded = evaluable_targets(extracted)
    too_long = sorted(identity[3] for identity in population if identity[2:] in TOO_LONG)
    # Request a fixed permutation. random.sample(population, k) can change
    # algorithms when k increases, so two different counts need not nest.
    # Drop the long theorems afterwards, so that a seed keeps its other theorems.
    order = [identity for identity in random.Random(seed).sample(sorted(population), len(population))
             if identity[2:] not in TOO_LONG]
    available = set(order)
    if count > len(order):
        message = (f"requested {count} distinct targets, but {dataset} has {len(order)}. "
                   "A target needs the same theorem in the HOL Light file and in its paired Isabelle file")
        if excluded:
            message += (f". Another {sum(excluded.values())} pairs cannot be checked in isolation, because Isabelle "
                        f"already loads their theory with its proofs ({', '.join(sorted(excluded))})")
        if too_long:
            message += f". The proofs of {', '.join(too_long)} are too long for a model request"
        raise ValueError(message)
    parent = None
    for other, saved in sibling_samples(run, dataset, seed):
        if saved.get("population") not in {len(order), len(population)}:
            continue  # Drawn from another population, so it cannot be a prefix of this one.
        # Preserve a frozen legacy cohort even if it used the old sampler.
        previous, _ = read_sample(other, {**spec, "count": saved["count"]})
        prefix = list(map(key, previous))
        if available.issuperset(prefix):
            seen = set(prefix)
            order = prefix + [item for item in order if item not in seen]
            parent = other.name
            break
    records = [population[identity] for identity in order[:count]]
    sample = {**spec, "population": len(order), "records_sha256": fingerprint(records),
              "sampling": "nested_v1", "parent_sample": parent}
    if excluded:
        sample["excluded"] = excluded
    if too_long:
        sample["too_long"] = too_long
    write_sample(run, records, sample)
    return records, sample


def experiment_arm(experiment, context):
    """The name of an experiment in its results. The first two are named after the way they select their context."""
    return {"sketch": context, "draft": draft_arm(context)}.get(experiment, experiment)


def experiment_folder(experiment, context):
    return REVISED.get(experiment, experiment_arm(experiment, context))


def results_folder(name, model):
    """The default model has the plain folder names. Every other choice of --model has its own folders."""
    return name if model == DEFAULT_DRAFT_MODEL or model not in MODELS else f"{name}-{model}"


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
    context = context_arm(mode="expand", native=False, cross_file=helper.cross_file)
    arm = experiment_arm(args.experiment, context)
    profile = args.llm_config or MODELS[args.model]
    folder = experiment_folder(args.experiment, context)  # An inspection is the same for every model.
    if not args.inspect_only:
        model = resolve_model_config(profile, dry_run=True)
        if args.batch and model.backend != "api":
            raise ValueError(f"--batch needs an OpenAI or Claude model, and {model.model} runs on a local server")
        folder = results_folder(folder, model.model)
    output = repo_path(run_dir / folder)
    use_completion = args.proof_completion and not args.inspect_only
    proof_output = verification_directory(output, use_completion)
    if use_completion and args.completion_llm_config != "sketch":
        proof_output = output / f"proof-completion-{prover_name(args.completion_llm_config)}"
    suffix = "-inspection" if args.inspect_only else ("-staged" if args.staged else "")
    if use_completion:
        suffix += "-" + proof_output.name
    summary_path = repo_path(REPORTS / f"{args.dataset}-{run_dir.name}-{folder}{suffix}.md")
    sketch_limit = min(args.sketch_concurrency, args.workers)
    print(f"Sampling {args.count} {args.dataset} targets with seed {seed} in {run_dir}", flush=True)
    records, sample = load_sample(run_dir, dataset=args.dataset, count=args.count, seed=seed)
    sample_id = fingerprint([key(row) for row in records])[:12]
    print(f"Sample {sample_id} (the same for every experiment)", flush=True)

    summary, outcomes, llm, error, status = None, [], None, None, 0
    completion = cache = stage = None
    try:
        if args.inspect_only:
            native = None
        else:
            native = DspConfig.load(args.config or native_config_path(args.dataset))
            llm = resolve_model_config(profile)
            print(f"Model {llm.model}, thinking level {llm.reasoning_effort}" + ", Batch API" * args.batch, flush=True)
            completion = resolve_completion(args, llm)
            # ITPEval builds whole theories. The other experiments share their context checks, also earlier ones.
            shared = dict.fromkeys(name_of(name, context) for name_of in (experiment_folder, experiment_arm)
                                   for name in EXPERIMENTS if name != "itpeval")
            cache = SampleCache(output, proof_output, sample, resume=not args.no_resume,
                                context_arms=[results_folder(name, model) for name in shared for model in MODELS])
        if args.experiment == "itpeval":
            summary = run_direct_translation(records, output=output, folders=cache.dirs if cache else [], config=native,
                                             llm=llm, parallel=parallel_options(args), concurrency=sketch_limit,
                                             inspect_only=args.inspect_only, batch=args.batch)
        else:
            if args.experiment in ("draft", "dsp"):
                options = dict(llm=llm, concurrency=sketch_limit, folders=cache.dirs, output=proof_output,
                               batch=args.batch)
                stage = (DraftStage(dataset, context, max_prompt_chars=helper.max_prompt_chars, **options)
                         if args.experiment == "draft" else OriginalDsp(dataset, records, **options))
            elif args.experiment in FINISHED_PROOFS:
                stage = FINISHED_PROOFS[args.experiment](dataset, records)
            summary = run_experiment(records, output=output, arm=context, helper_config=helper,
                                     dataset_root=DATASET_ROOT, inspect_only=args.inspect_only, native_config=native,
                                     llm=llm, parallel=parallel_options(args), sketch_concurrency=sketch_limit,
                                     overlap=not args.staged, resume=not args.no_resume,
                                     proof_completion=use_completion, completion=completion, sample_cache=cache,
                                     stage=stage, batch=args.batch)
        if args.inspect_only:
            status = int(summary["blocked_targets"] > 0)
        else:
            outcomes = read_jsonl(proof_output / "outcomes.jsonl")
            if len(outcomes) != len(records) or {tuple(row["target"]) for row in outcomes} != {key(row) for row in records}:
                raise ValueError("verification outcomes do not match the saved sample")
    except KeyboardInterrupt:
        status, error = 130, "Interrupted. Reuse this seed to resume."
    except Exception as exc:
        if not isinstance(exc, (ImportError, OSError, ValueError, RuntimeError)):
            traceback.print_exc()  # Not a setup or input problem. Keep the full trace.
        status, error = 1, stop_reason(exc)
    if error and summary_path.exists():
        # A failed invocation must not replace an earlier completed report.
        summary_path = summary_path.with_name(summary_path.stem + "-stopped.md")
    failure_path = repo_path(summary_path.parent / "failure" / summary_path.name)
    write_failure_report(failure_path, output=proof_output, total=len(records), outcomes=outcomes,
                         inspect_only=args.inspect_only, error=error)
    write_report(summary_path, sample=sample, sample_id=sample_id, arm=arm, output=proof_output,
                 duration=time.monotonic() - started, summary=summary if error is None else None, outcomes=outcomes,
                 llm=llm, workers=args.workers, concurrency=sketch_limit, batch=args.batch, error=error)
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
    parser.add_argument("--count", type=int, default=50, help="Number of distinct evaluable targets")
    parser.add_argument("--seed", type=int, help="Sampling seed. A seed is generated and saved when omitted.")
    parser.add_argument("--experiment", choices=EXPERIMENTS, default="sketch",
                        help="; ".join(f"{name} = {text}" for name, text in EXPERIMENTS.items()))
    parser.add_argument("--expected-root", help=f"Lab repo {LAB_REPO_ROOT}")
    parser.add_argument("--config", help="Native Isabelle2026 JSON config")
    model = parser.add_mutually_exclusive_group()
    model.add_argument("--model", choices=MODELS, default=DEFAULT_DRAFT_MODEL,
                       help=f"API model of all requests, with {DEFAULT_REASONING_EFFORT} thinking "
                            "(default %(default)s). Its key comes from eval/.env")
    model.add_argument("--llm-config", metavar="PROFILE", help="JSON inference profile to use instead of --model")
    parser.add_argument("--helper-config", help="Mode B selection settings JSON")
    parser.add_argument("--sketch-concurrency", type=int, default=8,
                        help="Maximum model requests in flight. No effect on batched requests")
    parser.add_argument("--batch", action="store_true",
                        help="Send the requests through the provider's batch API, which costs half as much and can take "
                             "up to 24 hours. Proof completion stays on the normal API")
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
    if args.inspect_only and args.batch:
        parser.error("--inspect-only sends no requests, so it does not use --batch")
    if args.inspect_only and args.export_theories:
        parser.error("--export-theories needs a completed verification run")
    if args.inspect_only and args.experiment in ("draft", "dsp"):
        parser.error("the Draft experiment selects the same references as --experiment sketch. Inspect that one"
                     if args.experiment == "draft" else "--experiment dsp shows the same definitions as "
                     "--experiment atp. Inspect that one")
    unused = [name for name in UNUSED_OPTIONS.get(args.experiment, ()) if getattr(args, name)]
    if unused:
        parser.error(f"--experiment {args.experiment} does not use "
                     + ", ".join("--" + name.replace("_", "-") for name in unused))
    if args.memory_per_worker_gb is None:
        args.memory_per_worker_gb = 4.0 if args.dataset == "babel-formal" else 12.0
    try:
        return run(args)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    raise SystemExit(main())

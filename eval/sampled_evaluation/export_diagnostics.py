"""Extract the evidence for prompt work from a sampled run into a small tracked file.

    python -m eval.sampled_evaluation.export_diagnostics hundred-theorems-n325-seed-42-expand

Give the name of the run's report in eval-res, the options that started the run
(--count 325 --seed 42), or its verified.jsonl with --verified. The export has one JSON line per target. Every target keeps its
Sketch, the Sketch commands that failed, its tokens and its times. Failed
targets also keep the source proof, the helper lemmas and Isabelle references
from the prompt, the open goal and each search attempt. A target that was
already in a smaller sample of the same seed names it in earlier_samples.
Backend metadata, hashes, theory templates and successful steps are left out,
and absolute folder paths are removed.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import key, repo_path, write_jsonl
from eval.pipeline.hol_light_to_isabelle.context_helpers.contracts import context_arm
from eval.pipeline.hol_light_to_isabelle.context_helpers.datasets import DATASETS
from eval.pipeline.hol_light_to_isabelle.context_helpers.prompts import BUNDLE_FIELD

from .reuse import rows, sibling_samples
from .run import DEFAULT_DRAFT_MODEL, EXPERIMENTS, MODELS, experiment_folder, results_folder

DEFAULT_DIR = "eval-res/failure"
SUFFIX = "-diagnostics.jsonl"
RUN_NAME = re.compile(rf"({'|'.join(map(re.escape, DATASETS))})-(n\d+-seed-\d+)-(.+)")
STATEMENT_FIELDS = ("isabelle_statement", "isabelle_proof_prefix", "hol_light_statement")
RESULT_FIELDS = ("sketch_prompt_version", "sketch_error", "failure_category", "isabelle_sketch",
                 "isabelle_translation", "search_summary", "verify_duration_seconds")
FAILURE_FIELDS = ("hol_light_proof", "draft", "failed_obligation", "proof_completion")
USAGE_FIELDS = ("input_tokens", "cached_tokens", "output_tokens", "sketch_s", "translation_s", "verify_s")
STEP_FIELDS = ("mode", "line", "source_state", "duration_seconds", "timeout_scope", "repair_reason", "repair_from",
               "command")
COMMAND_CHARS = 2000
ERROR_CHARS = 3000
CANDIDATE_CHARS = 400  # The proof methods tried on one gap mostly repeat the same goal.
ABSOLUTE_FOLDER = re.compile(r"(?<![\w./])(?:/(?:data|home|mnt|tmp|root|Users|var|opt)|[A-Za-z]:[\\/])"
                             r"(?:[^\s\"'<>|:]*[\\/])")


def _clip(text, limit):
    return text if len(text) <= limit else text[:limit] + f" ... [{len(text) - limit} characters cut]"


def _without_paths(value):
    if isinstance(value, str):
        return ABSOLUTE_FOLDER.sub("", value)
    if isinstance(value, list):
        return [_without_paths(item) for item in value]
    if isinstance(value, dict):
        return {name: _without_paths(item) for name, item in value.items()}
    return value


def _failed_steps(record):
    steps = []
    for step in record.get("step_results") or ():
        # A verified target needs only the Sketch commands that search replaced.
        if step.get("success") or record.get("verified") and step.get("mode") != "search":
            continue
        row = {name: step[name] for name in STEP_FIELDS if step.get(name) not in (None, "")}
        row["command"] = _clip(row.get("command", ""), COMMAND_CHARS)
        limit = (CANDIDATE_CHARS if step.get("mode") in {"heuristic", "normalization", "facts", "remaining_goals",
                                                         "simplification"}
                 else ERROR_CHARS)
        row["error"] = _clip(step.get("error") or "", limit)
        steps.append(row)
    return steps


def diagnostic(record, outcome=None, earlier=()):
    verified = record.get("verified") is True
    fields = STATEMENT_FIELDS + RESULT_FIELDS + (() if verified else FAILURE_FIELDS)
    result = {"target": list(key(record)), "sample_idx": record.get("sample_idx", 0), "verified": verified}
    if earlier:
        result["earlier_samples"] = list(earlier)
    result.update((name, record[name]) for name in fields if record.get(name) not in (None, "", [], {}))
    # outcomes.jsonl is written last, so a resumed run can still hold the outcomes of its previous invocation.
    if outcome and all(outcome.get(name) == record.get(name) for name in ("verified", "failure_category")):
        result["usage"] = {name: outcome[name] for name in USAGE_FIELDS if outcome.get(name) is not None}
    if not verified:
        helpers = (record.get(BUNDLE_FIELD) or {}).get("helpers")
        if helpers:  # Their proofs are in the dataset.
            result["helper_lemmas"] = [{name: helper[name] for name in ("name", "statement")} for helper in helpers]
        references = record.get("isabelle_prompt_context")
        if references:
            result["isabelle_references"] = references
        if record.get("verify_error"):
            result["error"] = _clip(record["verify_error"], ERROR_CHARS)
        if not record.get("isabelle_sketch") and record.get("sketch_response_content"):
            result["sketch_response_content"] = record["sketch_response_content"]
    result["failed_steps"] = _failed_steps(record)
    return _without_paths(result)


def sample_folder(dataset, sample):
    return repo_path(Path(DATASETS[dataset].results_dir) / "context_helpers" / "sampled" / sample)


def run_results(*, dataset, count, seed, experiment="sketch", model=DEFAULT_DRAFT_MODEL):
    """The verified.jsonl of the run that these options of eval.sampled_evaluation.run started."""
    context = context_arm(mode="expand", native=False, cross_file=False)
    return (sample_folder(dataset, f"n{count}-seed-{seed}") / results_folder(experiment_folder(experiment, context), model)
            / "verified.jsonl")


def named_results(name):
    """The verified.jsonl of the run whose report has this name, such as hundred-theorems-n325-seed-42-expand."""
    name = name.removesuffix(".md")
    match = RUN_NAME.fullmatch(name)
    if match is None:
        raise ValueError(f"{name} is not the name of a run, such as hundred-theorems-n325-seed-42-expand")
    dataset, sample, arm = match.groups()
    folder = sample_folder(dataset, sample)
    # A run with proof completion keeps its results in a folder below the experiment's.
    saved = [*folder.glob("*/verified.jsonl"), *folder.glob("*/*/verified.jsonl")]
    return next((path for path in saved if default_output(path).name == name + SUFFIX), folder / arm / "verified.jsonl")


def sample_info(verified):
    """The size of the run's sample, and the smaller samples of the same seed that already held each target."""
    run = next((folder for folder in verified.parents if (folder / "sample.json").is_file()), None)
    earlier = defaultdict(list)
    if run is None:
        return None, earlier
    sample = json.loads((run / "sample.json").read_text(encoding="utf-8"))
    for folder, other in reversed(sibling_samples(run, sample["dataset"], sample["seed"])):
        if other["count"] < sample["count"]:
            for target in {key(row) for row in rows(folder / "records.jsonl")}:
                earlier[target].append(folder.name)
    return sample["count"], earlier


def default_output(verified):
    """Name the export after the run, such as hundred-theorems-n60-seed-42-expand-diagnostics.jsonl."""
    parts = verified.parent.parts
    if "sampled" not in parts or "context_helpers" not in parts:
        raise ValueError("give --output for a file outside a sampled run")
    dataset = parts[parts.index("context_helpers") - 1]
    run = parts[parts.index("sampled") + 1:]
    return repo_path(Path(DEFAULT_DIR) / ("-".join((dataset, *run)) + SUFFIX))


def is_ignored(path):
    root = repo_path(".")
    try:
        found = subprocess.run(["git", "check-ignore", "-q", path.relative_to(root).as_posix()],
                               cwd=root, capture_output=True)
    except FileNotFoundError:
        return False
    return found.returncode == 0


def export_diagnostics(verified_path, output_path=None, *, failed_only=False):
    verified = repo_path(verified_path)
    output = repo_path(output_path) if output_path else default_output(verified)
    if output == verified:
        raise ValueError("the output must differ from verified.jsonl")
    if is_ignored(output):
        raise ValueError(f"git ignores {output}. Choose a tracked folder such as {DEFAULT_DIR}")
    if not verified.is_file():
        raise ValueError(f"no results in {verified}. Run this on the computer that holds the run, with its options")
    outcomes = {tuple(row["target"]): row for row in rows(verified.with_name("outcomes.jsonl"))}
    expected, earlier = sample_info(verified)
    exported, found = [], 0
    # Each saved row can hold megabytes of backend metadata, so keep one at a time.
    for record in rows(verified):
        found += 1
        if not (failed_only and record.get("verified") is True):
            exported.append(diagnostic(record, outcomes.get(key(record)), earlier.get(key(record), ())))
    if not exported:
        raise ValueError(f"no matching results in {verified}")
    write_jsonl(output, exported)
    if expected is not None and found < expected:
        print(f"WARNING: only {found} of {expected} targets have results. Export again after the run finishes", flush=True)
    return output, exported


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("run", nargs="?", help="The run's name, such as hundred-theorems-n325-seed-42-expand")
    parser.add_argument("--verified", help="A run's verified.jsonl, instead of its name or options")
    parser.add_argument("--dataset", choices=DATASETS, default="hundred-theorems", help="Default: %(default)s")
    parser.add_argument("--count", type=int, help="The run's --count")
    parser.add_argument("--seed", type=int, help="The run's --seed")
    parser.add_argument("--experiment", choices=EXPERIMENTS, default="sketch", help="Default: %(default)s")
    parser.add_argument("--model", choices=MODELS, default=DEFAULT_DRAFT_MODEL, help="Default: %(default)s")
    parser.add_argument("--output", help=f"Output JSONL that git tracks (default: named after the run in {DEFAULT_DIR})")
    parser.add_argument("--failed-only", action="store_true", help="Leave out the verified targets")
    args = parser.parse_args()
    ways = (args.run is not None, args.verified is not None, args.count is not None or args.seed is not None)
    if sum(ways) != 1 or ways[2] and None in (args.count, args.seed):
        parser.error("give either the name of the run, its --count and --seed, or --verified")
    if args.run and (args.dataset, args.experiment, args.model) != tuple(map(parser.get_default,
                                                                            ("dataset", "experiment", "model"))):
        parser.error("the name of the run already holds its dataset, experiment and model")
    try:
        if args.run:
            verified = named_results(args.run)
        else:
            verified = args.verified or run_results(dataset=args.dataset, count=args.count, seed=args.seed,
                                                    experiment=args.experiment, model=args.model)
        output, exported = export_diagnostics(verified, args.output, failed_only=args.failed_only)
    except (KeyError, OSError, ValueError) as exc:
        parser.error(str(exc))
    failed = sum(not row["verified"] for row in exported)
    print(f"Exported {len(exported)} targets ({failed} failed) to {output} ({output.stat().st_size / 1024:.0f} KB)")
    new = [row["verified"] for row in exported if "earlier_samples" not in row]
    if new and len(new) < len(exported):
        print(f"{len(exported) - len(new)} targets were already in a smaller sample of this seed. "
              f"{len(new)} are new ({len(new) - sum(new)} failed)")


if __name__ == "__main__":
    main()

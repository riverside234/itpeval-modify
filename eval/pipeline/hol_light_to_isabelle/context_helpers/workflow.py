"""Compare masked context and complete source helper proofs for HOL Light to Isabelle."""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import replace
import json
from pathlib import Path
import sys
import time

from ..babel_formal_pipeline.isabelle_syntax import tokens as isabelle_tokens
from ..babel_formal_pipeline.preflight_storage import excerpt, write_json
from ..babel_formal_pipeline.theory_context import validate_context
from ..babel_formal_pipeline.v2_dsp.checker import Checker
from ..babel_formal_pipeline.v2_dsp.export_dsp import export_record
from ..babel_formal_pipeline.v2_dsp.generate_sketch import generate_sketches, validate_sketch_concurrency
from ..babel_formal_pipeline.v2_dsp.input_contract import (
    clean_record, envelope, load_inputs, proof_completion_summary, validate_artifacts,
)
from ..babel_formal_pipeline.v2_dsp.native_search import (
    NativeFailure, already_loaded, already_loaded_message, imports_of,
)
from ..babel_formal_pipeline.v2_dsp.parallel import (
    add_parallel_arguments, completed_jobs, parallel_options, plan_parallel, prepare_batch,
)
from ..babel_formal_pipeline.v2_dsp.completion_config import add_completion_arguments, resolve_completion
from ..babel_formal_pipeline.v2_dsp.prove import prove_sketches
from ..babel_formal_pipeline.v2_dsp.runtime import DspConfig
from ..babel_formal_pipeline.common import (
    LAB_REPO_ROOT, fingerprint, key, prompt_hash, read_jsonl, repo_path, require_source, validate_layout, write_jsonl,
)
from ..most_match_pipeline.common import DATASET_ROOT
from ..isabelle_references import has_reference_proofs, reference_output
from ..most_match_pipeline.context import has_dependency_context
from eval.pipeline.proof_transfer.llm import resolve_model_config

from .context import arm_record, baseline_view, prepare_selection, selection_change
from .contracts import ARMS, HELPER_MODES, ContextConfig, MODE, NATIVE_ARMS, SelectionFailure, VERSION, context_arm
from .datasets import DATASETS, dataset_for
from .diagnostics import failure_detail, stop_reason
from .overlap import generate_and_prove
from .prompts import BUNDLE_FIELD
from .source_loads import LoadCatalog


class SetupFailure(RuntimeError):
    """The shared Isabelle setup failed, so no target can be evaluated."""

    def __init__(self, exc):
        super().__init__(f"Isabelle setup failed before any Sketch request. {exc}")
        self.category = getattr(exc, "category", "toolchain_error")
        self.details = getattr(exc, "details", {})


def prepare_records(records, config, *, arm, dataset_root):
    mode = arm.split("-", 1)[0]
    catalog = LoadCatalog(config) if config.cross_file and arm != "baseline" else None
    prepared = []
    for original in records:
        row = arm_record(original, arm)
        report = {"target": list(key(row)), "arm": arm, "status": "selected"}
        selection = None
        try:
            if arm == "baseline":
                validate_context(original)
                report["baseline"] = baseline_view(original)
            else:
                selection = prepare_selection(original, config, dataset_root=dataset_root, catalog=catalog)
                if arm in NATIVE_ARMS:
                    _, report = selection.render()
                else:
                    row, report = selection.render(mode=mode)
        except (KeyError, OSError, ValueError) as exc:
            mark_failure(report, getattr(exc, "category", "context_selection_error"), exc)
        report["arm"] = arm
        prepared.append((row, report, selection))
    return prepared


def mark_failure(report, category, exc):
    # Isabelle prints the cause at the end of a long build log.
    report.update(status="failed", failure_category=category, error=excerpt(str(exc), 4000))


def check_native(prepared, *, arm, config, plan, output, sample_cache=None):
    """Open each original target once before inference. Use the same parent for Prove."""
    valid = []
    for i, (row, report, _) in enumerate(prepared):
        if report["status"] == "failed":
            continue
        context = validate_context(row)
        if already_loaded(context.theory_name, imports_of(context.prefix)):
            mark_failure(report, "unavailable_context", already_loaded_message(context.theory_name))
        else:
            valid.append(i)
    if not valid:
        return None, 0.0
    started = time.monotonic()
    try:
        runtime, backend, factory = prepare_batch(config, [prepared[i][0] for i in valid], plan)
    except Exception as exc:
        raise SetupFailure(exc) from exc
    setup_s = round(time.monotonic() - started, 3)
    checker = Checker(runtime, native_factory=factory, results_dir=str(output))
    backend_sha = backend["backend_fingerprint"]
    if sample_cache is not None:
        sample_cache.restore_contexts(prepared, backend)
        valid = [i for i in valid if not prepared[i][1].get("context_reused")]

    def check(i):
        row, report, selection = prepared[i]
        began = time.monotonic()
        action = "inspect_facts" if arm in NATIVE_ARMS else "context"
        options = {"fact_names": tuple(selection.shortlist)} if action == "inspect_facts" else {}
        try:
            native = factory(runtime).request(
                row, "", directory=checker.directory("inspect-" if options else "context-"),
                action=action, heuristics=(), deadline=began + runtime.target_timeout_s, **options)
            if not native["success"]:
                raise NativeFailure(native["failure_category"], native["error"], details=native)
            if action == "inspect_facts":
                snapshot = report["selection"]
                row, report = selection.render(mode=arm.split("-", 1)[0], inspection=native["fact_inspection"],
                                               backend_sha256=backend_sha)
                report["native_changes"] = selection_change(snapshot["isabelle"], report["selection"]["isabelle"])
            report["resolved_imports"] = native["import_resolution"]["resolved_imports"]
        except (NativeFailure, ValueError, OSError, TimeoutError) as exc:
            category = "timeout" if isinstance(exc, TimeoutError) else getattr(exc, "category", "context_error")
            mark_failure(report, category, exc)
            details = getattr(exc, "details", {})
            report["native_log"] = details.get("build_log_path")
        report["context_check_s"] = round(time.monotonic() - began, 3)
        print(f"CONTEXT {report['status'].upper()} {row['topic']}/{row['target_key']}", flush=True)
        return row, report, None

    for index, result in completed_jobs(check, valid, workers=plan.workers):
        prepared[valid[index]] = result
    return (backend, factory), setup_s


def export_selected(prepared, dataset, *, max_prompt_chars, show_requests=False):
    exported, reports, blocked = [], [], {}
    for raw, report, _ in prepared:
        try:
            if report["status"] == "failed":
                raise SelectionFailure(report["failure_category"], report["error"])
            row = export_record(raw, expected_source=dataset.source, sketch_source=dataset.sketch_source)
            prompt = dataset.prompt(row)
            report["prompt_chars"] = len(prompt.system_prompt) + len(prompt.user_prompt)
            if max_prompt_chars is not None and report["prompt_chars"] > max_prompt_chars:
                raise SelectionFailure("prompt_context_overflow", "whole sketch prompt exceeds max_prompt_chars")
            report["prompt_sha256"] = prompt_hash(prompt.system_prompt, prompt.user_prompt)
            if show_requests:
                report.update(system=prompt.system_prompt, user=prompt.user_prompt)
        except ValueError as exc:
            mark_failure(report, getattr(exc, "category", "input_error"), exc)
            blocked[key(raw)] = {"failure_category": report["failure_category"], "error": report["error"]}
            row = {**clean_record(raw, dataset.sketch_source), **envelope(dataset.sketch_source),
                   "input_error": report["error"], "failure_category": report["failure_category"]}
        exported.append(row)
        reports.append(report)
    return exported, reports, blocked


def verification_directory(output, proof_completion):
    return output / "proof-completion" if proof_completion else output


def check_outputs(output, arm, *, expected_source=None, proof_completion=False, sketch_source=MODE):
    for path in (output / "inputs.jsonl", output / "sketches.jsonl",
                 verification_directory(output, proof_completion) / "verified.jsonl"):
        if path.is_file():
            previous = read_jsonl(path)
            validate_artifacts(previous, sketch_source)
            if expected_source is not None:
                require_source(previous, expected_source)
            if any(row.get("metadata", {}).get("context_experiment", {}).get("arm") != arm for row in previous):
                raise ValueError(f"incompatible experiment arm in {path}; use a separate output directory")


def save_outcomes(output, results, reports, *, arm, settings_sha, sample_cache=None):
    report_by_key = {tuple(report["target"]): report for report in reports}
    outcomes = []
    for result in results:
        identity = key(result)
        report = report_by_key[identity]
        meta = result["metadata"]["context_experiment"]
        usage = (result.get("sketch_response") or {}).get("usage") or {}
        obligation = result.get("failed_obligation") or {}
        proof_names = {item.text.rsplit(".", 1)[-1] for item in isabelle_tokens(result.get("isabelle_proof", ""))
                       if item.kind == "word"}
        view = report.get("selection") or report.get("baseline") or {}
        selected_facts = [item["name"] for item in view.get("isabelle", {}).get("selected_snippets", ())
                          if item["kind"] in {"lemma", "theorem", "corollary", "proposition", "lemmas", "signature"}]
        expansion = report.get("source_helper_expansion", {})
        outcome = {
            "reference_selection_sha256": fingerprint([view, report.get("dependency_graph"),
                                                       report.get("target_candidates")]),
            "source_helper_count": len(expansion.get("included", ())),
            "source_helper_proof_chars": expansion.get("proof_chars", 0),
            "source_helper_support_chars": expansion.get("support_chars", 0),
            "selected_fact_mentions": [name for name in selected_facts if name.rsplit(".", 1)[-1] in proof_names],
            "target": list(identity), "arm": arm, "pair_sha256": meta["pair_sha256"],
            "settings_sha256": settings_sha, "verified": result["verified"],
            "failure_category": result.get("failure_category"),
            "failed_phase": obligation.get("mode") or result.get("failure_category"),
            "input_tokens": usage.get("input_tokens", usage.get("prompt_tokens")),
            "cached_tokens": usage.get("cached_tokens"),
            "output_tokens": usage.get("output_tokens", usage.get("completion_tokens")),
            "prompt_chars": report.get("prompt_chars"), "context_check_s": report.get("context_check_s"),
            "sketch_s": result.get("sketch_duration_seconds"), "verify_s": result.get("verify_duration_seconds"),
            "hammer_calls": (result.get("search_summary") or {}).get("hammer_attempts", 0),
            "reconstructions": (result.get("search_summary") or {}).get("reconstruction_attempts", 0),
        }
        if "draft" in report:
            outcome["draft"] = report["draft"]
        if sample_cache is not None:
            outcome.update(sample_cache.provenance(identity))
            outcome["context_reused"] = report.get("context_reused", False)
            outcome["sketch_prompt_version"] = result.get("sketch_prompt_version")
            outcome["sketch_fingerprint"] = result.get("sketch_fingerprint")
            outcome["sketch_sha256"] = fingerprint(result["isabelle_sketch"]) if result.get("isabelle_sketch") else None
            outcome["sketch_requested"] = report.get("status") != "failed" and "sketch_reused_from" not in outcome
        if result.get("proof_completion"):
            outcome["proof_completion"] = result["proof_completion"]
        if not outcome["verified"]:
            detail = failure_detail(result, report, obligation)
            if obligation.get("timeout_kind"):
                detail["timeout_kind"] = obligation["timeout_kind"]
            if obligation.get("goal_diagnostic_source") == "native_sledgehammer_subgoal":
                detail["goal"] = " ".join(obligation["goal_diagnostic"].split())[:220]
            if detail.get("line") or detail.get("preceding_line"):
                line = detail.get("line") or detail["preceding_line"]
                body = (result.get("isabelle_sketch") or "").splitlines()
                if 1 <= line <= len(body):
                    detail["sketch_excerpt"] = body[line - 1].strip()[:200]
            outcome["failure_detail"] = detail
        outcomes.append(outcome)
    if sample_cache is not None:
        sample_cache.pair_baseline(outcomes, results)
    write_jsonl(output / "outcomes.jsonl", outcomes)


def compare_arms(root, *, proof_completion=False):
    outcomes = {}
    for arm in ARMS:
        path = verification_directory(root / arm, proof_completion) / "outcomes.jsonl"
        if path.is_file():
            outcomes[arm] = {tuple(row["target"]): row for row in read_jsonl(path)}
    summary = {}
    for arm in ARMS[1:]:
        candidate = arm.split("-", 1)[0]
        reference = "context" if candidate == "expand" else "baseline"
        left_arm = arm.replace("expand", "context", 1) if candidate == "expand" else reference
        if left_arm not in outcomes or arm not in outcomes:
            continue
        left, right = outcomes[left_arm], outcomes[arm]
        shared = left.keys() & right.keys()
        fields = ["pair_sha256", "settings_sha256"]
        if candidate == "expand":
            fields.append("reference_selection_sha256")
        paired = [{"target": list(target), reference: left[target], candidate: right[target]}
                  for target in sorted(shared)
                  if all(field in left[target] and left[target][field] == right[target].get(field) for field in fields)]
        counts = Counter((row[reference]["verified"], row[candidate]["verified"]) for row in paired)
        summary[arm] = {
            "reference_arm": left_arm, "paired_targets": len(paired),
            f"{reference}_only_targets": len(left.keys() - right.keys()),
            f"{candidate}_only_targets": len(right.keys() - left.keys()),
            "incompatible_pairs": len(shared) - len(paired), "both_pass": counts[True, True],
            f"{reference}_pass_only": counts[True, False], f"{candidate}_pass_only": counts[False, True],
            "both_fail": counts[False, False], "outcomes": paired,
        }
    if summary:
        name = "comparison-proof-completion.json" if proof_completion else "comparison.json"
        write_json(root / name, summary)


def run_experiment(records, *, output, arm, helper_config, dataset_root, inspect_only,
                   native_config=None, llm=None, parallel=None, resume=True, sketch_concurrency=1,
                   overlap=False, proof_completion=False, completion=None, sample_cache=None, stage=None,
                   batch=False):
    """Prepare the contexts, generate the Sketches and check them.

    The stage of a comparison experiment runs after the context checks, which all experiments share. It hands
    the targets on with its own inputs, and brings its own prompt and its own way to check an answer.

    With `batch`, the Sketch requests go through the provider's batch API. Their answers arrive together, so the
    proofs start after them. Proof completion always uses the normal API.
    """
    if not records:
        raise ValueError("no matching extraction records")
    if completion is not None and not proof_completion:
        raise ValueError("completion profile requires proof completion")
    proof_output = (sample_cache.output if sample_cache is not None
                    else verification_directory(output, proof_completion))
    if sample_cache is not None:
        # Sampled comparisons own all their files, including inputs and Sketch history.
        output = proof_output
    dataset = dataset_for(records[0])
    sketch, label = (dataset, arm) if stage is None else (stage.dataset, stage.arm)
    require_source(records, dataset.source)
    if any(row.get("pipeline") or row.get("metadata", {}).get("context_experiment")
           or has_dependency_context(row) or BUNDLE_FIELD in row for row in records):
        raise ValueError("provide original extraction records")
    parallel = parallel or {}
    mode = arm.split("-", 1)[0]
    if arm not in ARMS or arm != context_arm(native=arm in NATIVE_ARMS, cross_file=helper_config.cross_file, mode=mode):
        raise ValueError("experiment arm must match its mode, cross-file and native fact settings")
    if arm in NATIVE_ARMS and native_config is None:
        raise ValueError("native fact inspection requires a native configuration")
    if not inspect_only:
        validate_sketch_concurrency(sketch_concurrency, llm)
        check_outputs(output, label, expected_source=dataset.source, sketch_source=sketch.sketch_source,
                      proof_completion=proof_completion and sample_cache is None)
    prepared = prepare_records(records, helper_config, arm=arm, dataset_root=dataset_root)
    setup_s, prepared_native, plan = 0.0, None, None
    if native_config is not None:
        plan = plan_parallel(native_config, **parallel)
        prepared_native, setup_s = check_native(
            prepared, arm=arm, config=native_config, plan=plan, output=output, sample_cache=sample_cache)
    if stage is not None:
        if sample_cache is not None:  # The stage can wait for hours. A stopped run keeps its context checks.
            write_jsonl(output / "selection.jsonl", [report for _, report, _ in prepared])
        stage.run(prepared)
        if prepared_native is not None:
            prepared_native = prepared_native[0], stage.checks(prepared_native[1])
    exported, reports, blocked = export_selected(
        prepared, sketch, max_prompt_chars=helper_config.max_prompt_chars if stage is None else stage.max_prompt_chars,
        show_requests=inspect_only and stage is not None)
    write_jsonl(output / ("inspection.jsonl" if inspect_only else "selection.jsonl"), reports)
    summary = {"version": VERSION, "dataset": dataset.source, "arm": label, "inspect_only": inspect_only,
               "targets": len(records),
               "blocked_targets": len(blocked), "selection_failures": dict(Counter(
                   failure["failure_category"] for failure in blocked.values())), "native_setup_s": setup_s}
    if plan is not None:
        summary["context_parallelism"] = plan.metadata()
    expansions = [report["source_helper_expansion"] for report in reports if "source_helper_expansion" in report]
    if expansions:
        summary.update(targets_with_source_helpers=sum(bool(item.get("included")) for item in expansions),
                       source_helpers=sum(len(item.get("included", ())) for item in expansions))
    if inspect_only:
        return summary
    if proof_completion and completion is None:
        # Preserve the existing Python API when no CLI profile was supplied.
        from ..babel_formal_pipeline.v2_dsp.proof_completion import ProofCompletion
        completion = ProofCompletion(llm, concurrency=sketch_concurrency)
    cached_results = None
    if sample_cache is not None and prepared_native is not None:
        cached_results = sample_cache.restore(
            exported, reports, sketch, llm, replace(native_config, threads=plan.threads_per_worker),
            prepared_native[0], completion)
        summary["reuse"] = {"contexts": sample_cache.context_hits,
                            "sketches": len(sample_cache.sketch_sources), "proofs": len(cached_results)}
    inputs, sketches = output / "inputs.jsonl", output / "sketches.jsonl"
    verified = proof_output / "verified.jsonl"
    write_jsonl(inputs, exported)
    sketch_options = dict(
        input_path=str(inputs), output_path=str(sketches), samples=1, resume=resume,
        keep_rejections=sample_cache is not None,
        llm_config=llm, blocked_targets=blocked, sketch_source=sketch.sketch_source, expected_source=dataset.source,
        prompt_builder=sketch.prompt, prompt_version=sketch.prompt_version, read_answer=sketch.read_answer,
        concurrency=sketch_concurrency, batch=batch)
    overlapping = overlap and not batch and llm.backend == "api" and prepared_native is not None
    if overlapping:
        written, results, proof_plan = generate_and_prove(
            sketch_options=sketch_options, config=native_config, parallel=parallel,
            prepared_native=prepared_native, expected=exported, output_path=verified,
            proof_completion=completion, cached_results=cached_results)
        summary["proof_parallelism"] = proof_plan
    else:
        written = generate_sketches(**sketch_options)
        results = prove_sketches(
            config=native_config, input_path=str(sketches), output_path=str(verified), prove_output=None,
            resume=resume, expected=exported, expected_samples=1, results_dir=str(proof_output),
            sketch_source=sketch.sketch_source, expected_source=dataset.source, prepared_native=prepared_native,
            proof_completion=completion, cached_results=cached_results, **parallel)
    schedule = "overlap" if overlapping else "staged"
    # A cold baseline can create the HOL heap during setup. Pair on release,
    # sources, worker code and configuration rather than the pre-build heap list.
    backend = {name: value for name, value in prepared_native[0].items()
               if name not in {"backend_fingerprint", "session_heaps_sha256"}} if prepared_native else None
    settings = [sketch.prompt_version, llm.to_metadata(), native_config.__dict__, parallel, backend,
                helper_config.max_prompt_chars]
    if batch:
        settings.append({"batch": True})
    elif sketch_concurrency != 1:
        settings.append({"sketch_concurrency": sketch_concurrency})
    if overlapping:
        settings.append(schedule)
    if completion is not None:
        settings.append({"proof_completion": completion.metadata()})
        summary["proof_completion"] = proof_completion_summary(results)
        summary["completion_profile"] = completion.metadata()
        summary["feedback_repair_enabled"] = native_config.feedback_repair_enabled
        summary["completion_timeout_s"] = native_config.proof_completion_timeout_s
    settings = fingerprint(settings)
    save_outcomes(proof_output, results, reports, arm=label, settings_sha=settings, sample_cache=sample_cache)
    if sample_cache is None:
        compare_arms(output.parent, proof_completion=proof_completion)
    summary.update(new_sketch_rows=written, verified=sum(row["verified"] for row in results),
                   sketch_concurrency=sketch_concurrency, batch=batch, schedule=schedule,
                   verification_summary=str(verified.with_suffix(".summary.json")))
    write_json(proof_output / "run.json", summary)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected-root", help=f"Lab repo: {LAB_REPO_ROOT}")
    parser.add_argument("--dataset", choices=DATASETS, default="most-match")
    parser.add_argument("--dataset-root", default=DATASET_ROOT,
                        help="Local most-match root; its parent supplies Isabelle import snapshots")
    parser.add_argument("--records", required=True, help="Original extracted HOL Light to Isabelle records JSONL")
    parser.add_argument("--topic")
    parser.add_argument("--target-key")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--helper-mode", choices=HELPER_MODES, default="context")
    parser.add_argument("--helper-config", help="Optional context experiment settings JSON")
    parser.add_argument("--cross-file", action=argparse.BooleanOptionalAction,
                        help="Follow pinned HOL Light load directives. Overrides cross_file in --helper-config.")
    parser.add_argument("--config", help="Native Isabelle2026 configuration for lab runs")
    parser.add_argument("--llm-config", help="API or vLLM profile for the existing direct sketch")
    parser.add_argument("--sketch-concurrency", type=int, default=1, help="Concurrent requests per LLM phase")
    add_completion_arguments(parser)
    parser.add_argument("--inspect-only", action="store_true", help="Write a selection comparison without inference")
    parser.add_argument("--native-facts", action="store_true", help="Resolve a shortlist in the native Isabelle context")
    parser.add_argument("--samples", type=int, choices=[1], default=1)
    parser.add_argument("--no-resume", action="store_true")
    parser.add_argument("--output-dir", help="Parent directory for the experiment arms (defaults by dataset)")
    add_parallel_arguments(parser)
    parser.set_defaults(memory_per_worker_gb=None)
    args = parser.parse_args()
    if args.memory_per_worker_gb is None:
        args.memory_per_worker_gb = 4.0 if args.dataset == "babel-formal" else 12.0
    if args.native_facts and args.helper_mode == "baseline":
        parser.error("--native-facts requires --helper-mode context or expand")
    use_native = not args.inspect_only or args.native_facts
    if use_native and not args.config:
        parser.error("--config is required for a lab run or --native-facts")
    try:
        validate_layout(args.expected_root)
        helper_config = ContextConfig.load(args.helper_config)
        if args.cross_file is not None:
            helper_config = replace(helper_config, cross_file=args.cross_file)
        arm = context_arm(native=args.native_facts, cross_file=helper_config.cross_file, mode=args.helper_mode)
        records = load_inputs(args.records, mode=MODE, topic=args.topic, target_key=args.target_key, limit=args.limit)
        dataset = DATASETS[args.dataset]
        require_source(records, dataset.source)
        output = Path(args.output_dir or (dataset.results_dir + "/context_helpers")) / arm
        if any(has_reference_proofs(row) for row in records):
            output = reference_output(output)
        output = repo_path(output)
        input_paths = [args.records, args.config, args.llm_config, args.helper_config, args.completion_llm_config]
        if any(repo_path(path).is_relative_to(output) for path in input_paths if path):
            raise ValueError("keep input records and configurations outside the experiment arm directory")
        llm = None if args.inspect_only else resolve_model_config(args.llm_config)
        completion = None if args.inspect_only else resolve_completion(args, llm)
        summary = run_experiment(records, output=output, arm=arm, helper_config=helper_config,
            dataset_root=args.dataset_root, inspect_only=args.inspect_only,
            native_config=DspConfig.load(args.config) if use_native else None,
            llm=llm, completion=completion,
            parallel=parallel_options(args), resume=not args.no_resume, sketch_concurrency=args.sketch_concurrency,
            proof_completion=args.proof_completion)
    except SetupFailure as exc:
        print(stop_reason(exc), file=sys.stderr, flush=True)
        raise SystemExit(1) from exc
    except (OSError, KeyError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(summary, indent=2))
    if args.inspect_only and summary["blocked_targets"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

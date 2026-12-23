"""Concise, paired results and the incremental cost of one invocation."""

from collections import Counter
from statistics import median

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import repo_path
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.preflight_storage import write_bytes

from .failure_report import category_of, target_label


def _usage(name, requests):
    inputs = [r.get("input_tokens", r.get("prompt_tokens")) for r in requests]
    cached = [r.get("cached_tokens") for r in requests]
    outputs = [r.get("output_tokens", r.get("completion_tokens")) for r in requests]

    def tokens(values):
        if values and all(v is None for v in values):
            return "—"
        return f"{sum(v or 0 for v in values):,}"

    known = sum(a is not None and b is not None for a, b in zip(inputs, outputs))
    return (f"| {name} | {len(requests)} | {tokens(inputs)} | {tokens(cached)} | {tokens(outputs)} "
            f"| {known}/{len(requests)} |")


def _cost(outcomes, summary, llm, concurrency):
    sketches = [r for r in outcomes if r["sketch_requested"]]
    checks = [r for r in outcomes if not r.get("proof_reused_from") and r.get("sketch_sha256")]
    attempts = [a for row in checks for a in row.get("proof_completion", {}).get("attempts", ())]
    reuse = summary.get("reuse", {})
    lines = ["## Work this invocation", "",
             f"- Reused {reuse.get('contexts', 0)} contexts, {reuse.get('sketches', 0)} Sketches "
             f"and {reuse.get('proofs', 0)} proof results. Checked {len(checks)} Sketches.",
             f"- Sketch model `{llm.model}` ({llm.backend}, {llm.reasoning_effort}, concurrency {concurrency})"]
    profile = summary.get("completion_profile")
    if profile:
        model = profile["model"]
        lines.append(f"- Completion model `{model['model']}` ({model['provider']}, "
                     f"{model['reasoning_effort']}, concurrency {profile['concurrency']})")
    lines += ["", "| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |",
              "|---|---:|---:|---:|---:|---:|", _usage("Sketch", sketches)]
    if profile:
        lines.append(_usage("Completion", [(a.get("response") or {}).get("usage") or {} for a in attempts]))
    timings = []
    for field, cohort, name in (("sketch_s", sketches, "Sketch"), ("verify_s", checks, "verification including completion")):
        seconds = [r[field] for r in cohort if r.get(field) is not None]
        if seconds:
            timings.append(f"{name} {median(seconds):.1f} s")
    if timings:
        lines += ["", "Median per target for new work — " + ", ".join(timings) + "."]
    return lines


def _completion(summary, outcomes):
    info = summary["proof_completion"]
    total = len(outcomes)
    rescued = info["verified"]
    repair = "enabled" if summary["feedback_repair_enabled"] else "disabled"
    lines = ["## Proof completion", "",
             f"- Feedback Repair {repair} · {summary['completion_timeout_s']} s per Sketch",
             f"- Verified by native search **{summary['verified'] - rescued}/{total}** before completion"]
    if info["attempted"]:
        lines.append(f"- LLM completion verified **{rescued}/{info['attempted']}** attempted timeouts")
        for trigger, counts in sorted(info["by_trigger"].items()):
            lines.append(f"  - `{trigger}` recovered {counts['verified']}/{counts['attempted']}")
    else:
        lines.append("- No target required proof completion.")
    repairs = info["feedback_repair"]
    if repairs["attempted"]:
        lines.append(f"- Feedback Repair closed **{repairs['closed']}/{repairs['attempted']}** local obligations")
    attempts = [a for row in outcomes for a in row.get("proof_completion", {}).get("attempts", ())]
    if attempts:
        lines += ["", "| Method | Attempts | Advanced to next gap | Closed theorem | Failed |",
                  "|---|---:|---:|---:|---:|"]
        for scope, title in (("local", "Local"), ("feedback_repair", "Feedback Repair"), ("full", "Full")):
            counts = Counter(a["status"] for a in attempts if a["scope"] == scope)
            if counts:
                lines.append(f"| {title} | {sum(counts.values())} | {counts['local_closed']} | "
                             f"{counts['verified']} | {counts['failed']} |")
    paired = [row for row in outcomes if "baseline_verified" in row]
    if paired:
        n = len(paired)
        before = sum(r["baseline_verified"] for r in paired)
        after = sum(r["verified"] for r in paired)
        gains = sum(not r["baseline_verified"] and r["verified"] for r in paired)
        losses = sum(r["baseline_verified"] and not r["verified"] for r in paired)
        lines += ["", f"**Paired comparison** on {n} identical Sketch{'es' if n != 1 else ''} "
                  f"with matching Isabelle settings ({n}/{total} targets). "
                  f"Saved baseline {before}/{n}, completion run {after}/{n} "
                  f"({(after-before)*100/n:+.1f} percentage points). "
                  f"Gained {gains}, lost {losses}."]
    else:
        lines += ["", "No saved baseline with matching Sketches and Isabelle settings was available."]
    return lines


def _targets(outcomes):
    lines = ["<details>", "<summary>Theorem results</summary>", "",
             "| Theorem | Baseline | Final outcome | Sketch | Verification |", "|---|---|---|---|---|"]
    for row in outcomes:
        label = target_label(row["target"], {}).replace("|", "\\|")
        baseline = {True: "Pass", False: "Fail"}.get(row.get("baseline_verified"), "—")
        if row["verified"]:
            attempts = row.get("proof_completion", {}).get("attempts") or []
            winner = attempts[-1]["scope"].replace("_", " ") if attempts else "native"
            result = f"Pass ({winner})"
        else:
            result = f"Fail (`{category_of(row)}`)"
        sketch = "reused" if row.get("sketch_reused_from") else "new" if row.get("sketch_requested") else "—"
        proof = "reused" if row.get("proof_reused_from") else "new" if row.get("sketch_sha256") else "—"
        lines.append(f"| {label} | {baseline} | {result} | {sketch} | {proof} |")
    return [*lines, "", "</details>"]


def write_report(path, *, sample, arm, output, duration, summary=None, outcomes=(), llm=None,
                 workers, concurrency, error=None):
    count = sample["count"]
    mode = "inspection" if summary and summary["inspect_only"] else (
        "proof completion" if summary and "proof_completion" in summary else "native search")
    lines = [f"# {sample['dataset']} · {arm} · {mode}", "",
             f"Seed **{sample['seed']}** · **{count}/{sample['population']}** sampled · "
             f"Elapsed time **{duration:.1f} s** this invocation", ""]
    excluded = sample.get("excluded")
    if excluded:
        lines += [f"The population leaves out {sum(excluded.values())} extracted targets from theories in "
                  f"Isabelle's Main ({', '.join(f'`{name}`' for name in sorted(excluded))}). Isabelle always "
                  "loads their proofs, so they cannot be checked in isolation.", ""]
    failures = {}
    if error:
        lines.append(f"**Run stopped.** {error}")
    elif summary["inspect_only"]:
        lines.append(f"Offline inspection prepared {count - summary['blocked_targets']} targets.")
        failures = summary["selection_failures"]
    else:
        verified = sum(row["verified"] for row in outcomes)
        lines.append(f"Verified **{verified}/{count} ({verified / count:.1%})** · "
                     f"Failed **{count - verified}** · Blocked before Sketch **{summary['blocked_targets']}**")
        if "proof_completion" in summary:
            lines += ["", *_completion(summary, outcomes)]
        failures = Counter(category_of(row) for row in outcomes if not row["verified"])
    if failures:
        lines += ["", "| Failure category | Targets |", "|---|---:|"]
        lines.extend(f"| {category} | {number} |" for category, number in Counter(failures).most_common())
    lines += ["", f"[Failure summary](failure/{path.name})"]
    if summary and not summary["inspect_only"]:
        lines += ["", *_cost(outcomes, summary, llm, concurrency),
                  "", f"- Schedule **{summary['schedule']}** with a shared limit of {workers} workers",
                  f"- Isabelle context worker limit {summary['context_parallelism']['workers']}"]
        if "proof_parallelism" in summary:
            lines.append(f"- Isabelle proof worker limit {summary['proof_parallelism']['workers']}")
        versions = sorted({r["sketch_prompt_version"] for r in outcomes if r.get("sketch_prompt_version")})
        if versions:
            lines.append("- Sketch prompt " + ", ".join(f"`{v}`" for v in versions))
        if summary.get("completion_profile"):
            lines.append(f"- Completion prompt `{summary['completion_profile']['prompt_version']}`")
        lines.append(f"- Source helper proofs {summary['source_helpers']} across {summary['targets_with_source_helpers']} targets")
        lines += ["", *_targets(outcomes)]
    lines += ["", f"Run artifacts under `{output.relative_to(repo_path('.')).as_posix()}`."]
    write_bytes(path, ("\n".join(lines) + "\n").encode("utf-8"))

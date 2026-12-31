"""Concise, paired results and the incremental cost of one invocation."""

from collections import Counter, defaultdict
from statistics import median

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import repo_path
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.preflight_storage import write_bytes
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.input_contract import (
    HAMMER_BREAKDOWN, REJECTED_STEP)

from .direct_translation import ARM as ITPEVAL_ARM
from .failure_report import ANSWERS, answer_name, category_of, target_label

# What can stop a Sketch and start the prover. Every other trigger is a timeout.
TIMEOUT = "timeout"
CAUSES = {HAMMER_BREAKDOWN: "breakdown of Sledgehammer", REJECTED_STEP: "rejected step"}
USAGE_HEADER = ["| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |",
                "|---|---:|---:|---:|---:|---:|"]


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


def _medians(*stages):
    timings = []
    for name, rows, field in stages:
        seconds = [row[field] for row in rows if row.get(field) is not None]
        if seconds:
            timings.append(f"{name} {median(seconds):.1f} s")
    return ["", "Median per target for new work — " + ", ".join(timings) + "."] if timings else []


def _cost(outcomes, summary, llm, sending, arm):
    all_drafts = [r["draft"] for r in outcomes if "draft" in r]
    drafts = [draft for draft in all_drafts if draft["requested"]]
    sketches = [r for r in outcomes if r["sketch_requested"]]
    checks = [r for r in outcomes if not r.get("proof_reused_from") and r.get("sketch_sha256")]
    attempts = [a for row in checks for a in row.get("proof_completion", {}).get("attempts", ())]
    answer = answer_name(arm)
    answers, results = (f"{answer.lower()}s", "Isabelle results") if arm in ANSWERS else ("Sketches", "proof results")
    reuse = summary.get("reuse", {})
    reused_drafts = f"{len(all_drafts) - len(drafts)} Drafts, " if all_drafts else ""
    lines = ["## Work this invocation", "",
             f"- Reused {reuse.get('contexts', 0)} contexts, {reused_drafts}{reuse.get('sketches', 0)} {answers} "
             f"and {reuse.get('proofs', 0)} {results}. Checked {len(checks)} {answers}.",
             f"- {'Draft and Sketch' if all_drafts else answer} model `{llm.model}` "
             f"({llm.backend}, {llm.reasoning_effort}, {sending})"]
    profile = summary.get("completion_profile")
    if profile:
        model = profile["model"]
        lines.append(f"- Completion model `{model['model']}` ({model['provider']}, "
                     f"{model['reasoning_effort']}, concurrency {profile['concurrency']})")
    lines += ["", *USAGE_HEADER]
    if all_drafts:
        lines.append(_usage("Draft", [draft["usage"] for draft in drafts]))
    lines.append(_usage(answer, sketches))
    if profile:
        lines.append(_usage("Completion", [(a.get("response") or {}).get("usage") or {} for a in attempts]))
    check = "Isabelle check" if arm in ANSWERS else "verification including completion"
    return lines + _medians(("Draft", drafts, "seconds"), (answer, sketches, "sketch_s"), (check, checks, "verify_s"))


def _translation_cost(outcomes, summary, llm, sending):
    requests = [r for r in outcomes if r["translation_requested"]]
    builds = [r for r in outcomes if r["built"]]
    reused = sum("proof_reused_from" in r for r in outcomes)
    return ["## Work this invocation", "",
            f"- Reused {len(outcomes) - len(requests)} translations and {reused} Isabelle results. "
            f"Built {len(builds)} theories.",
            f"- Translation model `{llm.model}` ({llm.backend}, {llm.reasoning_effort}, {sending})",
            "", *USAGE_HEADER, _usage("Translation", requests),
            *_medians(("Translation", requests, "translation_s"), ("Isabelle build", builds, "verify_s")), "",
            f"- Isabelle worker limit {summary['proof_parallelism']['workers']}, "
            f"at most {summary['target_timeout_s']:g} s per theory",
            f"- Prompt `{summary['prompt_version']}`"]


def _translation_result(outcomes):
    lines = ["", "A translation passes when Isabelle accepts the complete theory. As in ITPEval, nothing compares its "
             "theorem with the reference statement."]
    allowed = Counter(name for row in outcomes if row["verified"] for name in row["allowances"])
    if allowed:
        lines += ["", "Passes that used something ITPEval's own check does not allow — "
                  + ", ".join(f"{name} ({number})" for name, number in allowed.most_common()) + "."]
    return lines


def _translation_targets(outcomes):
    lines = ["<details>", "<summary>Theorem results</summary>", "",
             "| Theorem | Outcome | Translation | Isabelle build |", "|---|---|---|---|"]
    for row in outcomes:
        label = target_label(row["target"], {}).replace("|", "\\|")
        result = "Pass" if row["verified"] else f"Fail (`{category_of(row)}`)"
        build = "reused" if "proof_reused_from" in row else "new" if row["built"] else "—"
        lines.append(f"| {label} | {result} | {'new' if row['translation_requested'] else 'reused'} | {build} |")
    return [*lines, "", "</details>"]


def _by_file(outcomes):
    """The results of the sampled theorems of each file. A file is one topic of the dataset."""
    files = defaultdict(list)
    for row in outcomes:
        files[row["target"][2]].append(row["verified"])
    return files


def _files(files):
    lines = ["<details>", "<summary>File results</summary>", "", "| File | Theorems passed | Outcome |", "|---|---:|---|"]
    lines += [f"| `{name}` | {sum(results)}/{len(results)} | {'Pass' if all(results) else 'Fail'} |"
              for name, results in sorted(files.items())]
    return [*lines, "", "</details>"]


def _completion(summary, outcomes):
    info = summary["proof_completion"]
    total = len(outcomes)
    rescued = info["verified"]
    repair = "enabled" if summary["feedback_repair_enabled"] else "disabled"
    lines = ["## Proof completion", "",
             f"- Feedback Repair {repair} · {summary['completion_timeout_s']} s per Sketch",
             f"- Verified by native search **{summary['verified'] - rescued}/{total}** before completion"]
    if info["attempted"]:
        # A Sketch counts once, by what stopped it first.
        for cause in (TIMEOUT, *CAUSES.values()):
            triggers = {trigger: counts for trigger, counts in sorted(info["by_trigger"].items())
                        if CAUSES.get(trigger, TIMEOUT) == cause}
            if triggers:
                verified, attempted = (sum(counts[name] for counts in triggers.values())
                                       for name in ("verified", "attempted"))
                lines.append(f"- LLM completion verified **{verified}/{attempted}** Sketches that stopped at a {cause}")
            if cause == TIMEOUT:
                lines += [f"  - `{trigger}` recovered {counts['verified']}/{counts['attempted']}"
                          for trigger, counts in triggers.items()]
    else:
        lines.append("- No target required proof completion.")
    repairs = info["feedback_repair"]
    if repairs["attempted"]:
        lines.append(f"- Feedback Repair closed **{repairs['closed']}/{repairs['attempted']}** local obligations")
    attempts = [a for row in outcomes for a in row.get("proof_completion", {}).get("attempts", ())]
    if attempts:
        lines += ["", "| Attempts after | Method | Attempts | Advanced to a later step | Closed theorem | Failed |",
                  "|---|---|---:|---:|---:|---:|"]
        for cause in (TIMEOUT, *CAUSES.values()):
            for scope, title in (("local", "Local"), ("feedback_repair", "Feedback Repair"), ("full", "Full")):
                counts = Counter(a["status"] for a in attempts
                                 if a["scope"] == scope and CAUSES.get(a.get("trigger"), TIMEOUT) == cause)
                if counts:
                    lines.append(f"| {cause[0].upper() + cause[1:]} | {title} | {sum(counts.values())} | "
                                 f"{counts['local_closed']} | {counts['verified']} | {counts['failed']} |")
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


def _work(row):
    """Whether the answer and its Isabelle check are new, reused or missing."""
    return ("reused" if row.get("sketch_reused_from") else "new" if row.get("sketch_requested") else "—",
            "reused" if row.get("proof_reused_from") else "new" if row.get("sketch_sha256") else "—")


def _finished_targets(outcomes, answer):
    lines = ["<details>", "<summary>Theorem results</summary>", "",
             f"| Theorem | Outcome | {answer} | Isabelle check |", "|---|---|---|---|"]
    for row in outcomes:
        label = target_label(row["target"], {}).replace("|", "\\|")
        result = "Pass" if row["verified"] else f"Fail (`{category_of(row)}`)"
        lines.append(" | ".join((f"| {label}", result, *_work(row))) + " |")
    return [*lines, "", "</details>"]


def _targets(outcomes):
    lines = ["<details>", "<summary>Theorem results</summary>", "",
             "| Theorem | Baseline | Final outcome | Sketch | Verification |", "|---|---|---|---|---|"]
    for row in outcomes:
        label = target_label(row["target"], {}).replace("|", "\\|")
        baseline = {True: "Pass", False: "Fail"}.get(row.get("baseline_verified"), "—")
        if row["verified"]:
            completion = row.get("proof_completion", {})
            attempts = completion.get("attempts") or []
            winner = attempts[-1]["scope"].replace("_", " ") if attempts else "native"
            if completion.get("trigger") in CAUSES:
                winner += " after a " + CAUSES[completion["trigger"]]
            result = f"Pass ({winner})"
        else:
            result = f"Fail (`{category_of(row)}`)"
        lines.append(" | ".join((f"| {label}", baseline, result, *_work(row))) + " |")
    return [*lines, "", "</details>"]


def write_report(path, *, sample, sample_id, arm, output, duration, summary=None, outcomes=(), llm=None,
                 workers, concurrency, batch=False, error=None):
    count, direct, finished = sample["count"], arm == ITPEVAL_ARM, arm in ANSWERS
    sending = "Batch API" if batch else f"concurrency {concurrency}"
    mode = ("inspection" if summary and summary["inspect_only"] else "direct translation" if direct
            else "no search" if finished
            else "proof completion" if summary and "proof_completion" in summary else "native search")
    model = [f"Model **{llm.model}** · Thinking level **{llm.reasoning_effort or 'off'}**", ""] if llm else []
    # Reports with the same sample id cover the same theorems in the same order.
    lines = [f"# {sample['dataset']} · {arm} · {mode}", "", *model,
             f"Seed **{sample['seed']}** · **{count}/{sample['population']}** sampled · Sample `{sample_id}` · "
             f"Elapsed time **{duration:.1f} s** this invocation", ""]
    excluded = sample.get("excluded")
    if excluded:
        lines += [f"The population leaves out {sum(excluded.values())} extracted targets, because Isabelle already "
                  f"loads their theory with its proofs ({', '.join(f'`{name}`' for name in sorted(excluded))}). "
                  "They cannot be checked in isolation.", ""]
    too_long = sample.get("too_long")
    if too_long:
        lines += [f"It also leaves out {', '.join(f'`{name}`' for name in too_long)}, because their HOL Light proofs "
                  "are too long for a model request.", ""]
    failures, files = {}, _by_file(outcomes)
    if error:
        lines.append(f"**Run stopped.** {error}")
    elif summary["inspect_only"]:
        lines.append(f"Offline inspection prepared {count - summary['blocked_targets']} targets.")
        failures = summary["selection_failures"]
    else:
        verified = sum(row["verified"] for row in outcomes)
        lines.append(f"{'Accepted by Isabelle' if direct else 'Verified'} **{verified}/{count} ({verified / count:.1%})** · "
                     f"Failed **{count - verified}**"
                     + ("" if direct else f" · Blocked before {'the request' if finished else 'Sketch'} "
                                          f"**{summary['blocked_targets']}**"))
        passed = sum(map(all, files.values()))
        lines += ["", f"Files passed **{passed}/{len(files)} ({passed / len(files):.1%})** · "
                  "A file passes only if all theorems sampled from it pass."]
        if direct:
            lines += _translation_result(outcomes)
        elif finished:
            lines += ["", "Isabelle runs each proof as it stands, in the original context and against the reference "
                      "statement. A pass proves the reference theorem."]
        elif "proof_completion" in summary:
            lines += ["", *_completion(summary, outcomes)]
        failures = Counter(category_of(row) for row in outcomes if not row["verified"])
    if failures:
        lines += ["", "| Failure category | Targets |", "|---|---:|"]
        lines.extend(f"| {category} | {number} |" for category, number in Counter(failures).most_common())
    lines += ["", f"[Failure summary](failure/{path.name})"]
    if summary and not summary["inspect_only"] and direct:
        lines += ["", *_translation_cost(outcomes, summary, llm, sending), "", *_files(files),
                  "", *_translation_targets(outcomes)]
    elif summary and not summary["inspect_only"]:
        lines += ["", *_cost(outcomes, summary, llm, sending, arm),
                  "", f"- Schedule **{summary['schedule']}** with a shared limit of {workers} workers",
                  f"- Isabelle context worker limit {summary['context_parallelism']['workers']}"]
        if "proof_parallelism" in summary:
            lines.append(f"- Isabelle proof worker limit {summary['proof_parallelism']['workers']}")
        versions = sorted({r["draft"]["prompt_version"] for r in outcomes if "draft" in r})
        if versions:
            lines.append("- Draft prompt " + ", ".join(f"`{v}`" for v in versions))
        versions = sorted({r["sketch_prompt_version"] for r in outcomes if r.get("sketch_prompt_version")})
        if versions:
            lines.append(f"- {answer_name(arm)} prompt " + ", ".join(f"`{v}`" for v in versions))
        if summary.get("completion_profile"):
            lines.append(f"- Completion prompt `{summary['completion_profile']['prompt_version']}`")
        if "source_helpers" in summary:
            lines.append(f"- Source helper proofs {summary['source_helpers']} across "
                         f"{summary['targets_with_source_helpers']} targets")
        targets = _finished_targets(outcomes, answer_name(arm)) if finished else _targets(outcomes)
        lines += ["", *_files(files), "", *targets]
    lines += ["", f"Run artifacts under `{output.relative_to(repo_path('.')).as_posix()}`."]
    write_bytes(path, ("\n".join(lines) + "\n").encode("utf-8"))

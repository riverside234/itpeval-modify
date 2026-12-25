"""Write one bounded, readable failure report for a sampled run."""

from collections import defaultdict
from html import escape

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import read_jsonl, repo_path
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.preflight_storage import write_bytes
from eval.pipeline.hol_light_to_isabelle.context_helpers.diagnostics import diagnostic_excerpt, failure_detail

STAGES = {
    "context": "Context preparation",
    "draft": "Draft generation",
    "sketch": "Sketch generation",
    "sketch_validation": "Sketch refused by the safety guard",
    "prove": "Isabelle proof check",
    "translation": "Translation request",
    "translation_guard": "Translation refused before the build",
    "isabelle": "Isabelle build",
}
PROOF_PHASES = {
    "search": "Isar command",
    "hammer": "Sledgehammer",
    "reconstruction": "reconstruction",
    "heuristic": "proof method",
    "normalization": "goal normalization",
    "facts": "fitting facts",
    "simplification": "goal simplification",
    "terminal_repair": "terminal method repair",
    "target": "target closure",
}

# What the experiments without a Sketch ask for instead.
ANSWERS = {"atp": "Proof", "itpeval-statement": "Translation"}


def answer_name(arm):
    return ANSWERS.get(arm, "Sketch")


def target_label(target, detail, answer="Sketch"):
    _, _, topic, theorem = target
    label = "`" + escape(f"{topic}/{theorem}", quote=False) + "`"
    if detail.get("line"):
        label += f" ({answer.lower()} line {detail['line']})"
    elif detail.get("preceding_line"):
        label += f" (after {answer.lower()} line {detail['preceding_line']})"
    return label


def category_of(row):
    detail = row.get("failure_detail") or {}
    category = detail.get("timeout_kind") or row.get("failure_category") or "unspecified"
    return category.replace("sketch", answer_name(row.get("arm")).lower())


def _diagnostic(value):
    # ML often prefixes the useful error with a command on its own line.
    message = str(value or "")
    primary = diagnostic_excerpt(message)
    if primary.lower().startswith("failed command") and "\n" in message:
        explanation = diagnostic_excerpt(message.partition("\n")[2])
        if explanation and explanation != primary:
            primary += " — " + explanation
    return escape(primary, quote=False)


def _attempt_lines(completion):
    lines = []
    attempts = completion.get("attempts") or ()
    initial = completion.get("initial_failure") or {}
    if attempts:
        location = f" at sketch line {initial['sketch_line']}" if initial.get("sketch_line") else ""
        lines.append(f"  - Completion triggered by `{completion.get('trigger', 'timeout')}`{location}.")
    for attempt in attempts:
        title = {"local": "Local", "feedback_repair": "Feedback Repair", "full": "Full"}.get(
            attempt["scope"], attempt["scope"])
        location = ""
        if attempt["scope"] != "full" and attempt.get("sketch_line"):
            location = f" at line {attempt['sketch_line']}"
            if attempt.get("trigger") not in {None, completion.get("trigger")}:
                location += f" after `{attempt['trigger']}`"
        status = attempt.get("status", "unknown")
        if status == "local_closed":
            status = f"closed the gap and advanced to line {attempt.get('next_sketch_line', '?')}"
        elif status == "failed" and attempt.get("stage"):
            status += " during " + {"isabelle": "Isabelle checking"}.get(attempt["stage"], attempt["stage"])
        seconds = attempt.get("elapsed_s")
        duration = f" ({seconds:.1f} s)" if seconds is not None else ""
        reason = _diagnostic(attempt.get("error"))
        lines.append(f"  - **{title}**{location} {status}{duration}" + (f" — {reason}" if reason else ""))
    if completion.get("budget_exhausted"):
        lines.append("  - The shared completion time budget ran out.")
    return lines


def write_failure_report(path, *, output, total, outcomes, inspect_only=False, error=None):
    lines = ["# Failure summary", "", f"[Run summary](../{path.name})", ""]
    groups = defaultdict(list)
    if error:
        lines.append(f"**Run stopped.** {escape(error, quote=False)}")
    else:
        if inspect_only:
            outcomes = [
                {**row, "failure_detail": failure_detail({}, row, {})}
                for row in read_jsonl(output / "inspection.jsonl") if row["status"] == "failed"
            ]
        for row in outcomes:
            if row.get("verified"):
                continue
            detail = row.get("failure_detail") or {}
            stage = STAGES.get(detail.get("stage"), "Evaluation").replace("Sketch", answer_name(row.get("arm")))
            phase = PROOF_PHASES.get(row.get("failed_phase"))
            if detail.get("stage") == "prove" and phase:
                stage = f"{stage} ({phase})"
            reason = detail.get("reason") or "The checker recorded no diagnostic message."
            groups[stage, category_of(row)].append((reason, row))

        failed = sum(len(entries) for entries in groups.values())
        if failed:
            action = "failed context preparation" if inspect_only else "did not verify"
            lines += [f"**{failed} of {total} targets** {action}."]
            for (stage, category), entries in sorted(groups.items(), key=lambda item: -len(item[1])):
                lines += ["", f"## {stage} · `{category}` ({len(entries)})", ""]
                reasons = defaultdict(list)
                for reason, row in entries:
                    reasons[reason].append(row)
                for reason, affected in reasons.items():
                    lines += [_diagnostic(reason), ""]
                    for row in affected:
                        detail = row.get("failure_detail") or {}
                        answer = answer_name(row.get("arm"))
                        label = target_label(row["target"], detail, answer)
                        reused = " · reused result" if row.get("proof_reused_from") else ""
                        lines.append(f"- {label}{reused}")
                        if detail.get("sketch_excerpt"):
                            snippet = escape(detail["sketch_excerpt"], quote=False)
                            description = answer if detail.get("line") else f"Preceding {answer} command"
                            lines.append(f"  - {description} <code>{snippet}</code>")
                        if detail.get("goal"):
                            lines.append(f"  - Open goal <code>{escape(detail['goal'], quote=False)}</code>")
                        lines.extend(_attempt_lines(row.get("proof_completion") or {}))
                    lines.append("")
        else:
            action = "completed offline inspection" if inspect_only else "verified"
            lines.append(f"All {total} targets {action}.")
    artifact_directory = output.relative_to(repo_path(".")).as_posix()
    lines += ["", f"Full diagnostics under `{artifact_directory}`."]
    write_bytes(path, ("\n".join(lines) + "\n").encode("utf-8"))

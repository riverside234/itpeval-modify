"""Write one bounded, readable failure report for a sampled run."""

from collections import defaultdict
from html import escape

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import read_jsonl, repo_path
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.preflight_storage import write_bytes
from eval.pipeline.hol_light_to_isabelle.context_helpers.diagnostics import diagnostic_excerpt, failure_detail

STAGES = {
    "context": "Context preparation",
    "sketch": "Sketch generation",
    "sketch_validation": "Sketch validation",
    "prove": "Isabelle proof check",
}
PROOF_PHASES = {
    "search": "Isar command",
    "hammer": "Sledgehammer",
    "reconstruction": "reconstruction",
    "heuristic": "proof method",
    "normalization": "goal normalization",
    "terminal_repair": "terminal method repair",
    "target": "target closure",
}


def target_label(target, detail):
    _, _, topic, theorem = target
    label = "`" + escape(f"{topic}/{theorem}", quote=False) + "`"
    if detail.get("line"):
        label += f" (sketch line {detail['line']})"
    elif detail.get("preceding_line"):
        label += f" (after sketch line {detail['preceding_line']})"
    return label


def write_failure_report(path, *, output, total, outcomes, inspect_only=False, error=None):
    lines = ["# Failure summary", "", f"[Run summary](../{path.name})", ""]
    groups = defaultdict(list)
    if error:
        lines.append(f"**Run stopped.** {escape(diagnostic_excerpt(error), quote=False)}")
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
            stage = STAGES.get(detail.get("stage"), "Evaluation")
            phase = PROOF_PHASES.get(row.get("failed_phase"))
            if detail.get("stage") == "prove" and phase:
                stage = f"{stage} ({phase})"
            category = row.get("failure_category") or "unspecified"
            reason = detail.get("reason") or "The checker recorded no diagnostic message."
            attempts = (row.get("proof_completion") or {}).get("attempts") or ()
            if attempts:
                repair_error = diagnostic_excerpt(attempts[-1].get("error"))
                reason = f"{reason} LLM completion tried {', '.join(attempt['scope'] for attempt in attempts)}."
                if repair_error:
                    reason += f" Last attempt reported {repair_error}"
            groups[stage, category, reason].append(target_label(row["target"], detail))

        failed = sum(len(targets) for targets in groups.values())
        if failed:
            action = "failed context preparation" if inspect_only else "did not verify"
            lines += [f"**{failed} of {total} targets** {action}.", ""]
            for (stage, category, reason), targets in sorted(groups.items()):
                lines.append(f"- **{stage}** (`{category}`, {len(targets)}) {escape(reason, quote=False)}")
                lines.append("  " + ", ".join(targets))
        else:
            action = "completed offline inspection" if inspect_only else "verified"
            lines.append(f"All {total} targets {action}.")
    artifact_directory = output.relative_to(repo_path(".")).as_posix()
    lines += ["", f"Full diagnostics under `{artifact_directory}`."]
    write_bytes(path, ("\n".join(lines) + "\n").encode("utf-8"))

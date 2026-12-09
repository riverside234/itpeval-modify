"""Export failure diagnostics, numbered sketches, and checked proofs from saved runs."""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from datetime import datetime, timezone
from html import escape
from pathlib import Path
from tempfile import TemporaryDirectory

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import RESULTS_DIR, read_jsonl, repo_path
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.isabelle_syntax import tokens
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.preflight_storage import write_bytes
from eval.pipeline.hol_light_to_isabelle.context_helpers.diagnostics import diagnostic_excerpt, failure_detail


# Run directories used for the original legacy-test-review archive.
LEGACY_RUNS = tuple(Path(RESULTS_DIR) / run for run in """
most-match/context_helpers/Conformal_Mappings/Bloch/expand
most-match/context_helpers/Polytope/Krein_Milman/expand
hundred-theorems/context_helpers/011_the_infinitude_of_primes/bezout_prime/expand
hundred-theorems/context_helpers/030_the_ballot_problem/all_countings/expand
hundred-theorems/context_helpers/rsum-bound/expand
hundred-theorems/v2-dsp-isabelle2026/integrable_continuous/direct
most-match/v2-dsp-isabelle2026/fsigma-gdelta-in-descending/20261104T175832Z/direct
hundred-theorems/v2-dsp-isabelle2026/poly_MVT/direct
hundred-theorems/v2-dsp-isabelle2026/norm_cauchy_schwarz/prompt-v2/direct
hundred-theorems/v2-dsp-isabelle2026/norm_cauchy_schwarz/direct
most-match/v2-dsp-isabelle2026/canonical-models-compact-canon-qfree/direct-p15
most-match/v2-dsp-isabelle2026/canonical-models-finite-subset-instance/direct-p13
hundred-theorems/v2-dsp-isabelle2026/rsum-bound/draft
""".split())


@dataclass(frozen=True)
class Attempt:
    identity: tuple[str, str, str]
    file: Path
    modified_ns: int
    record: dict


def latest_attempts(runs: list[Path] | tuple[Path, ...]) -> list[Attempt]:
    files = dict.fromkeys(
        repo_path(run if run.suffix == ".jsonl" else run / "verified.jsonl") for run in runs
    )
    root = repo_path(".")
    missing = [file.relative_to(root).as_posix() for file in files if not file.is_file()]
    if missing:
        raise ValueError("Missing verification files. Pass the available runs with --run.\n" + "\n".join(missing))

    dated = [(file, file.stat().st_mtime_ns) for file in files]
    latest = {}
    # A stable sort gives precedence to the first supplied run when file times tie.
    for file, modified in sorted(dated, key=lambda entry: entry[1], reverse=True):
        rows = read_jsonl(file)
        display_path = file.relative_to(root)
        if file.stat().st_mtime_ns != modified:
            raise ValueError(f"{display_path} changed while being read")
        if not rows:
            raise ValueError(f"No verification results in {display_path}")

        in_file = {}
        for row in rows:
            identity = (row.get("source"), row.get("topic"), row.get("isabelle_target_name") or row.get("target_key"))
            if any(not isinstance(value, str) or not value.strip() for value in identity):
                raise ValueError(f"Missing theorem identity in {display_path}")
            if type(row.get("verified")) is not bool:
                raise ValueError(f"Missing Boolean verified status for {identity[2]} in {display_path}")
            # The last row for a theorem is the latest entry within this file.
            in_file[identity] = row
        for identity, row in in_file.items():
            latest.setdefault(identity, Attempt(identity, display_path, modified, row))

    if not latest:
        raise ValueError("No verification results to export")
    return [latest[identity] for identity in sorted(latest)]


def style_screen(proof: str) -> str:
    try:
        words = [token.text for token in tokens(proof) if token.kind == "word"]
    except ValueError:
        return "Review suggested. The saved proof could not be tokenized."

    counts = Counter(words)
    lines = proof.splitlines()
    form = {"by": "Terminal `by` proof", "proof": "Structured Isar proof"}.get(
        words[0] if words else "", "Other proof form"
    )
    steps = counts["have"] + counts["show"]
    observations = f"{form}, {len(lines)} lines and {steps} `have`/`show` steps."
    flags = []
    if any(len(line) > 120 for line in lines):
        flags.append("At least one line exceeds 120 characters.")
    if counts["apply"] >= 3:
        flags.append("Review the repeated `apply` steps for readability.")
    if counts["metis"] + counts["smt"] >= 3:
        flags.append("Review the repeated `metis` or `smt` calls for clarity.")
    unfinished = sorted(set(words) & {"sorry", "oops", "admit", "sledgehammer"})
    if unfinished:
        flags.append("Review these unfinished proof commands: " + ", ".join(unfinished) + ".")
    verdict = "Review suggested." if flags else "Passes the basic style screen."
    return " ".join([verdict, observations, *flags])


def code_block(code: str, language: str) -> list[str]:
    fence = "~~~"
    while fence in code:
        fence += "~"
    return [fence + language, code, fence, ""]


def render_reports(attempts: list[Attempt]) -> dict[str, str]:
    passed = sum(attempt.record["verified"] for attempt in attempts)
    failures = [
        "# Latest test failures", "", f"{len(attempts) - passed} of {len(attempts)} latest tests failed.",
        "", "[Numbered sketches](failed-sketches.md)", "",
    ]
    successes = [
        "# Latest successful proofs", "", f"{passed} of {len(attempts)} latest tests verified.", "",
        "Style verdicts come from a static screen. The checked proof text is included for review.", "",
    ]
    sketches = [
        "# Numbered sketches for failed tests", "", "[Failure summary](failures.md)", "",
        "The `>` marker points to the referenced sketch line. An *After sketch line* reference "
        "marks the preceding command recorded by the checker.", "",
    ]
    for attempt in attempts:
        dataset, topic, name = attempt.identity
        modified = datetime.fromtimestamp(attempt.modified_ns / 1e9, timezone.utc).isoformat(timespec="seconds")
        header = [f"## {dataset} / {topic} / `{name}`", "", f"Run `{attempt.file.parent.as_posix()}` at {modified}", ""]
        row = attempt.record
        if row["verified"]:
            successes.extend(header)
            proof = (row.get("isabelle_proof") or "").strip()
            if proof:
                code = "\n".join(text for text in (row.get("isabelle_statement"), row.get("isabelle_proof_prefix"), proof)
                                 if text)
                successes.extend([style_screen(proof), "", *code_block(code, "isabelle")])
            else:
                successes.extend(["Style review unavailable. This result has no saved checked proof body.", ""])
            continue

        obligation = row.get("failed_obligation") or {}
        selection = {"status": "failed", "error": row["input_error"]} if row.get("input_error") else {}
        detail = failure_detail(row, selection, obligation)
        category = row.get("failure_category") or "unknown"
        phase = obligation.get("mode") or detail["stage"]
        reason = detail["reason"] or diagnostic_excerpt(row.get("error")) or "No diagnostic recorded."
        failures.extend([*header, f"- Category `{category}` and phase `{phase}`", f"- Reason {escape(reason, quote=False)}"])
        sketches.extend(header)
        line = detail.get("line")
        marked = line or detail.get("preceding_line")
        if marked is not None:
            reference = f"Sketch line {line}" if line is not None else f"After sketch line {marked}"
            failures.append(f"- {reference}")
            sketches.extend([f"Failure reference **{reference}**", ""])
        if obligation.get("command"):
            command = escape(diagnostic_excerpt(obligation["command"]), quote=False)
            failures.append(f"- Recorded command {command}")
        failures.append("")

        sketch = (row.get("isabelle_sketch") or "").strip()
        if not sketch:
            sketches.extend(["This result has no saved Isabelle sketch.", ""])
            continue
        lines = sketch.splitlines()
        width = len(str(len(lines)))
        numbered = "\n".join(
            f"{'>' if number == marked else ' '} {number:>{width}} | {text}"
            for number, text in enumerate(lines, 1)
        )
        if marked is not None and marked > len(lines):
            sketches.extend(["The referenced line is outside the saved sketch.", ""])
        sketches.extend(code_block(numbered, "text"))

    return {
        "failures.md": "\n".join(failures).rstrip() + "\n",
        "successful-proofs.md": "\n".join(successes).rstrip() + "\n",
        "failed-sketches.md": "\n".join(sketches).rstrip() + "\n",
    }


def export_review(runs: list[Path] | tuple[Path, ...], output_dir: Path | None = None) -> tuple[Path, int]:
    """Publish a new report directory once all three files are ready."""
    if output_dir is None:
        stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        output_dir = Path("eval-res") / f"legacy-test-review-{stamp}"
    output = repo_path(output_dir)
    if output.exists():
        raise FileExistsError(f"Output already exists. Choose a new directory: {output}")

    attempts = latest_attempts(runs)
    reports = render_reports(attempts)
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".legacy-review-", dir=output.parent) as directory:
        staged = Path(directory) / "reports"
        for name, text in reports.items():
            write_bytes(staged / name, text.encode("utf-8"))
        staged.rename(output)
    return output, len(attempts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, action="append",
                        help="Run directory or verified JSONL file. Repeat for multiple runs.")
    parser.add_argument("--output-dir", type=Path, help="New repository-local output directory")
    args = parser.parse_args()
    try:
        output, count = export_review(args.run or LEGACY_RUNS, args.output_dir)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(f"Exported {count} latest theorem results to {output.relative_to(repo_path('.')).as_posix()}")


if __name__ == "__main__":
    main()

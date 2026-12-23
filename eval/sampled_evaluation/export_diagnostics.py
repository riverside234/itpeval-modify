"""Extract the evidence for prompt work from verified.jsonl into a small tracked file.

    python -m eval.sampled_evaluation.export_diagnostics --verified "$RUN/verified.jsonl"

The export has one JSON line per target. Every target keeps its Sketch and the
Sketch commands that failed. Failed targets also keep the source proof, the
Isabelle references from the prompt, the open goal and each search attempt.
Backend metadata, hashes, theory templates and successful steps are left out,
and absolute folder paths are removed.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import key, repo_path, write_jsonl

DEFAULT_DIR = "eval-res/failure"
STATEMENT_FIELDS = ("isabelle_statement", "isabelle_proof_prefix", "hol_light_statement")
RESULT_FIELDS = ("sketch_prompt_version", "sketch_error", "failure_category", "isabelle_sketch",
                 "isabelle_translation", "search_summary", "verify_duration_seconds")
FAILURE_FIELDS = ("hol_light_proof", "draft", "failed_obligation", "proof_completion")
STEP_FIELDS = ("mode", "line", "source_state", "duration_seconds", "timeout_scope", "repair_reason", "command")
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
        limit = CANDIDATE_CHARS if step.get("mode") in {"heuristic", "normalization"} else ERROR_CHARS
        row["error"] = _clip(step.get("error") or "", limit)
        steps.append(row)
    return steps


def diagnostic(record):
    verified = record.get("verified") is True
    fields = STATEMENT_FIELDS + RESULT_FIELDS + (() if verified else FAILURE_FIELDS)
    result = {"target": list(key(record)), "sample_idx": record.get("sample_idx", 0), "verified": verified}
    result.update((name, record[name]) for name in fields if record.get(name) not in (None, "", [], {}))
    if not verified:
        references = record.get("isabelle_prompt_context")
        if references:
            result["isabelle_references"] = references
        if record.get("verify_error"):
            result["error"] = _clip(record["verify_error"], ERROR_CHARS)
        if not record.get("isabelle_sketch") and record.get("sketch_response_content"):
            result["sketch_response_content"] = record["sketch_response_content"]
    result["failed_steps"] = _failed_steps(record)
    return _without_paths(result)


def default_output(verified):
    """Name the export after the run, such as hundred-theorems-n60-seed-42-expand-diagnostics.jsonl."""
    parts = verified.parent.parts
    if "sampled" not in parts or "context_helpers" not in parts:
        raise ValueError("give --output for a file outside a sampled run")
    dataset = parts[parts.index("context_helpers") - 1]
    run = parts[parts.index("sampled") + 1:]
    return repo_path(Path(DEFAULT_DIR) / ("-".join((dataset, *run)) + "-diagnostics.jsonl"))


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
    rows = []
    # Each saved row can hold megabytes of backend metadata, so keep one at a time.
    with verified.open(encoding="utf-8") as stream:
        for line in stream:
            if line.strip():
                record = json.loads(line)
                if not (failed_only and record.get("verified") is True):
                    rows.append(diagnostic(record))
    if not rows:
        raise ValueError(f"no matching results in {verified}")
    write_jsonl(output, rows)
    return output, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--verified", required=True, help="Completed evaluation's verified.jsonl")
    parser.add_argument("--output", help=f"Output JSONL that git tracks (default: named after the run in {DEFAULT_DIR})")
    parser.add_argument("--failed-only", action="store_true", help="Leave out the verified targets")
    args = parser.parse_args()
    try:
        output, rows = export_diagnostics(args.verified, args.output, failed_only=args.failed_only)
    except (KeyError, OSError, ValueError) as exc:
        parser.error(str(exc))
    failed = sum(not row["verified"] for row in rows)
    print(f"Exported {len(rows)} targets ({failed} failed) to {output} ({output.stat().st_size / 1024:.0f} KB)")


if __name__ == "__main__":
    main()

"""DSP-specific input, cohort and artifact identities (independent of v2_itpeval)."""
from __future__ import annotations

import json
import re
from pathlib import Path

from ..common import (fingerprint, key, public_record, read_jsonl, repo_path,
                      require_source, select, sha256, summarize, write_jsonl)
from ..inventory import inventory_hol_declarations
from ..preflight_storage import replace_file
from ..theory_context import validate_context, normalize_body
from ..isabelle_syntax import tokens
from ...context_helpers.prompts import BUNDLE_DIGEST, BUNDLE_FIELD, validate_bundle
from ...isabelle_references import proof_context, reference_default
from ...most_match_pipeline.context import has_dependency_context, validate_prompt_context

SCHEMA_VERSION = "hol_light_to_isabelle_dsp_v2"
ISABELLE_VERSION = "Isabelle2026"
MODES = ("draft", "hol-light-proof")
DEFAULT_SKETCH_SOURCE = "hol-light-proof"
SKETCH_VALIDATOR_VERSION = "isabelle_sketch_structure_v2"
CONTEXT_FIELDS = ("isabelle_statement", "isabelle_theory_template",
                  "isabelle_context_before_target", "isabelle_proof_prefix",
                  "isabelle_target_proof_span", "isabelle_target_name")
SOURCE_FIELDS = ("hol_light_statement", "hol_light_proof", "hol_light_reference_context")
DRAFT_PROVENANCE_FIELDS = ("draft_model", "draft_prompt_version", "draft_prompt_sha256",
                           "draft_fingerprint", "draft_generated_at", "draft_response")


def draft_provenance(record: dict) -> dict:
    """Identical text from distinct Draft generations is a distinct experiment input."""
    return {name: record[name] for name in DRAFT_PROVENANCE_FIELDS if name in record}


def sample_cohort(record: dict, mode: str) -> str:
    """Group compatible sample indices, excluding per-sample outputs and timings."""
    fields = CONTEXT_FIELDS + ("metadata", "input_fingerprint", "sketch_model",
        "sketch_prompt_version", "sketch_prompt_sha256", "sketch_validator_version")
    fields += (("draft", "draft_error") + DRAFT_PROVENANCE_FIELDS
               if mode == "draft" else (*SOURCE_FIELDS, BUNDLE_FIELD))
    return fingerprint({name: record.get(name) for name in fields})


def validate_mode(mode: str) -> str:
    if mode not in MODES:
        raise ValueError("sketch_source must be draft or hol-light-proof")
    return mode


def cli_mode(explicit: str | None, *, drafts: str | None = None) -> str:
    """New CLI runs default to direct; an explicit --drafts keeps old commands valid.

    Do not change legacy Python API defaults or reinterpret saved artifact modes.
    """
    return validate_mode(explicit or ("draft" if drafts else DEFAULT_SKETCH_SOURCE))


def clean_record(record: dict, mode: str) -> dict:
    result = public_record(record)
    if validate_mode(mode) == "hol-light-proof":
        result = {k: v for k, v in result.items()
                  if (k == "draft_used" or not k.startswith("draft")) and k != "informal_proof"}
    return result


def mode_of(record: dict, default: str = "draft") -> str:
    return validate_mode(record.get("sketch_source", default))


def envelope(mode: str) -> dict:
    return {"schema_version": SCHEMA_VERSION, "pipeline": "v2-dsp",
            "sketch_source": validate_mode(mode), "draft_used": mode == "draft",
            "expected_isabelle_version": ISABELLE_VERSION}


def require_text(record: dict, name: str) -> str:
    value = record.get(name)
    if not isinstance(value, str) or not value.strip():
        raise ValueError("missing nonempty " + name)
    return value


def input_metadata(record: dict, sketch_source: str = "draft") -> dict:
    mode = validate_mode(sketch_source)
    if record.get("sketch_source", mode) != mode:
        raise ValueError("input Sketch mode differs from requested mode")
    if record.get("input_error"):
        raise ValueError(record["input_error"])
    context = validate_context(record)
    bundle = validate_bundle(record)
    if bundle is not None and (mode != "hol-light-proof" or not has_dependency_context(record)):
        raise ValueError("source helper bundles require a dependency-aware direct Sketch input")
    if has_dependency_context(record):
        validate_prompt_context(record)
    metadata = {**context.metadata, **envelope(mode)}
    if "isabelle_prompt_context" in record:
        metadata["draft_context_policy"] = "bounded_retrieved_masked_context"
        metadata["isabelle_prompt_context_sha256"] = sha256(require_text(record, "isabelle_prompt_context"))
    if mode == "draft":
        draft = require_text(record, "draft")
        if record.get("draft_error"):
            raise ValueError("a successful saved mathematical Draft is required")
        metadata["draft_sha256"] = sha256(draft)
        consumed = {"draft": draft}
    else:
        consumed = {name: require_text(record, name) for name in SOURCE_FIELDS}
        reference = consumed["hol_light_reference_context"]
        masked = inventory_hol_declarations(reference, masked=True)
        name = require_text(record, "hol_light_target_name")
        matches = [item for item in masked if item.name == name]
        if len(matches) != 1 or " ".join(matches[0].statement.split()) != " ".join(
                consumed["hol_light_statement"].split()):
            raise ValueError("selected HOL Light statement does not match masked reference")
        if consumed["hol_light_proof"].strip().upper() in {"SORRY", "ADMIT", ""}:
            raise ValueError("direct mode requires the completed selected HOL Light proof")
        expected = record.get("metadata", {}).get("hol_light_stmt_sha256")
        if expected and sha256(reference) != expected:
            raise ValueError("proof-masked HOL Light reference hash mismatch")
        metadata.update({name + "_sha256": sha256(value) for name, value in consumed.items()})
        metadata.pop("draft_context_policy", None)
        if bundle is not None:
            consumed[BUNDLE_DIGEST] = metadata[BUNDLE_DIGEST] = record["metadata"]["context_experiment"][BUNDLE_DIGEST]
    reference = proof_context(record)
    if reference is not None:
        metadata["isabelle_prompt_context_sha256"] = sha256(reference)
        if mode == "draft":
            metadata["draft_context_policy"] = "isabelle_reference_proofs"
    metadata["input_fingerprint"] = fingerprint({
        **envelope(mode), "consumed": consumed,
        "target_context": {name: record.get(name, "") for name in CONTEXT_FIELDS},
        "metadata": record.get("metadata"),
    })
    if record.get("sketch_fingerprint") and record.get("input_fingerprint") != metadata["input_fingerprint"]:
        raise ValueError("stale saved Sketch input fingerprint")
    return metadata


def validate_artifacts(records: list[dict], mode: str) -> None:
    """Reject mixed/legacy outputs even when only an unrelated target was selected."""
    for row in records:
        if (row.get("schema_version") != SCHEMA_VERSION or row.get("pipeline") != "v2-dsp"
                or row.get("sketch_source") != mode
                or row.get("expected_isabelle_version") != ISABELLE_VERSION
                or row.get("draft_used") is not (mode == "draft")):
            raise ValueError("incompatible DSP artifact: use a separate Isabelle2026/mode output file; "
                             "old PISA results cannot be resumed")
        backend = row.get("backend_metadata") or {}
        if backend and (backend.get("backend") != "isabelle-native"
                        or backend.get("isabelle_version") != ISABELLE_VERSION):
            raise ValueError("incompatible native backend in reused DSP artifact")


def load_inputs(path, *, mode: str, samples: bool = False, artifacts: bool = False,
                topic=None, target_key=None, limit=None) -> list[dict]:
    rows = read_jsonl(path)
    if artifacts:
        validate_artifacts(rows, mode)
    else:
        for row in rows:
            if row.get("pipeline") == "v2-dsp":
                validate_artifacts([row], mode)
            elif row.get("sketch_source", mode) != mode:
                raise ValueError("mixed Sketch input modes")
    latest, cohorts, current_cohort = {}, {}, {}
    for row in rows:
        identity = (key(row), int(row["sample_idx"])) if samples else key(row)
        latest[identity] = clean_record(row, mode)
        if samples:
            if row.get("failure_category") == "missing_sketch":
                # Synthetic denominator rows have no generation settings. Keep
                # them as failures without making them the newest model/prompt.
                cohorts[identity] = None
            else:
                cohorts[identity] = current_cohort[key(row)] = sample_cohort(row, mode)
    # A rerun may change model/prompt/input and generate fewer sample indices.
    # Never borrow the remaining indices from an older configuration, even if
    # those older attempts passed and the newest generation failed.
    selected = select((row for identity, row in latest.items()
                       if not samples or cohorts[identity] is None
                       or cohorts[identity] == current_cohort.get(key(row))),
                      topic=topic, target_key=target_key)
    if limit is not None:
        if limit < 1:
            raise ValueError("limit must be positive")
        wanted = list(dict.fromkeys(key(row) for row in selected))[:limit]
        selected = [row for row in selected if key(row) in wanted]
    return selected


def align_samples(records: list[dict], expected: list[dict] | None, samples: int | None,
                  *, mode: str) -> list[dict]:
    if expected is None:
        return records
    if samples is None or samples < 1:
        raise ValueError("expected_samples must be positive with a target cohort")
    latest = {(key(row), int(row["sample_idx"])): row for row in records}
    result = []
    fields = CONTEXT_FIELDS + ("metadata",) + (
        ("draft", "draft_error") + DRAFT_PROVENANCE_FIELDS if mode == "draft" else (*SOURCE_FIELDS, BUNDLE_FIELD))
    for target in expected:
        for index in range(samples):
            row = latest.get((key(target), index))
            if row is not None and mode_of(row) == mode and all(
                    row.get(name, "") == target.get(name, "") for name in fields):
                result.append(row)
            else:
                result.append({**clean_record(target, mode), **envelope(mode), "sample_idx": index,
                               "sketch_error": "missing or stale Sketch for selected input/context",
                               "failure_category": "missing_sketch"})
    return result


def save_results(path, records: list[dict], *, mode: str, preserve_unselected=False,
                 expected=None, expected_samples=None) -> dict:
    validate_artifacts(records, mode)
    destination = repo_path(path)
    previous = read_jsonl(destination) if destination.is_file() else []
    validate_artifacts(previous, mode)
    # Replace the whole selected target, not only the current sample indices:
    # otherwise decreasing K leaves old successes in the verified artifact.
    active = {key(row) for row in records}
    retained = [row for row in previous if key(row) not in active]
    stored = (retained if preserve_unselected else []) + records
    temporary = write_jsonl(destination.with_name(destination.name + ".tmp"), stored)
    replace_file(temporary, destination)
    summary = summarize_results(records, mode=mode, expected=expected, expected_samples=expected_samples)
    summary["stored_samples"] = len(stored)
    summary_path = destination.with_suffix(".summary.json")
    temporary_summary = summary_path.with_name(summary_path.name + ".tmp")
    temporary_summary.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    replace_file(temporary_summary, summary_path)
    return summary


def proof_completion_summary(records: list[dict]) -> dict:
    by_trigger = {}
    repairs = {"attempted": 0, "closed": 0}
    for row in records:
        report = row.get("proof_completion")
        if report:
            counts = by_trigger.setdefault(report["trigger"], {"attempted": 0, "verified": 0})
            counts["attempted"] += 1
            counts["verified"] += int(report["verified"])
            for attempt in report.get("attempts", ()):
                if attempt["scope"] == "feedback_repair":
                    repairs["attempted"] += 1
                    repairs["closed"] += int(attempt["status"] in {"local_closed", "verified"})
    return {"feedback_repair": repairs,
            "attempted": sum(count["attempted"] for count in by_trigger.values()),
            "verified": sum(count["verified"] for count in by_trigger.values()),
            "by_trigger": by_trigger}


def summarize_results(records: list[dict], *, mode: str, expected=None, expected_samples=None) -> dict:
    """Describe the evaluated selection, including the settings actually saved."""
    summary = summarize(records, expected=expected, expected_samples=expected_samples)
    summary["summary_scope"] = "current_selection"
    summary.update(envelope(mode))
    summary["proof_completion"] = proof_completion_summary(records)
    summary["missing_samples"] = summary.get("missing_samples", 0) + sum(
        row.get("failure_category") == "missing_sketch" for row in records)
    # Count the shared Draft once per target, and Sketch usage once per sample.
    def usage(rows, field):
        totals = {}
        for row in rows:
            for name, value in (row.get(field, {}).get("usage") or {}).items():
                if isinstance(value, (float, int)) and not isinstance(value, bool):
                    totals[name] = totals.get(name, 0) + value
        return totals
    unique = {key(row): row for row in expected or records}
    summary["llm_usage"] = {"draft": usage(unique.values(), "draft_response") if mode == "draft" else {},
                            "sketch": usage(records, "sketch_response")}
    def profiles(rows, field):
        distinct = {fingerprint(row[field]): row[field] for row in rows if row.get(field)}
        return [distinct[digest] for digest in sorted(distinct)]
    summary["llm_profiles"] = {
        "draft": profiles(unique.values(), "draft_model") if mode == "draft" else [],
        "sketch": profiles(records, "sketch_model"),
    }
    # Only count the current check's steps. Replay-only rows may also carry
    # historical native_search metadata from an earlier verification.
    steps = [row.get("step_results") or [] for row in records]
    gap_modes = {"heuristic", "normalization", "hammer", "reconstruction", "terminal_repair"}
    summary["search_activity"] = {
        "samples_with_native_search": sum(any(s.get("mode") in gap_modes | {"search"}
                                              for s in sample) for sample in steps),
        "samples_with_gap_filling": sum(any(s.get("mode") in gap_modes for s in sample) for sample in steps),
        "samples_with_sledgehammer": sum(any(s.get("mode") == "hammer" for s in sample) for sample in steps),
        "heuristic_attempts": sum(s.get("mode") == "heuristic" for sample in steps for s in sample),
        "sledgehammer_calls": sum(s.get("mode") == "hammer" for sample in steps for s in sample),
        "reconstruction_attempts": sum(s.get("mode") == "reconstruction" for sample in steps for s in sample),
        "terminal_method_timeouts": sum(s.get("timeout_scope") == "terminal_method"
                                       for sample in steps for s in sample),
        "terminal_repair_attempts": sum(s.get("mode") == "terminal_repair" for sample in steps for s in sample),
        "terminal_repair_successes": sum(s.get("mode") == "terminal_repair" and bool(s.get("success"))
                                         for sample in steps for s in sample),
    }
    return summary


def output_path(path, *, results_dir: str, filename: str, mode: str, config=None,
                records: list[dict] | None = None) -> str:
    if path is not None:
        return str(path)
    profile = "api"
    data = config.to_metadata() if config is not None else None
    if data is None and records:
        models = {fingerprint(r["sketch_model"]): r["sketch_model"] for r in records if r.get("sketch_model")}
        if len(models) == 1:
            data = next(iter(models.values()))
        elif models:
            profile = "mixed_sketch_models_" + fingerprint(sorted(models))[:10]
    if data is not None:
        profile = ("qwen_vllm" if data.get("provider") == "vllm" or data.get("backend") == "vllm" else "api") + "_" + fingerprint(data)[:10]
        if mode == "draft":
            providers = {(r.get("draft_model") or {}).get("provider", "openai") for r in records or []}
            if providers != {"openai"} and providers:
                profile = ("qwen_draft_" if providers == {"vllm"} else "mixed_drafts_") + profile
    default = (Path(results_dir) / "v2-dsp-isabelle2026" /
               ("direct" if mode == "hol-light-proof" else "draft") / profile / filename)
    return str(reference_default(default, records or ()))


# Standard Isar outer commands cannot be methods inside a terminal `by`.
# Keep this deliberately lexical: Isabelle remains the full syntax/type checker.
_ISAR_COMMANDS = frozenset("""
proof qed by apply apply_end done have show hence thus then from with using
unfolding fix assume presume let note next case also finally moreover ultimately
obtain consider define subgoal prefer defer back sledgehammer
""".split())


# Parse.name accepts quoted and qualified method names, including decimal
# escapes in strings. Reject admission controls and executable ML in either
# spelling, without searching inside mathematical propositions/cartouches.
_UNSAFE_PROOF_NAMES = frozenset("""
tactic raw_tactic Skip_Proof skip_proof cheat quick_and_dirty smt_oracle
""".split())


def normalize_proof(proof: str, *, allow_hammer: bool = False, allow_fact_prefix: bool = False) -> str:
    body = normalize_body(proof, allow_hammer=allow_hammer, allow_fact_prefix=allow_fact_prefix)
    for token in tokens(body):
        if token.kind not in {"word", "string"}:
            continue
        name = token.text
        if token.kind == "string":
            name = re.sub(r'\\([0-9]{3}|["\\])',
                          lambda m: chr(int(m[1])) if m[1].isdigit() else m[1], name[1:-1])
        if (re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", name)
                and name.rsplit(".", 1)[-1] in _UNSAFE_PROOF_NAMES):
            raise ValueError("proof contains forbidden method or admission setting: " + name)
    return body


def normalize_sketch(proof: str, *, allow_hammer: bool = True, allow_fact_prefix: bool = False) -> str:
    body = normalize_proof(proof, allow_hammer=allow_hammer, allow_fact_prefix=allow_fact_prefix)
    items = tokens(body)
    for index, token in enumerate(items):
        if token.kind == "word" and token.text == "by":
            following = items[index + 1] if index + 1 < len(items) else None
            if following is None or (following.kind == "word" and following.text in _ISAR_COMMANDS):
                line = body.count("\n", 0, token.start) + 1
                raise ValueError(f"line {line}: by requires a proof method, not an Isar command "
                                 "or empty body; use proof - ... qed for have/show steps")
    if items[0].text == "by":
        methods = items[1:]
        if any(item.kind == "word" and item.text in _ISAR_COMMANDS for item in methods):
            raise ValueError("a terminal by proof cannot contain further Isar commands; "
                             "use proof - ... qed for a structured proof")
        # Pure.thy's `by` accepts one or two Method.parse expressions. Bare names
        # are individual expressions; arguments/sequences belong in parentheses.
        # Do not reject Isabelle's valid `unfold` method or two-method proofs.
        if len(methods) > 2 and all(item.kind in {"word", "string"} for item in methods):
            raise ValueError("by accepts one or two method expressions, not a sequence of bare "
                             "names; parenthesize method arguments and combinators, e.g. "
                             "by (unfold definition_fact, rule supporting_fact). "
                             "Indentation does not sequence tactics in Isabelle")
    for token in items:
        if token.kind == "word" and token.text == "sledgehammer":
            start = body.rfind("\n", 0, token.start) + 1
            end = body.find("\n", token.end)
            if end < 0:
                end = len(body)
            if [t.text for t in tokens(body[start:end])] != ["sledgehammer"]:
                raise ValueError("sledgehammer must be a standalone command without parameters")
    return body

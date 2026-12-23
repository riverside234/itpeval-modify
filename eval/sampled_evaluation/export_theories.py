"""Export checked Isabelle proofs as individual theory files for Isabelle/jEdit."""

from __future__ import annotations

import argparse
from pathlib import Path
import re

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import fingerprint, key, read_jsonl, repo_path
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.isabelle_syntax import tokens
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.preflight_storage import write_bytes
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.theory_context import validate_context
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.input_contract import normalize_proof
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search import (
    NativeFailure, import_tokens, locate_distribution_files, quote, resolve_imports, stage_auxiliary_files,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.runtime import DspConfig


def _theory_prefix(record, context, config):
    search = record.get("native_search") or {}
    if not isinstance(search, dict):
        raise ValueError("invalid saved native search metadata")
    saved = search.get("import_resolution") or record.get("import_resolution")
    prefix = context.prefix
    if saved is None:
        prefix, _ = resolve_imports(prefix, config, theory_name=context.theory_name)
    else:
        if not isinstance(saved, dict):
            raise ValueError("invalid saved Isabelle import resolution")
        imports = import_tokens(prefix)
        original = [token.text.strip('"') for token in imports]
        resolved = saved.get("resolved_imports")
        if (saved.get("original_imports") != original or not isinstance(resolved, list)
                or len(resolved) != len(original)):
            raise ValueError("saved Isabelle imports do not match the original theory header")
        for token, before, after in reversed(list(zip(imports, original, resolved))):
            if before == after:
                continue
            qualification = r"[A-Za-z_][A-Za-z_0-9.+-]*\." + re.escape(before)
            if not isinstance(after, str) or not re.fullmatch(qualification, after):
                raise ValueError(f"invalid saved Isabelle import for {before}")
            prefix = prefix[:token.start] + quote(after) + prefix[token.end:]
        prefix = locate_distribution_files(prefix)

    # The native harness inherits Main through DSP_Native.
    if record.get("verification_method") == "isabelle2026_native_completion" or search:
        imports = import_tokens(prefix)
        if all(token.text.strip('"') not in {"Main", "HOL.Main"} for token in imports):
            first = imports[0].start
            prefix = prefix[:first] + "Main " + prefix[first:]
    return prefix


def _render(record, config):
    context = validate_context(record)
    proof = record.get("isabelle_proof")
    if not isinstance(proof, str) or not proof.strip():
        raise ValueError("verified row is missing the completed Isabelle proof")
    # Keep the exact oracle, any using/unfolding prefix, and the active scopes.
    target = context.theory(normalize_proof(proof))[len(context.prefix):]
    prefix = _theory_prefix(record, context, config)
    begin = next(token for token in tokens(prefix) if token.kind == "word" and token.text == "begin")
    background = (
        "\n\n(* Evaluation background. Earlier masked lemmas may be admitted. *)\n"
        "declare [[quick_and_dirty = true]]\n"
    )
    theory = (prefix[:begin.end] + background + prefix[begin.end:].rstrip()
              + "\n\ndeclare [[quick_and_dirty = false, smt_oracle = false]]\n\n"
              "(* Translated target proof. *)\n" + target)
    return context.theory_name, prefix, theory.encode("utf-8")


def export_theories(verified_path: str | Path, output_dir: str | Path,
                    *, config: DspConfig | None = None) -> list[Path]:
    """Write one openable theory per passed sample, preserving the original theory names."""
    output = repo_path(output_dir)
    if repo_path(verified_path).is_relative_to(output):
        raise ValueError("use a separate output folder for the Isabelle theories")
    config = config or DspConfig(session_roots=("external/afp-2026/thys",))
    plans = {}
    for record in read_jsonl(verified_path):
        if record.get("verified") is not True:
            continue
        identity = key(record)
        label = "-".join(re.sub(r"[^A-Za-z0-9_]+", "-", part).strip("-")[:28] for part in identity[2:])
        digest = fingerprint([identity, record.get("sample_idx", 0)])[:12]
        try:
            theory_name, prefix, data = _render(record, config)
        except (ValueError, NativeFailure) as exc:
            raise ValueError(f"{identity[2]}/{identity[3]}: {exc}") from exc
        path = output / f"{label}-{digest}" / f"{theory_name}.thy"
        if repo_path(path) != path:
            raise ValueError(f"Isabelle export path resolves to a different location: {path}")
        if path in plans:
            raise ValueError(f"duplicate verified sample for {identity[2]}/{identity[3]}")
        if path.exists() and path.read_bytes() != data:
            raise ValueError(f"Isabelle file already has different contents: {path}. Choose a new output folder.")
        plans[path] = (theory_name, prefix, data)

    unexpected = next((path for path in output.rglob("*.thy") if path not in plans), None)
    if unexpected is not None:
        raise ValueError(f"output already contains a different set of theories: {unexpected}. Choose a new output folder.")
    output.mkdir(parents=True, exist_ok=True)
    for path, (theory_name, prefix, data) in plans.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        stage_auxiliary_files(prefix, theory_name, config, path.parent)
        if not path.exists():
            write_bytes(path, data)
    return list(plans)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verified", required=True, help="Completed evaluation's verified.jsonl")
    parser.add_argument("--output-dir", required=True, help="Repository-local folder for the exported theories")
    parser.add_argument("--config", help="Original Isabelle2026 config for imports and required auxiliary files")
    args = parser.parse_args()
    try:
        config = DspConfig.load(args.config) if args.config else None
        paths = export_theories(args.verified, args.output_dir, config=config)
    except (KeyError, OSError, ValueError, NativeFailure) as exc:
        parser.error(str(exc))
    print(f"Exported {len(paths)} Isabelle theories to {repo_path(args.output_dir)}")


if __name__ == "__main__":
    main()

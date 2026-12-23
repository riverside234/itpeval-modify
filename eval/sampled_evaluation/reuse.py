"""Reuse only compatible Mode B artifacts from the same seeded evaluation."""

from __future__ import annotations

import json

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import (
    append_jsonl, fingerprint, key, public_record, repo_path,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.checker import CHECKER_VERSION
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.generate_sketch import (
    completed_generation, sketch_identity,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.input_contract import (
    normalize_proof, validate_artifacts,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.prove import verification_identity
from eval.pipeline.hol_light_to_isabelle.context_helpers.prompts import direct_prompt_version


def sibling_samples(run, dataset, seed):
    """Largest saved cohort first, including pre-nested-sampling manifests."""
    candidates = []
    for manifest in run.parent.glob(f"n*-seed-{seed}/sample.json"):
        path = manifest.parent
        if path == run:
            continue
        saved = json.loads(repo_path(manifest).read_text(encoding="utf-8"))
        count = saved.get("count")
        if (saved.get("version") == 1 and saved.get("dataset") == dataset
                and saved.get("seed") == seed and type(count) is int and count > 0
                and path.name == f"n{count}-seed-{seed}"):
            candidates.append((path, saved))
    return sorted(candidates, key=lambda item: -item[1]["count"])


def rows(path):
    # Stream large saved Isabelle theories one at a time.
    path = repo_path(path)
    if path.is_file():
        with path.open(encoding="utf-8") as stream:
            for line in stream:
                if line.strip():
                    yield json.loads(line)


def backend_key(backend):
    # A commit containing only reports has no effect on the Isabelle job.
    # Keep the native adapter hashes, heaps, prover binaries and sources.
    ignored = {"itpeval_commit"}
    if backend.get("native_adapter_sha256"):
        ignored.add("backend_fingerprint")
    return fingerprint({k: v for k, v in backend.items() if k not in ignored})


def finished(row):
    if row.get("verified") is True:
        return True
    # Keep completed negative evaluations when growing the cohort. Do not
    # freeze transport, toolchain or malformed-input failures into new runs.
    if row.get("verified") is not False or not row.get("native_search"):
        return False
    transient = {"worker_failure", "toolchain_error", "protocol_error", "import_error", "import_build_error",
                 "resource_error", "capability_error", "context_error", "input_error"}
    if row.get("failure_category") in transient:
        return False
    return not any(a.get("stage") == "generation" or a.get("failure_category") in transient
                   for a in (row.get("proof_completion") or {}).get("attempts", ()))


class SampleCache:
    """Read other runs without changing their inputs, reports or checkpoints.

    `context_arms` names the experiments that open the same Isabelle contexts.
    """

    def __init__(self, base, output, sample, *, resume, context_arms=()):
        self.base, self.output = base, output
        self.sketch_sources, self.proof_sources = {}, {}
        self.context_hits = 0
        self.dirs, self.context_dirs = [], []
        if resume:
            siblings = sibling_samples(base.parent, sample["dataset"], sample["seed"])
            cohorts = [base.parent, *(path for path, _ in siblings)]
            for cohort in cohorts:
                arm = cohort / base.name
                # The matching baseline is authoritative for paired comparisons.
                choices = [arm, arm / output.relative_to(base), *sorted(arm.glob("proof-completion*"))]
                self.dirs.extend(folder for folder in dict.fromkeys(choices) if folder.is_dir())
            others = [cohort / name for name in context_arms if name != base.name for cohort in cohorts]
            self.context_dirs = self.dirs + [folder for arm in others for folder in (arm, *sorted(arm.glob("proof-completion*")))]

    def restore_contexts(self, prepared, backend):
        current = backend_key(backend)
        missing = {}
        for row, report, _ in prepared:
            if report["status"] != "failed":
                stamp = fingerprint([current, row])
                report["context_identity"] = stamp
                missing[stamp] = report
        for folder in self.context_dirs:
            if not missing:
                break
            for old in rows(folder / "selection.jsonl"):
                stamp = old.get("context_identity")
                if old.get("status") == "selected" and stamp in missing and "resolved_imports" in old:
                    report = missing.pop(stamp)
                    report.update(resolved_imports=old["resolved_imports"], context_reused=True,
                                  context_check_s=0.0)
                    self.context_hits += 1

    def restore(self, exported, reports, dataset, llm, config, backend, completion):
        if not self.dirs or backend is None:
            return {}
        mode, expected = dataset.sketch_source, {}
        for row, report in zip(exported, reports):
            if report["status"] == "failed":
                continue
            identity = sketch_identity(row, mode, report["prompt_sha256"], llm.to_metadata(), 0,
                                       input_fingerprint=row["input_fingerprint"])
            version = direct_prompt_version(row, dataset.prompt_version)
            expected[key(row)] = (identity, version)
        sketches, last = {}, {}
        for folder in self.dirs:
            if folder != self.output and len(sketches) == len(expected):
                continue
            found = {}
            for row in rows(folder / "sketches.jsonl"):
                target = key(row)
                if folder == self.output:
                    last[target] = row
                if (target in sketches or target not in expected or row.get("sample_idx") != 0
                        or expected[target] != (row.get("sketch_fingerprint"), row.get("sketch_prompt_version"))
                        or not completed_generation(row, keep_rejections=True)):
                    continue
                validate_artifacts([row], mode)
                if not row.get("sketch_error"):
                    normalize_proof(row["isabelle_sketch"], allow_hammer=True)
                found[target] = public_record(row)
            sketches.update(found)
            self.sketch_sources.update(dict.fromkeys(found, folder))
        for target, sketch in sketches.items():
            if sketch != last.get(target):
                append_jsonl(self.output / "sketches.jsonl", sketch)

        cached = {}
        current = backend_key(backend)
        for folder in self.dirs:
            if len(cached) == len(sketches):
                break
            # Never import native-only verdicts as completion results or vice versa.
            if folder.name != self.output.name:
                continue
            for row in rows(folder / "verified.jsonl"):
                target = key(row)
                if (target not in sketches or target in self.proof_sources
                        or row.get("checker_version") != CHECKER_VERSION or not finished(row)):
                    continue
                validate_artifacts([row], mode)
                prior = row.get("backend_metadata") or {}
                if backend_key(prior) != current or row.get("isabelle_sketch") != sketches[target].get("isabelle_sketch"):
                    continue
                sketch = sketches[target]
                # Check the stored identity against the exact Sketch (including
                # its generated text), configuration and completion profile.
                old = verification_identity(sketch, config, prior, mode, completion)
                if row.get("verify_fingerprint") != old:
                    continue
                identity = verification_identity(sketch, config, backend, mode, completion)
                cached[identity] = row
                self.proof_sources[target] = folder
        return cached

    def pair_baseline(self, outcomes, results):
        if self.base == self.output:
            return
        by_target = {tuple(outcome["target"]): outcome for outcome in outcomes}
        native = {key(row): row for row in results if row.get("backend_metadata")}
        for row in rows(self.base / "verified.jsonl"):
            target = key(row)
            result = native.get(target)
            if not result or not finished(row) or not row.get("isabelle_sketch"):
                continue
            fields = ("checker_version", "sketch_fingerprint", "sketch_prompt_version", "isabelle_sketch")
            if (all(row.get(name) == result.get(name) for name in fields)
                    and backend_key(row.get("backend_metadata") or {}) == backend_key(result["backend_metadata"])):
                by_target[target]["baseline_verified"] = row["verified"]

    def provenance(self, target):
        return {name: source[target].relative_to(repo_path(".")).as_posix()
                for name, source in (("sketch_reused_from", self.sketch_sources),
                                     ("proof_reused_from", self.proof_sources)) if target in source}

"""Extract compact, shareable diagnostics from saved verification results."""

from contextlib import redirect_stdout
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import read_jsonl, repo_path, write_jsonl
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.preflight_storage import write_json
from eval.sampled_evaluation import export_diagnostics as module


def step(mode, success, command, error="", **extra):
    return {"mode": mode, "success": success, "line": "2", "command": command, "error": error, **extra}


def saved_record(name, *, verified):
    return {
        "source": "hundred-theorems", "theorem_id": 98, "topic": "098_bertrand", "target_key": name,
        "sample_idx": 0, "verified": verified, "isabelle_statement": f'lemma {name}: "0 < k"',
        "hol_light_proof": "ARITH_TAC", "isabelle_sketch": 'proof -\n  have "0 < (2::nat)" by ring\nqed',
        "source_helper_bundle": {"helpers": [{"name": "HELPER", "statement": "0 < 1", "proof": "HELPER_PROOF_TAC"}]},
        "isabelle_prompt_context": "lemma known: True", "backend_metadata": {"heaps": "x" * 10000},
        "workdir": "/data/lab/user/work", "failure_category": None if verified else "timeout",
        "verify_error": "" if verified else 'failed in "/data/lab/user/work/DSP_Driver.thy"',
        "failed_obligation": None if verified else {"goal_diagnostic": "0 < 2 / 3 \\<and> a/b/c"},
        "step_results": [
            step("search", True, "proof -"),
            step("search", False, "by ring", 'Undefined method: "ring"'),
            step("heuristic", False, "by simp", "g" * 5000),
            step("hammer", False, "sledgehammer", "Timeout", timeout_scope="hammer"),
        ],
    }


class DiagnosticsExportTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(dir=repo_path("."))
        self.addCleanup(temporary.cleanup)
        self.run = Path(temporary.name) / "hundred-theorems/context_helpers/sampled/n2-seed-1/expand"
        self.verified = write_jsonl(self.run / "verified.jsonl", [
            saved_record("bad", verified=False), saved_record("good", verified=True)])
        self.output = Path(temporary.name) / "out/diagnostics.jsonl"

    def test_keeps_failure_evidence_without_metadata_or_paths(self):
        module.export_diagnostics(self.verified, self.output)
        text = self.output.read_text(encoding="utf-8")
        self.assertNotIn("backend_metadata", text)
        self.assertNotIn("/data/lab", text)
        bad, good = read_jsonl(self.output)
        self.assertEqual([s["mode"] for s in bad["failed_steps"]], ["search", "heuristic", "hammer"])
        self.assertLess(len(bad["failed_steps"][1]["error"]), 500)
        self.assertIn("DSP_Driver.thy", bad["error"])
        self.assertEqual(bad["failed_obligation"]["goal_diagnostic"], "0 < 2 / 3 \\<and> a/b/c")
        self.assertEqual(bad["isabelle_references"], "lemma known: True")
        self.assertEqual([s["command"] for s in good["failed_steps"]], ["by ring"])
        self.assertNotIn("hol_light_proof", good)
        self.assertIn("isabelle_sketch", good)

    def test_adds_helper_statements_and_the_usage_of_the_same_result(self):
        targets = [row["target"] for row in module.export_diagnostics(self.verified, self.output)[1]]
        write_jsonl(self.run / "outcomes.jsonl", [
            {"target": targets[0], "verified": False, "failure_category": "timeout", "input_tokens": 7, "sketch_s": None},
            {"target": targets[1], "verified": False, "failure_category": "timeout", "input_tokens": 9}])
        _, (bad, good) = module.export_diagnostics(self.verified, self.output)
        self.assertEqual({"input_tokens": 7}, bad["usage"])
        self.assertNotIn("usage", good)  # An outcome of an earlier invocation.
        self.assertEqual([{"name": "HELPER", "statement": "0 < 1"}], bad["helper_lemmas"])
        self.assertNotIn("HELPER_PROOF_TAC", self.output.read_text(encoding="utf-8"))
        self.assertNotIn("helper_lemmas", good)

    def save_sample(self, folder, count, records=()):
        write_jsonl(folder / "records.jsonl", list(records))
        write_json(folder / "sample.json", {"version": 1, "dataset": "hundred-theorems", "count": count, "seed": 1})

    def test_marks_the_targets_of_smaller_samples(self):
        self.save_sample(self.run.parent, 2)
        self.save_sample(self.run.parent.with_name("n1-seed-1"), 1, [saved_record("bad", verified=False)])
        self.save_sample(self.run.parent.with_name("n9-seed-1"), 9, [saved_record("good", verified=True)])
        _, (bad, good) = module.export_diagnostics(self.verified, self.output)
        self.assertEqual(["n1-seed-1"], bad["earlier_samples"])
        self.assertNotIn("earlier_samples", good)  # Only a larger sample holds it.

    def test_warns_about_an_unfinished_run(self):
        for count, warned in ((3, True), (2, False)):
            self.save_sample(self.run.parent, count)
            with redirect_stdout(io.StringIO()) as printed:
                module.export_diagnostics(self.verified, self.output)
            self.assertEqual(warned, "only 2 of 3" in printed.getvalue())

    def test_names_a_run_by_its_options(self):
        options = dict(dataset="hundred-theorems", count=100, seed=42)
        for extra, folder in (({}, "expand"), ({"experiment": "itpeval"}, "itpeval"),
                              ({"model": "claude-sonnet-5-5"}, "expand-claude-sonnet-5-5")):
            path = module.run_results(**options, **extra)
            self.assertEqual(("n100-seed-42", folder, "verified.jsonl"), path.parts[-3:])
            self.assertEqual(f"hundred-theorems-n100-seed-42-{folder}-diagnostics.jsonl", module.default_output(path).name)
        with self.assertRaisesRegex(ValueError, "no results in"):
            module.export_diagnostics(self.run / "missing/verified.jsonl", self.output)

    def test_finds_a_run_by_the_name_of_its_report(self):
        name = "hundred-theorems-n325-seed-42-expand"
        self.assertEqual(module.run_results(dataset="hundred-theorems", count=325, seed=42), module.named_results(name))
        self.assertEqual(module.named_results(name), module.named_results(name + ".md"))
        with self.assertRaisesRegex(ValueError, "not the name of a run"):
            module.named_results("n325-seed-42")
        completed = write_jsonl(self.run / "proof-completion/verified.jsonl", [saved_record("bad", verified=True)])
        with patch.object(module, "sample_folder", return_value=self.run.parent):
            for suffix, path in (("", self.verified), ("-proof-completion", completed)):
                self.assertEqual(path, module.named_results("hundred-theorems-n2-seed-1-expand" + suffix))

    def test_failed_only(self):
        _, rows = module.export_diagnostics(self.verified, self.output, failed_only=True)
        self.assertEqual([row["target"][3] for row in rows], ["bad"])

    def test_default_name_and_ignored_output(self):
        self.assertEqual(module.default_output(self.verified),
                         repo_path("eval-res/failure/hundred-theorems-n2-seed-1-expand-diagnostics.jsonl"))
        with patch.object(module, "is_ignored", return_value=True):
            with self.assertRaisesRegex(ValueError, "git ignores"):
                module.export_diagnostics(self.verified, self.output)
        self.assertFalse(self.output.exists())


if __name__ == "__main__":
    unittest.main()

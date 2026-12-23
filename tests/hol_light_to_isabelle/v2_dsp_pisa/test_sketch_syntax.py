"""Regressions from the pulled real-run failures; no model or native calls."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from eval.pipeline.inference.client import GeneratedText
from eval.pipeline.hol_light_to_isabelle.common import RESULTS_DIR, repo_path, read_jsonl, write_jsonl
from eval.pipeline.hol_light_to_isabelle.extract_hol_light import extract_records
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp_pisa.generate_sketch import generate_sketches
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp_pisa.input_contract import normalize_proof

MODULE = "eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp_pisa."
FIXTURE = json.loads((Path(__file__).parent / "fixtures/DSP_Sketch_Syntax.json").read_text(encoding="utf-8"))


class SketchSyntaxTests(unittest.TestCase):
    def test_isabelle_judges_the_form_of_a_sketch(self):
        # A form check here used to refuse valid proofs. Isabelle reports malformed ones.
        for proof in [*(FIXTURE[name] for name in (
                          "draft_invalid", "direct_invalid", "draft_corrected", "direct_corrected")),
                      "by", "using assms by simp", "apply (rule fact)\ndone",
                      "unfolding f_def\nproof (induct n)\n case 0 show ?case by simp\nqed simp_all",
                      'proof - have "True" sledgehammer show ?thesis by simp qed',
                      'by (fact "sorry") (* sorry *)']:
            with self.subTest(proof=proof):
                self.assertEqual(proof, normalize_proof(proof, allow_hammer=True))
        for proof in ["", "by sorry", "proof -\n oops", "by simp\nlemma fake: False"]:
            with self.subTest(proof=proof), self.assertRaises(ValueError):
                normalize_proof(proof, allow_hammer=True)

    def test_generation_keeps_visible_content_usage_and_every_sample(self):
        base = repo_path(RESULTS_DIR)
        base.mkdir(parents=True, exist_ok=True)
        record = extract_records(topic="circle_average", target_key="circleAverage_center_independent")[0]
        record["draft"] = "Unfold the definitions and apply integral_shift."
        metadata = {"model": "fixture", "usage": {"input_tokens": 20, "output_tokens": 10}}
        with tempfile.TemporaryDirectory(prefix="sketch-syntax-", dir=base) as folder:
            source = Path(folder) / "records.jsonl"
            write_jsonl(source, [record])
            for number, (mode, answer, error) in enumerate([
                    ("draft", FIXTURE["draft_invalid"], ""), ("hol-light-proof", FIXTURE["direct_invalid"], ""),
                    ("draft", "by sorry", "forbidden command"), ("hol-light-proof", "by sorry", "forbidden command")]):
                with self.subTest(mode=mode, error=error):
                    output = Path(folder) / f"{number}.jsonl"
                    response = GeneratedText("<think>HIDDEN_REASONING</think>\n~~~isabelle\n" +
                                             answer + "\n~~~", metadata)
                    with patch(MODULE + "generate_sketch.call_draft_model", return_value=response):
                        generate_sketches(input_path=source, output_path=output,
                                          sketch_source=mode, samples=2)
                    rows = read_jsonl(output)
                    self.assertEqual(2, len(rows))
                    self.assertEqual([0, 1], [row["sample_idx"] for row in rows])
                    for row in rows:
                        self.assertEqual("sketch_error" if error else None, row["failure_category"])
                        self.assertIn(error, row["sketch_error"] or "")
                        self.assertEqual("" if error else answer, row["isabelle_sketch"])
                        self.assertIn(answer, row["sketch_response_content"])
                        self.assertEqual(metadata, row["sketch_response"])
                        self.assertIn("sketch_validator_version", row)
                    self.assertNotIn("HIDDEN_REASONING", output.read_text(encoding="utf-8"))

    def test_changed_validator_invalidates_saved_generation_even_with_same_prompt(self):
        base = repo_path(RESULTS_DIR)
        base.mkdir(parents=True, exist_ok=True)
        record = extract_records(topic="circle_average", target_key="circleAverage_center_independent")[0]
        record["draft"] = "Unfold the definitions and apply integral_shift."
        with tempfile.TemporaryDirectory(prefix="sketch-resume-", dir=base) as folder:
            source, output = Path(folder) / "records.jsonl", Path(folder) / "sketches.jsonl"
            write_jsonl(source, [record])
            options = dict(input_path=source, output_path=output)
            with patch(MODULE + "generate_sketch.call_draft_model", return_value="by simp") as model:
                self.assertEqual(1, generate_sketches(**options))
                self.assertEqual(0, generate_sketches(**options))
                with patch(MODULE + "generate_sketch.SKETCH_VALIDATOR_VERSION", "changed-validator"):
                    self.assertEqual(1, generate_sketches(**options))
                self.assertEqual(2, model.call_count)
            rows = read_jsonl(output)
            self.assertEqual(rows[0]["sketch_prompt_sha256"], rows[1]["sketch_prompt_sha256"])
            self.assertNotEqual(rows[0]["sketch_fingerprint"], rows[1]["sketch_fingerprint"])


if __name__ == "__main__":
    unittest.main()

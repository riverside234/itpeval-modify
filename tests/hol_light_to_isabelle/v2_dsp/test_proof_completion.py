"""Offline checks for advancing across native Isabelle proof obligations."""
from pathlib import Path
import unittest
from unittest.mock import Mock, patch

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp import checker, proof_completion
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.input_contract import proof_completion_summary
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.preflight import control_record
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.runtime import DspConfig
from eval.pipeline.hol_light_to_isabelle.context_helpers.prompts import BUNDLE_FIELD


class CompletionTests(unittest.TestCase):
    def setUp(self):
        prefix = "proof -\n assume h: P\n have a: P\n "
        middle = "\n have b: P using a\n "
        end = "\n show P using b by assumption\nqed"
        self.record = control_record(prefix + "sledgehammer" + middle + "sledgehammer" + end,
                                     conclusion=r"P \<Longrightarrow> P")
        self.first = dict(proof_before=prefix, command="sledgehammer", line="4", goals=["P"],
                          proof_after=middle + "sledgehammer" + end, assumptions=["P"], chained_facts=[])
        self.second = dict(self.first, proof_before=prefix + "\nusing h by assumption\n" + middle,
                           proof_after=end, line="6", chained_facts=["P"])
        self.initial = dict(success=False, target_closed=False, failure_category="timeout", error="timeout",
                            completion_site=self.first, step_results=[
                                dict(mode="hammer", source_state="1", success=False, error="timeout")])
        self.later = dict(success=False, target_closed=False, failure_category="missing_reconstruction",
                          error="reconstruction failed", completion_site=self.second, step_results=[
                              dict(mode="reconstruction", source_state="1", success=False,
                                   timeout_scope="candidate", command="by (metis a)")])
        self.proof = self.second["proof_before"] + "by assumption" + end
        self.closed = dict(success=True, target_closed=True, step_results=[], isabelle_proof=self.proof)
        self.rejected = dict(success=False, target_closed=False, failure_category="sketch_step_failure",
                             error="Undefined fact bad", completion_feedback={
                                 "line": "2", "command": "using bad", "goals": ["Q"],
                                 "assumptions": ["inner_premise"], "chained_facts": ["inner_fact"]})
        self.native = Mock()
        self.checker = checker.Checker(DspConfig(), native_factory=lambda _: self.native)
        self.checker.directory = Mock(return_value=Path("unused"))
        self.completion = proof_completion.ProofCompletion(Mock())
        self.completion._generate = Mock(side_effect=["using h by assumption", "by assumption", "by simp"])

    def check(self):
        return self.checker.check(self.record, proof_completion=self.completion, backend_metadata={"fixture": True})

    def test_helper_with_a_long_proof_keeps_its_statement(self):
        helpers = [{"name": "LONG_FACT", "statement": "P", "proof": "A_TAC THEN " * 900 + "B_TAC", "references": {}},
                   {"name": "SHORT_FACT", "statement": "Q", "proof": "C_TAC", "references": {}}]
        record = {**self.record, BUNDLE_FIELD: {"helpers": helpers}}
        prompt = proof_completion.build_prompt(record, "", {}, site=self.first).user_prompt
        quote = chr(96)
        self.assertIn(f"let LONG_FACT = {quote}P{quote};;", prompt)
        self.assertNotIn("A_TAC", prompt)
        self.assertIn("C_TAC", prompt)

    def test_local_patch_retained_when_another_have_times_out(self):
        self.native.request.side_effect = [self.initial, self.later, self.closed]
        result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual(self.proof, result["isabelle_proof"])
        self.assertNotIn("failed_obligation", result)
        report = result["proof_completion"]
        self.assertTrue(report["verified"])
        self.assertEqual("4", report["initial_failure"]["sketch_line"])
        self.assertEqual([("local", "4", "local_closed"), ("local", "6", "verified")],
                         [(a["scope"], a["sketch_line"], a["status"]) for a in report["attempts"]])
        _, first, second = self.native.request.call_args_list
        self.assertTrue(first.kwargs["capture_completion_site"])
        self.assertNotEqual(first.kwargs["directory"], second.kwargs["directory"])
        self.assertEqual(self.second, second.kwargs["completion_site"])
        self.assertEqual("by assumption", second.args[1])
        prompt = self.completion._generate.call_args.args[0].user_prompt
        self.assertIn(self.second["proof_before"].strip(), prompt)
        self.assertIn("NATIVE FAILURE PHASE\nreconstruction_timeout", prompt)
        self.assertIn("by (metis a)", prompt)

    def test_later_local_and_full_failures_report_the_unresolved_site(self):
        failed = dict(success=False, target_closed=False, error="No such fact", failure_category="sketch_step_failure")
        self.native.request.side_effect = [self.initial, self.later, failed, failed]
        result = self.check()
        self.assertFalse(result["verified"])
        self.assertFalse(result["proof_completion"]["verified"])
        self.assertEqual("6", result["failed_obligation"]["line"])
        self.assertEqual("reconstruction_timeout", result["failed_obligation"]["timeout_kind"])
        self.assertEqual(["local_closed", "failed", "failed"],
                         [a["status"] for a in result["proof_completion"]["attempts"]])
        self.assertFalse(self.native.request.call_args.kwargs["capture_completion_site"])
        prompt = self.completion._generate.call_args.args[0].user_prompt
        self.assertIn("FAILED SKETCH COMMAND AT LINE 6", prompt)
        self.assertIn(self.second["proof_before"].strip(), prompt)

    def test_feedback_restarts_at_original_site_and_keeps_the_repair_for_the_next_gap(self):
        self.native.request.side_effect = [self.initial, self.rejected, self.later, self.closed]
        self.completion._generate.side_effect = [
            "<think>private text</think>proof -\n using bad\n show P by simp\nqed",
            "using h by assumption", "by assumption"]
        result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        attempts = result["proof_completion"]["attempts"]
        self.assertEqual([("local", "failed"), ("feedback_repair", "local_closed"), ("local", "verified")],
                         [(x["scope"], x["status"]) for x in attempts])
        _, first, retry, later = self.native.request.call_args_list
        self.assertEqual(first.kwargs["completion_site"], retry.kwargs["completion_site"])
        self.assertNotEqual(first.kwargs["directory"], retry.kwargs["directory"])
        self.assertIn("using h by assumption", later.kwargs["completion_site"]["proof_before"])
        prompts = [call.args[0].user_prompt for call in self.completion._generate.call_args_list]
        for text in ("REJECTED LOCAL PROOF\nproof -", "Undefined fact bad", "FAILED LINE IN THE REJECTED PROOF\n2",
                     "FAILED COMMAND IN THE REJECTED PROOF\nusing bad", "BOUNDARY\nP",
                     "SUBGOALS AT FAILURE (diagnostic only)\nQ", "inner_fact", "inner_premise"):
            self.assertIn(text, prompts[1])
        self.assertNotIn("private text", str(prompts) + str(result))
        self.assertNotIn("Undefined fact bad", prompts[2])
        self.assertEqual({"attempted": 1, "closed": 1}, proof_completion_summary([result])["feedback_repair"])

    def test_one_repair_then_one_full_with_latest_error_and_time_reserved(self):
        self.native.request.side_effect = [
            self.initial, self.rejected, {**self.rejected, "error": "Failed to apply rule"}, self.closed]
        clock = Mock()
        clock.monotonic.return_value = 100.0

        def generate(prompt, deadline):
            if "REJECTED LOCAL PROOF" in prompt.user_prompt:
                self.assertEqual(260.0, deadline)
                return "by (rule bad)"
            if "EXACT COMMAND TO REPLACE" in prompt.user_prompt:
                self.assertEqual(250.0, deadline)
                clock.monotonic.return_value = 120.0
                return "using bad by assumption"
            self.assertIn("LOCAL COMPLETION DIAGNOSTIC\nFailed to apply rule", prompt.user_prompt)
            self.assertEqual(400.0, deadline)
            return "by assumption"

        self.completion._generate.side_effect = generate
        with patch.object(checker, "time", clock), patch.object(proof_completion, "time", clock):
            result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual(["local", "feedback_repair", "full"],
                         [a["scope"] for a in result["proof_completion"]["attempts"]])
        self.assertIsNone(self.native.request.call_args.kwargs["completion_site"])
        self.assertEqual({"attempted": 1, "closed": 0}, proof_completion_summary([result])["feedback_repair"])

    def test_validator_error_allows_one_correction_and_still_rejects_placeholders(self):
        self.completion._generate.side_effect = ["by sorry", "sledgehammer", "by assumption"]
        self.native.request.side_effect = [self.initial, self.closed]
        result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual(2, self.native.request.call_count)
        self.assertIn("VALIDATOR DIAGNOSTIC", self.completion._generate.call_args_list[1].args[0].user_prompt)
        self.assertEqual(["validation", "validation", "isabelle"],
                         [a["stage"] for a in result["proof_completion"]["attempts"]])

    def test_repair_can_be_disabled_without_disabling_full_completion(self):
        self.checker.config = DspConfig(feedback_repair_enabled=False)
        self.native.request.side_effect = [self.initial, self.rejected, self.closed]
        result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual(["local", "full"], [a["scope"] for a in result["proof_completion"]["attempts"]])

    def test_no_feedback_after_inference_error(self):
        self.completion._generate.side_effect = [RuntimeError("API unavailable"), "by assumption"]
        self.native.request.side_effect = [self.initial, self.closed]
        result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual(["local", "full"], [a["scope"] for a in result["proof_completion"]["attempts"]])

    def test_repeated_site_never_loops(self):
        self.later["completion_site"] = self.first
        self.native.request.side_effect = [self.initial, self.later, self.closed]
        result = self.check()
        attempts = result["proof_completion"]["attempts"]
        self.assertEqual(["local", "full"], [a["scope"] for a in attempts])
        self.assertIn("did not advance", attempts[0]["error"])

    def test_later_obligations_share_one_time_budget(self):
        clock = Mock()
        clock.monotonic.return_value = 100.0

        def respond(*args, action, **kwargs):
            if action == "search":
                return self.initial
            clock.monotonic.return_value = 401.0
            return self.later

        self.native.request.side_effect = respond
        with patch.object(checker, "time", clock), patch.object(proof_completion, "time", clock):
            result = self.check()
        self.assertFalse(result["verified"])
        self.assertTrue(result["proof_completion"]["budget_exhausted"])
        self.assertEqual("6", result["failed_obligation"]["line"])
        self.completion._generate.assert_called_once()

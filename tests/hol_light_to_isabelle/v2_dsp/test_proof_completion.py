"""Offline checks for advancing across native Isabelle proof obligations."""
from pathlib import Path
import unittest
from unittest.mock import Mock, patch

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp import checker, proof_completion
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.preflight import control_record
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.runtime import DspConfig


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
        self.native = Mock()
        self.checker = checker.Checker(DspConfig(), native_factory=lambda _: self.native)
        self.checker.directory = Mock(return_value=Path("unused"))
        self.completion = proof_completion.ProofCompletion(Mock())
        self.completion._generate = Mock(side_effect=["using h by assumption", "by assumption", "by simp"])

    def check(self):
        return self.checker.check(self.record, proof_completion=self.completion, backend_metadata={"fixture": True})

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

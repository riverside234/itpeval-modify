"""Offline checks for advancing across native Isabelle proof obligations."""
from dataclasses import replace
from pathlib import Path
import unittest
from unittest.mock import Mock, patch

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp import checker, proof_completion
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.input_contract import proof_completion_summary
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.preflight import control_record
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.runtime import DspConfig
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.sketch_prompt import (
    OWN_STEPS, STATEMENT_RULES, helper_rules, proof_state_rules,
)
from eval.pipeline.hol_light_to_isabelle.context_helpers.prompts import BUNDLE_FIELD


class CompletionTests(unittest.TestCase):
    def setUp(self):
        prefix = "proof -\n assume h: P\n have a: P\n "
        middle = "\n have b: P using a\n "
        end = "\n show P using b by assumption\nqed"
        self.record = control_record(prefix + "sledgehammer" + middle + "sledgehammer" + end,
                                     conclusion=r"P \<Longrightarrow> P")
        self.first = dict(proof_before=prefix, command="sledgehammer", line="4", goals=["P"],
                          proof_after=middle + "sledgehammer" + end, chained_facts=[], open_types=[],
                          variables=["P :: bool"], local_facts=["h: P"], library_facts=["near_lemma: ?A \\<or> P"])
        self.second = dict(self.first, proof_before=prefix + "\nusing h by assumption\n" + middle,
                           proof_after=end, line="6", chained_facts=["P"], local_facts=["h: P", "a: P"])
        # After Sledgehammer the worker looks for more facts and simplifies the goal, so
        # the timeout that leaves the gap open is not the last step.
        more = [dict(mode="facts", source_state="1", success=False, error="Found no proof",
                     command="longer chain of library rules"),
                dict(mode="simplification", source_state="1", success=False, command="apply auto", error="no progress")]
        self.initial = dict(success=False, target_closed=False, failure_category="timeout", error="timeout",
                            completion_site=self.first, step_results=[
                                dict(mode="search", source_state="0", success=True, line="3", command="have a: P"),
                                dict(mode="hammer", source_state="1", success=False, error="timeout"), *more])
        self.later = dict(success=False, target_closed=False, failure_category="missing_reconstruction",
                          error="reconstruction failed", completion_site=self.second, step_results=[
                              dict(mode="search", source_state="0", success=True, line="5", command="have b: P"),
                              dict(mode="hammer", source_state="1", success=True),
                              dict(mode="reconstruction", source_state="1", success=False, error="Timeout after 60s",
                                   timeout_scope="candidate", command="by (metis a)"), *more])
        self.proof = self.second["proof_before"] + "by assumption" + end
        self.closed = dict(success=True, target_closed=True, step_results=[], isabelle_proof=self.proof)
        self.rejected = dict(success=False, target_closed=False, failure_category="sketch_step_failure",
                             error="Undefined fact bad", completion_feedback={
                                 "line": "2", "command": "using bad", "goals": ["Q"], "chained_facts": ["inner_fact"],
                                 "open_types": [], "variables": [], "local_facts": ["h: P", "s1: inner_premise"],
                                 "library_facts": ["near_lemma: ?A \\<or> P", "inner_lemma: Q"]},
                             step_results=[dict(mode="completion", source_state="0", success=False)])
        self.native = Mock()
        self.checker = checker.Checker(DspConfig(proof_completion_timeout_s=300), native_factory=lambda _: self.native)
        self.checker.directory = Mock(return_value=Path("unused"))
        self.completion = proof_completion.ProofCompletion(Mock())
        self.completion._generate = Mock(side_effect=["using h by assumption", "by assumption", "by simp"])

    def check(self):
        return self.checker.check(self.record, proof_completion=self.completion, backend_metadata={"fixture": True})

    def prompts(self):
        return [call.args[0].user_prompt for call in self.completion._generate.call_args_list]

    def test_prover_follows_the_sketch_rules_that_do_not_depend_on_search(self):
        system = proof_completion.SYSTEM_PROMPT
        for rules in (STATEMENT_RULES, OWN_STEPS, proof_state_rules("source"), helper_rules("source")):
            self.assertIn(rules, system)
        for phrase in ("nlinarith and omega do not exist", "whose exact name and statement you know",
                       "rejects all of it at the first step that fails", "The same call fails again",
                       "simp and auto need the ; fail", "often stop at a small side goal",
                       "rewrite the chained facts too", "sledgehammer is not allowed"):
            self.assertIn(phrase, system)
        for phrase in ("leave a gap", "at a gap", "WHAT TO LEAVE TO SEARCH"):
            self.assertNotIn(phrase, system)

    def test_local_request_shows_the_step_and_the_facts_that_it_can_use(self):
        site = dict(self.first, goals=["P", "Q"], open_types=["'a"], chained_facts=["c0"],
                    local_facts=[r"\<open>unnamed\<close>", "h:\n  P"])
        obligation = {"timed_reconstructions": ["by (metis x)"], "step_error": "Failed to finish proof",
                      "stuck_goals": {"method": "auto", "goals": "1. 0 < n"}}
        prompt = proof_completion.build_prompt(self.record, "", obligation, scope="local", site=site)
        self.assertEqual(proof_completion.PROMPT_VERSION, prompt.version)
        user = prompt.user_prompt
        shown = ["STEP TO REPLACE (line 4 of the sketch)\n~~~\nsledgehammer", "VARIABLES IN SCOPE\n~~~\nP :: bool",
                 "has no name and is cited like that)\n~~~\n\\<open>unnamed\\<close>\nh: P\n~~~",
                 "LIBRARY FACTS NEAR THE GOAL (name: statement)\n~~~\nnear_lemma: ?A \\<or> P",
                 "by (metis x)", "ERROR OF THE STEP\n~~~\nFailed to finish proof",
                 "GOALS THAT auto LEFT OPEN (they can show what the step lacks)\n~~~\n1. 0 < n",
                 "CHAINED FACTS\n~~~\nc0", "GOALS OF THE STEP\n~~~\nP\n\nQ",
                 "The type 'a in this goal is not a type of the target", "TASK: REPLACE THE STEP"]
        self.assertEqual(sorted(shown, key=user.index), shown)
        # The parts that are the same for every attempt come first, for the prompt cache.
        self.assertLess(user.index("EXACT ORACLE ISABELLE DECLARATION"), user.index("PROOF BEFORE THE STEP"))
        self.assertIn(r"by (rule r[OF a1 b1]) fails when a1 and b1 are chained", user.replace("\n", " "))
        obligation["step_error"] += " (line 4):\ngoal (1 subgoal):\n 1. 0 < n"  # The step was by auto.
        user = proof_completion.build_prompt(self.record, "", obligation, scope="full", site=site).user_prompt
        self.assertIn("ERROR OF THE FAILED STEP", user)
        self.assertNotIn("LEFT OPEN", user)

    def test_helper_with_a_long_proof_keeps_its_statement(self):
        helpers = [{"name": "LONG_FACT", "statement": "P", "proof": "A_TAC THEN " * 1600 + "B_TAC", "references": {}},
                   {"name": "SHORT_FACT", "statement": "Q", "proof": "C_TAC", "references": {}}]
        record = {**self.record, BUNDLE_FIELD: {"helpers": helpers}}
        prompt = proof_completion.build_prompt(record, "", {}, scope="local", site=self.first).user_prompt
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
        self.assertEqual("hammer_timeout", report["trigger"])
        self.assertEqual("4", report["initial_failure"]["sketch_line"])
        self.assertEqual([("local", "4", "local_closed"), ("local", "6", "verified")],
                         [(a["scope"], a["sketch_line"], a["status"]) for a in report["attempts"]])
        _, first, second = self.native.request.call_args_list
        self.assertTrue(first.kwargs["capture_completion_site"])
        self.assertNotEqual(first.kwargs["directory"], second.kwargs["directory"])
        self.assertEqual(self.second, second.kwargs["completion_site"])
        self.assertEqual("by assumption", second.args[1])
        prompt = self.prompts()[-1]
        self.assertIn(self.second["proof_before"].strip(), prompt)
        self.assertIn("PROOFS THAT TOOK TOO LONG", prompt)
        self.assertIn("by (metis a)", prompt)

    def test_later_local_and_full_failures_report_the_unresolved_site(self):
        failed = dict(success=False, target_closed=False, error="No such fact", failure_category="sketch_step_failure")
        self.native.request.side_effect = [self.initial, self.later, failed, failed]
        result = self.check()
        self.assertFalse(result["verified"])
        self.assertFalse(result["proof_completion"]["verified"])
        # The report names the gap that is still open, not the last search on it.
        self.assertIn("(line 6): Timeout after 60s", result["verify_error"])
        self.assertNotIn("no progress", result["verify_error"])
        self.assertEqual("6", result["failed_obligation"]["line"])
        self.assertEqual("reconstruction_timeout", result["failed_obligation"]["timeout_kind"])
        self.assertEqual(["local_closed", "failed", "failed"],
                         [a["status"] for a in result["proof_completion"]["attempts"]])
        self.assertFalse(self.native.request.call_args.kwargs["capture_completion_site"])
        prompt = self.prompts()[-1]
        self.assertIn("FAILED STEP AND REST OF THE SKETCH (from line 6 of the sketch)\n~~~\nsledgehammer", prompt)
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
        prompts = self.prompts()
        for text in ("REJECTED REPLACEMENT OF THE STEP\n~~~\nproof -", "ERROR\n~~~\nUndefined fact bad",
                     "FAILED COMMAND (line 2 of the replacement)\n~~~\nusing bad", "GOALS OF THE STEP\n~~~\nP",
                     "GOALS THERE\n~~~\nQ", "CHAINED FACTS THERE\n~~~\ninner_fact",
                     # Only what the request does not show already.
                     "NEW FACTS IN SCOPE THERE (name: statement)\n~~~\ns1: inner_premise\n~~~",
                     "MORE LIBRARY FACTS NEAR THE GOAL THERE (name: statement)\n~~~\ninner_lemma: Q\n~~~"):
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
            if "TASK: CORRECT" in prompt.user_prompt:
                self.assertEqual(260.0, deadline)
                return "by (rule bad)"
            if "TASK: REPLACE" in prompt.user_prompt:
                self.assertEqual(250.0, deadline)
                clock.monotonic.return_value = 120.0
                return "using bad by assumption"
            # A full proof can use the accepted part and learns what did not work.
            for text in ("ACCEPTED PART: PROOF BEFORE THE FAILED STEP\n~~~\nproof -", "ERROR\n~~~\nFailed to apply rule",
                         "REJECTED REPLACEMENT OF THE STEP\n~~~\nby (rule bad)", "TASK: WRITE THE WHOLE PROOF"):
                self.assertIn(text, prompt.user_prompt)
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

    def test_mistake_after_an_accepted_replacement_goes_to_a_full_proof(self):
        later_mistake = dict(success=False, target_closed=False, failure_category="sketch_step_failure",
                             error="Type unification failed", step_results=[
                                 dict(mode="completion", source_state="0", success=True),
                                 dict(mode="search", source_state="1", success=False, command="have b: 0")])
        self.native.request.side_effect = [self.initial, later_mistake, self.closed]
        result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual(["local", "full"], [a["scope"] for a in result["proof_completion"]["attempts"]])
        prompt = self.prompts()[-1]
        self.assertIn("ACCEPTED REPLACEMENT OF THE FAILED STEP\n~~~\nusing h by assumption", prompt)
        self.assertIn("ERROR IN THE REST OF THE SKETCH\n~~~\nType unification failed", prompt)

    def test_validator_error_allows_one_correction_and_still_rejects_placeholders(self):
        self.completion._generate.side_effect = ["by sorry", "sledgehammer", "by assumption"]
        self.native.request.side_effect = [self.initial, self.closed]
        result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual(2, self.native.request.call_count)
        prompt = self.prompts()[1]
        self.assertIn("REJECTED REPLACEMENT OF THE STEP\n~~~\nby sorry", prompt)
        self.assertIn("ERROR\n~~~\nValueError", prompt)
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
        self.assertNotIn("API unavailable", self.prompts()[-1])

    def test_repeated_site_never_loops(self):
        self.later["completion_site"] = self.first
        self.native.request.side_effect = [self.initial, self.later, self.closed]
        result = self.check()
        attempts = result["proof_completion"]["attempts"]
        self.assertEqual(["local", "full"], [a["scope"] for a in attempts])
        self.assertIn("did not advance", attempts[0]["error"])

    def test_gap_that_the_time_limit_cut_off_is_a_gap_for_the_prover(self):
        """The end of an attempt can come before Sledgehammer starts on a later gap. What was accepted stays."""
        self.later.update(failure_category="timeout", error="whole-target deadline exceeded", step_results=[
            dict(mode="search", source_state="0", success=True, line="5", command="have b: P"),
            dict(mode="heuristic", source_state="1", success=False, command="by auto", error="Failed to finish proof")])
        self.native.request.side_effect = [self.initial, self.later, self.closed]
        result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual([("local", "hammer_timeout"), ("local", "target_timeout")],
                         [(a["scope"], a["trigger"]) for a in result["proof_completion"]["attempts"]])
        # A command such as unfolding is not a gap. Text for a gap could not take its place.
        for command, trigger in (("unfolding b_def", None), ("sledgehammer", "target_timeout"),
                                 ("by(simp add: b_def)", "target_timeout")):
            site = dict(self.second, command=command)
            self.assertEqual(trigger, proof_completion.completion_trigger(self.later, {}, site))

    def reject(self, category="sketch_step_failure", site=True):
        """The first result of a Sketch with a claim that Isabelle refuses. Its own proof can stay."""
        failed = 'have b: "P = 0"'
        self.first.update(command=failed, step_kind="command", own_proof=" using a\n sledgehammer",
                          proof_after="\n show P using b by assumption\nqed", goals=["P"], line="5")
        self.initial = dict(success=False, target_closed=False, failure_category=category,
                            error=f"failed command: {failed}\nType unification failed", step_results=[
                                dict(mode="search", source_state="0", success=True, line="3", command="have a: P"),
                                dict(mode="search", source_state="1", success=False, line="5", command=failed,
                                     error=f'Type unification failed\nAt command "have" (line 5)')])
        if site:
            self.initial["completion_site"] = self.first

    def test_rejected_step_gets_a_task_of_its_own(self):
        self.reject()
        obligation = checker.failure_obligation(self.initial["step_results"])
        self.assertEqual("Type unification failed", obligation["step_error"])
        prompt = proof_completion.build_prompt(self.record, "", obligation, scope="local", site=self.first).user_prompt
        shown = ['STEP TO REPLACE (line 5 of the sketch)\n~~~\nhave b: "P = 0"\n~~~',
                 "SKETCH AFTER THE STEP (first the proof of the claim)\n~~~\n using a\n sledgehammer\n show P",
                 "ERROR OF THE STEP\n~~~\nType unification failed\n~~~", "GOALS OF THE BLOCK WITH THE STEP\n~~~\nP",
                 "TASK: CORRECT THE REJECTED STEP", proof_completion.COMMAND_RULES]
        self.assertEqual(sorted(shown, key=prompt.index), shown)
        self.assertNotIn(proof_completion.LOCAL_RULES, prompt)
        previous = {"proof": "have b: Q", "error": "bad", "state": {}}
        prompt = proof_completion.build_prompt(self.record, "", obligation, scope="feedback_repair", site=self.first,
                                               previous=previous).user_prompt
        self.assertIn("TASK: CORRECT THE REJECTED REPLACEMENT", prompt)
        self.assertIn(proof_completion.COMMAND_RULES, prompt)
        prompt = proof_completion.build_prompt(self.record, "", obligation, scope="full", site=self.first).user_prompt
        self.assertIn('~~~\nhave b: "P = 0"\n using a\n sledgehammer\n show P', prompt)
        self.assertIn("TASK: WRITE THE WHOLE PROOF", prompt)
        # A rejected proof of a goal goes as a whole, like a gap. The Sketch can also lack it.
        site = dict(self.first, step_kind="proof", own_proof="", command="")
        prompt = proof_completion.build_prompt(self.record, "", obligation, scope="local", site=site).user_prompt
        self.assertIn("~~~\n(nothing: the sketch has no proof for the goal)\n~~~", prompt)
        self.assertIn(proof_completion.LOCAL_TASK, prompt)

    def test_rejected_step_starts_the_prover_and_counts_apart_from_timeouts(self):
        self.reject()
        before = self.first["proof_before"] + "have b: P" + self.first["own_proof"].partition("sledgehammer")[0]
        gap = dict(self.later, completion_site=dict(
            self.second, proof_before=before, step_kind="proof", own_proof="", proof_after=self.first["proof_after"]))
        self.native.request.side_effect = [self.initial, gap, self.closed]
        self.completion._generate.side_effect = ["have b: P", "by assumption"]
        result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual([("local", "rejected_step", "local_closed"), ("local", "reconstruction_timeout", "verified")],
                         [(a["scope"], a["trigger"], a["status"]) for a in result["proof_completion"]["attempts"]])
        summary = proof_completion_summary([result])
        self.assertEqual({"rejected_step": {"attempted": 1, "verified": 1}}, summary["by_trigger"])
        self.reject()
        self.native.request.side_effect = lambda *args, **options: dict(self.initial)
        self.completion._generate.side_effect = ["have b: P"] * 2
        result = self.check()
        self.assertEqual("sketch_step_failure", result["failure_category"])
        self.assertNotIn("timeout_kind", result["failed_obligation"])
        self.assertEqual(["local", "full"], [a["scope"] for a in result["proof_completion"]["attempts"]])

    def test_a_gap_where_sledgehammer_broke_off_starts_the_prover(self):
        def broken(result, **changes):
            steps = [dict(step, error="exception Interrupt_Breakdown raised") if step["mode"] == "hammer" else step
                     for step in self.initial["step_results"]]
            return dict(result, failure_category="interrupt_breakdown", step_results=steps, **changes)

        # At the first gap and at a later one. The accepted replacement stays.
        self.native.request.side_effect = [broken(self.initial), broken(self.later), self.closed]
        result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual([("local", "hammer_breakdown", "local_closed"), ("local", "hammer_breakdown", "verified")],
                         [(a["scope"], a["trigger"], a["status"]) for a in result["proof_completion"]["attempts"]])
        self.assertEqual({"hammer_breakdown": {"attempted": 1, "verified": 1}},
                         proof_completion_summary([result])["by_trigger"])
        self.assertNotIn("Interrupt_Breakdown", "".join(self.prompts()))

        self.native.request.side_effect = lambda *args, **options: broken(self.initial)
        self.completion._generate.side_effect = ["by simp"] * 2
        result = self.check()
        self.assertEqual("interrupt_breakdown", result["failure_category"])
        self.assertNotIn("timeout_kind", result["failed_obligation"])

        # The worker gives no gap after too many breakdowns. A command such as apply is not a gap.
        self.completion._generate.reset_mock()
        apply = broken(self.initial)
        apply["step_results"] = [dict(mode="search", source_state="0", success=False, command="apply auto", error="x")]
        for failure in (broken(self.initial, completion_site=None), apply):
            self.native.request.side_effect = [failure]
            self.assertNotIn("proof_completion", self.check())
        self.completion._generate.assert_not_called()

    def test_text_that_isabelle_cannot_split_into_steps_goes_to_a_full_proof(self):
        self.reject(site=False)
        self.initial.update(step_results=[], error="Malformed command syntax")
        self.native.request.side_effect = [self.initial, self.closed]
        result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        attempt, = result["proof_completion"]["attempts"]
        self.assertEqual(("full", "rejected_step"), (attempt["scope"], attempt["trigger"]))
        self.assertIn("ERROR\n~~~\nMalformed command syntax", self.prompts()[0])

    def test_other_failures_do_not_start_the_prover(self):
        for category in ("rejected_proof", "incomplete_proof", "hammer_failure", "context_error", "worker_failure",
                         "interrupt_breakdown"):
            with self.subTest(category):
                self.reject(category, site=False)
                self.native.request.side_effect = [self.initial]
                result = self.check()
                self.assertEqual(category, result["failure_category"])
                self.assertNotIn("proof_completion", result)
        self.completion._generate.assert_not_called()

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

    def test_wait_for_a_free_request_does_not_use_up_the_budget(self):
        self.native.request.side_effect = [self.initial, self.later, self.closed]
        clock = Mock()
        clock.monotonic.return_value = 100.0
        deadlines = []

        def wait(timeout):
            clock.monotonic.return_value += 500.0
            return True

        def generate(prompt, deadline):
            deadlines.append(deadline)
            return "using h by assumption" if len(deadlines) == 1 else "by assumption"

        self.completion.slots = Mock(acquire=Mock(side_effect=wait))
        self.completion._generate.side_effect = generate
        with patch.object(checker, "time", clock), patch.object(proof_completion, "time", clock):
            result = self.check()
        self.assertTrue(result["verified"], result["verify_error"])
        # Two requests waited 500 seconds each. The budget of 300 seconds still ends after them.
        self.assertEqual([750.0, 1250.0], deadlines)
        self.assertEqual(1000.0, result["proof_completion"]["queue_s"])
        self.assertEqual(2, self.completion.slots.release.call_count)

    def test_change_of_the_shared_rules_is_a_different_prover(self):
        settings = self.completion.metadata()
        with patch.object(proof_completion, "SYSTEM_PROMPT", "other rules"):
            self.assertNotEqual(settings["system_prompt_sha256"], self.completion.metadata()["system_prompt_sha256"])
        self.assertEqual(settings["prompt_version"], proof_completion.PROMPT_VERSION)
        self.assertEqual(900, replace(DspConfig()).proof_completion_timeout_s)

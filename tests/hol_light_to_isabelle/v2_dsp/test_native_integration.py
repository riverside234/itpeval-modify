"""Opt-in real Isabelle2026 controls; no LLM calls. See the native DSP README."""
from dataclasses import replace
import os
from pathlib import Path
import shutil
import time
import unittest
from unittest.mock import patch
import uuid

from eval.pipeline.hol_light_to_isabelle.v2_dsp.checker import Checker, failure_obligation
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import PreparedNative, proof_cases
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.proof_completion import (
    ProofCompletion, completion_trigger)
from eval.pipeline.hol_light_to_isabelle.v2_dsp.runtime import DspConfig, NATIVE_DIR
from eval.pipeline.hol_light_to_isabelle.v2_dsp.native_search import NativeSearch, copy_worker
from eval.pipeline.hol_light_to_isabelle.v2_dsp.preflight import control_record, preflight
from eval.pipeline.hol_light_to_isabelle.extract_hol_light import extract_records


def on_complex_main(row):
    """The control record with a context that has limits and derivatives."""
    from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.sanitize_isabelle import sanitize_target
    template = row['isabelle_theory_template'].replace('imports Main', 'imports Complex_Main')
    target = sanitize_target(template, row['isabelle_target_name'])
    row.update(isabelle_theory_template=template, isabelle_statement=target.statement,
               formal_statement=target.statement, isabelle_context_before_target=target.context_before_target,
               isabelle_target_proof_span=list(target.proof_span), isabelle_proof_prefix=target.proof_prefix)
    return row


class OnlyFacts(NativeSearch):
    """Of the optional steps, run only the search for facts that fit the goal."""
    def request(self, record, sketch, **options):
        return super().request(record, sketch, **{**options, 'heuristics': ('fitting facts',)})


class ScriptedProver(ProofCompletion):
    """Everything about the prover is real but the model."""
    def __init__(self, answers):
        super().__init__(None)
        self.answers, self.prompts = list(answers), []

    def metadata(self):
        return {"model": "scripted"}

    def _generate(self, prompt, deadline):
        self.prompts.append(prompt.user_prompt)
        return self.answers.pop(0)


@unittest.skipUnless(os.environ.get("ITPEVAL_NATIVE_ISABELLE2026_CONFIG"),
                     "native Isabelle2026 acceptance requires the lab installation")
class NativeIntegrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.config = DspConfig.load(os.environ["ITPEVAL_NATIVE_ISABELLE2026_CONFIG"])
        cls.backend = cls.config.metadata()

    def test_explicit_completion_patches_local_scope_and_never_repairs_model_code(self):
        config = replace(self.config, reconstruction_timeout_s=None, provers=("simp",))
        native = NativeSearch(config)
        checker = Checker(config)
        sketch = ('proof -\n assume h: P\n have q: P\n sledgehammer\n'
                  ' show P using q by assumption\nqed')
        row = control_record(sketch, conclusion=r'P \<Longrightarrow> P')
        site = {
            "proof_before": 'proof -\n assume h: P\n have q: P\n',
            "proof_after": '\n show P using q by assumption\nqed',
        }
        parent = native.infrastructure(deadline=time.monotonic() + config.target_timeout_s)
        native = PreparedNative(config, parent)

        def complete(body, patch):
            return native.request(row, body, directory=checker.directory("test-completion-"),
                                  action="complete", heuristics=(), completion_site=patch,
                                  deadline=time.monotonic() + config.target_timeout_s)

        result = complete("using h by assumption", site)
        self.assertTrue(result["success"], result["error"])
        self.assertTrue(result["target_closed"])
        self.assertIn("show P using q by assumption", result["isabelle_proof"])
        self.assertNotIn("sledgehammer", result["isabelle_proof"])
        self.assertTrue(complete("by assumption", None)["success"])
        invalid = complete("by (rule FalseE)", site)
        self.assertFalse(invalid["success"])
        self.assertFalse(any(step["mode"] == "hammer" for step in invalid["step_results"]))

    def test_feedback_repair_uses_the_original_boundary_after_a_failed_inner_command(self):
        config = self.config
        checker = Checker(config)
        prefix = "proof -\n assume h: P\n have q: P\n "
        suffix = "\n show P using q by assumption\nqed"
        row = control_record(prefix + "sledgehammer" + suffix, conclusion=r"P \<Longrightarrow> P")
        site = {"proof_before": prefix, "proof_after": suffix, "line": "4", "command": "sledgehammer"}
        parent = NativeSearch(config).infrastructure(deadline=time.monotonic() + config.target_timeout_s)
        native = PreparedNative(config, parent)

        def complete(body):
            return native.request(row, body, directory=checker.directory("test-feedback-"),
                                  action="complete", heuristics=(), capture_completion_site=True,
                                  completion_site=site, deadline=time.monotonic() + config.target_timeout_s)

        failed = complete("proof -\n have bad: False\n by simp\n show P using h by assumption\nqed")
        self.assertFalse(failed["success"])
        self.assertNotIn("completion_site", failed)
        state = failed["completion_feedback"]
        self.assertIn("by simp", state["command"])
        self.assertEqual("3", state["line"])
        self.assertTrue(any("False" in goal for goal in state["goals"]))
        repaired = complete("using h by assumption")
        self.assertTrue(repaired["target_closed"], repaired["error"])
        self.assertNotIn("completion_feedback", repaired)
        self.assertNotIn("have bad", repaired["isabelle_proof"])

    def test_local_completion_captures_only_a_later_unsolved_gap(self):
        config = replace(self.config, provers=("simp",))
        native = NativeSearch(config)
        prefix = "proof -\n assume h: P\n have q: P\n "
        suffix = "\n have later: False using q\n sledgehammer\n show P using h by assumption\nqed"
        row = control_record(prefix + "sledgehammer" + suffix, conclusion=r"P \<Longrightarrow> P")
        site = {"proof_before": prefix, "proof_after": suffix, "line": "4", "command": "sledgehammer"}
        result = native.request(
            row, "using h by assumption", directory=Checker(config).directory("test-suffix-"),
            action="complete", heuristics=(), capture_completion_site=True, completion_site=site,
            deadline=time.monotonic() + config.target_timeout_s)
        self.assertFalse(result["success"])
        self.assertFalse(result["target_closed"])
        self.assertNotIn("completion_feedback", result)
        later = result["completion_site"]
        self.assertEqual("6", later["line"])
        self.assertIn("using h by assumption", later["proof_before"])
        self.assertIn("have later: False using q", later["proof_before"])
        self.assertNotIn("sledgehammer", later["proof_before"])
        self.assertTrue(any("False" in goal for goal in later["goals"]))
        self.assertIn("show P using h by assumption", later["proof_after"])

    def test_native_snapshot_is_taken_before_the_failed_gap(self):
        config = replace(self.config, provers=("simp",))
        native = NativeSearch(config)
        sketch = ('proof -\n assume h: P\n have q: False using h\n sledgehammer\n'
                  ' show P using h by assumption\nqed')
        row = control_record(sketch, conclusion=r'P \<Longrightarrow> P')
        result = native.request(row, sketch, directory=Checker(config).directory("test-snapshot-"),
                                action="search", heuristics=(), capture_completion_site=True,
                                deadline=time.monotonic() + config.target_timeout_s)
        self.assertFalse(result["success"])
        site = result["completion_site"]
        self.assertEqual("4", site["line"])
        self.assertIn("have q: False using h", site["proof_before"])
        self.assertIn("show P using h by assumption", site["proof_after"])
        self.assertIn("sledgehammer", site["command"])
        self.assertTrue(any("False" in goal for goal in site["goals"]))
        self.assertEqual(["h: P"], site["local_facts"])
        self.assertTrue(site["chained_facts"])
        self.assertEqual([], site["open_types"])

    def test_snapshot_names_what_a_prover_can_cite(self):
        config = replace(self.config, provers=("simp",))
        sketch = ('proof -\n define m where "m = Suc n"\n have gt1: "0 < m" unfolding m_def by simp\n assume "R n"\n'
                  r' have q1: "P ((f \<circ> g) k) \<or> k = 0" if h1: "Q k" and "R k" for k :: nat'
                  '\n using gt1\n sledgehammer\n show ?thesis by simp\nqed')
        row = control_record(sketch, conclusion=r'(n::nat) = n \<or> P ((f \<circ> g) n) \<or> Q n \<or> R n')
        result = NativeSearch(config).request(row, sketch, directory=Checker(config).directory("test-facts-"),
                                              action="search", heuristics=(), capture_completion_site=True,
                                              deadline=time.monotonic() + config.target_timeout_s)
        site = result["completion_site"]
        self.assertLessEqual({"n :: nat", "m :: nat", "k :: nat"}, set(site["variables"]))
        # An assumption without a name is cited by its statement.
        self.assertEqual([r"\<open>R n\<close>", "m_def: m = Suc n", "gt1: 0 < m"], site["local_facts"][:3])
        self.assertEqual({"h1: Q k", "that(2): R k"}, set(site["local_facts"][3:]))
        library = [" ".join(fact.split()) for fact in site["library_facts"]]
        # An equation between functions, for a function that the goal applies to one more argument. The
        # library has this definition as comp_def and as o_def.
        self.assertIn(r"_def: ?f \<circ> ?g = (\<lambda>x. ?f (?g x))", " ".join(library))
        self.assertFalse([fact for fact in library if fact.startswith(("gt1:", "Zero_nat_def:", "iszero_def:"))])

    def test_prover_closes_a_gap_that_the_real_search_leaves_open(self):
        """Everything is real here but the model. Search does not find an induction, also not after a failed method."""
        config = replace(self.config, hammer_timeout_s=5)
        claim = r"(\<Sum>i\<le>{0}. i * i * i) * 4 = ({0} * ({0} + 1)) * ({0} * ({0} + 1))"
        row = control_record(f'proof -\n have q1: "{claim.format("k")}" for k :: nat\n by (simp add: algebra_simps)\n'
                             ' show ?thesis by (rule q1)\nqed', conclusion=claim.format("(n::nat)"))
        answers = ['proof -\n show ?thesis by (rule mult.assoc)\nqed',
                   'proof (induction k)\n case 0\n show ?case by simp\nnext\n case (Suc k)\n'
                   r' have s1: "(\<Sum>i\<le>Suc k. i * i * i) * 4 = (\<Sum>i\<le>k. i * i * i) * 4 + Suc k * Suc k * Suc k * 4"'
                   ' by simp\n show ?case unfolding s1 Suc.IH by (simp add: algebra_simps)\nqed']
        prover = ScriptedProver(answers)
        prompts = prover.prompts
        result = Checker(config).check(row, proof_completion=prover, backend_metadata=self.backend)
        self.assertTrue(result["verified"], result["verify_error"])
        report = result["proof_completion"]
        self.assertEqual("hammer_timeout", report["trigger"])
        self.assertEqual([("local", "failed"), ("feedback_repair", "verified")],
                         [(a["scope"], a["status"]) for a in report["attempts"]])
        self.assertIn("case (Suc k)", result["isabelle_proof"])
        self.assertIn("STEP TO REPLACE (line 3 of the sketch)\n~~~\nby (simp add: algebra_simps)", prompts[0])
        self.assertIn("ERROR OF THE STEP\n~~~\nFailed to finish proof (line 3):\ngoal (1 subgoal):", prompts[0])
        self.assertIn("LIBRARY FACTS NEAR THE GOAL", prompts[0])
        self.assertIn("k :: nat", prompts[0])
        self.assertIn("FAILED COMMAND (line 2 of the replacement)\n~~~\nby (rule mult.assoc)", prompts[1])

    def test_prover_corrects_the_steps_that_isabelle_rejects(self):
        """Each correction lets the rest of the Sketch run up to its next mistake."""
        sketch = """proof -
 have constant: "n + 0 = n" by simp
 have q1: "0 \\<le> n * True"
  by simp
 have q2: "n \\<le> n * n + n"
 proof (rule impI)
  assume "True"
  show "False" by simp
 qed
 have q3: "n \\<le> n + m"
 have q4: "n \\<le> n + m \\<and> n \\<le> n * n + n"
 proof (rule conjI)
  show "n \\<le> n + m" by (rule q3)
 qed
 show "n = m" using q2 q4 by simp
qed"""
        steps = [  # The line, the step to replace, its goals and the answers.
            ("2", 'have constant: "n + 0 = n"', None, ['have q0: "n + 0 = n"']),
            ("3", 'have q1: "0 \\<le> n * True"', None, ['have q1: "0 \\<le> n * n" by simp']),
            ("6", 'proof (rule impI)\n  assume "True"\n  show "False" by simp\n qed', "n \\<le> n * n + n", ["by simp"]),
            ("11", "(nothing: the sketch has no proof for the goal)", "n \\<le> n + m", ["by simp"]),
            ("14", "qed", "n \\<le> n * n + n", ['next\n have r1: "n \\<le> n * n + n"',
                                              'next\n show "n \\<le> n * n + n" by (rule q2)\nqed']),
            ("15", 'show "n = m"', None, ["show ?thesis"])]
        row = control_record(sketch, conclusion=r"(n::nat) \<le> n * n + n \<and> n \<le> n + m")
        prover = ScriptedProver([answer for *_, answers in steps for answer in answers])
        result = Checker(self.config).check(row, proof_completion=prover, backend_metadata=self.backend)
        self.assertTrue(result["verified"], result["verify_error"])
        report = result["proof_completion"]
        self.assertEqual("rejected_step", report["trigger"])
        self.assertEqual([(line, "local" if i == 0 else "feedback_repair")
                          for line, *_, answers in steps for i in range(len(answers))],
                         [(a["sketch_line"], a["scope"]) for a in report["attempts"]])
        self.assertEqual({"rejected_step"}, {a["trigger"] for a in report["attempts"]})
        prompts = iter(prover.prompts)
        for line, step, goal, answers in steps:
            prompt = next(prompts)
            self.assertIn(f"STEP TO REPLACE (line {line} of the sketch)\n~~~\n{step}\n~~~", prompt)
            self.assertIn("~~~\n" + goal + "\n~~~" if goal else "GOALS OF THE BLOCK WITH THE STEP\n~~~\n",
                          prompt.replace("(n::nat)", "n").replace("(m::nat)", "m"))
            for _ in answers[1:]:
                self.assertIn("completion left a claim or a block of its own open", next(prompts))
        # The sketch's own proof goes on after a claim without a proof.
        for text in ('have q0: "n + 0 = n"\n by simp', "show ?thesis\n using q2 q4 by simp"):
            self.assertIn(text, result["isabelle_proof"])
        self.assertNotIn("True", result["isabelle_proof"])

    def test_job_reports_its_gap_before_the_time_is_over(self):
        """A job that is stopped from outside returns nothing, not even a replacement that Isabelle has accepted."""
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import timeout_hammer_case
        claim = r"(\<Sum>i\<le>n. i * i * i) * 4 = (n * (n + 1)) * (n * (n + 1))"
        cubes = control_record("by simp", conclusion=claim.replace("n * (n", "n * ((n::nat)", 1))
        searching = replace(self.config, hammer_timeout_s=600)
        slow_step = replace(self.config, step_timeout_s=600)  # The method of its record needs even longer.
        for trigger, config, row, step, variables in (
                ("hammer_timeout", searching, cubes, f'"{claim}"\n sledgehammer', ["n :: nat"]),
                ("target_timeout", slow_step, timeout_hammer_case(slow_step).record, "True\n by dsp_regression_delay", [])):
            with self.subTest(trigger):
                native = NativeSearch(config)
                parent = native.infrastructure(deadline=time.monotonic() + config.target_timeout_s)
                result = PreparedNative(config, parent).request(
                    row, f"proof -\n have q1: {step}\n show ?thesis by (simp add: q1)\nqed", action="search",
                    directory=Checker(config).directory("test-deadline-"), heuristics=(),
                    capture_completion_site=True, deadline=time.monotonic() + 75)
                self.assertEqual("timeout", result["failure_category"], result["error"])
                site = result["completion_site"]
                self.assertEqual(("3", variables), (site["line"], site["variables"]))
                self.assertEqual(trigger, completion_trigger(result, failure_obligation(result["step_results"]), site))

    def test_failed_terminal_method_recovers_existential_from_saved_state(self):
        row = control_record('by (intro impI, rule exI[where x="0"], simp)',
                             conclusion=r'\<exists>n::nat. n = 0')
        result = Checker(self.config).check(row, backend_metadata=self.backend)
        self.assertTrue(result['verified'], result['verify_error'])
        self.assertEqual(1, result['search_summary']['terminal_repair_successes'])
        self.assertNotIn('impI', result['isabelle_proof'])

    def test_repair_continues_from_the_goals_that_the_method_left(self):
        config = replace(self.config, provers=('simp',), target_timeout_s=900)
        row = control_record('by (rule conjI)', conclusion=r'True \<and> True')
        result = Checker(config).check(row, force_hammer=True, backend_metadata=self.backend)
        self.assertTrue(result['verified'], result['verify_error'])
        repair, = (s for s in result['step_results'] if s['mode'] == 'terminal_repair')
        self.assertEqual(('remaining_goals', True), (repair['repair_from'], repair['success']))
        self.assertEqual(2, result['search_summary']['hammer_successes'])
        self.assertIn('apply (rule conjI)', result['isabelle_proof'])
        self.assertTrue(result['native_search']['target_closed'])

    def test_repair_returns_to_the_original_goal_if_the_method_took_a_wrong_turn(self):
        config = replace(self.config, provers=('simp',), target_timeout_s=900)
        sketch = ('proof -\n have h: "a = b \\<and> True \\<or> True" for a b :: nat by (rule disjI1)\n'
                  ' show ?thesis using h by simp\nqed')
        result = Checker(config).check(control_record(sketch), force_hammer=True, backend_metadata=self.backend)
        self.assertTrue(result['verified'], result['verify_error'])
        repairs = [s for s in result['step_results'] if s['mode'] == 'terminal_repair']
        self.assertEqual([('remaining_goals', False), ('original_goal', True)],
                         [(s['repair_from'], s['success']) for s in repairs])
        # auto could simplify the goal that the method left, but the original goal comes first.
        self.assertEqual(0, result['search_summary']['simplification_attempts'])
        self.assertNotIn('disjI1', result['isabelle_proof'])
        self.assertIn('show ?thesis using h by simp', result['isabelle_proof'])

    def test_fitting_facts_close_gaps_without_sledgehammer(self):
        context = r'''
definition v2_double :: "nat \<Rightarrow> nat" where "v2_double n = n + n"
definition v2_triple :: "nat \<Rightarrow> nat" where "v2_triple n = n + n + n"
definition v2_zero :: "(nat \<Rightarrow> nat) \<Rightarrow> bool" where "v2_zero f = (f 0 = 0)"
lemma v2_zero_add: "v2_zero f \<Longrightarrow> v2_zero g \<Longrightarrow> v2_zero (\<lambda>x. f x + g x)"
  sorry
lemma v2_zero_mult: "v2_zero f \<Longrightarrow> v2_zero (\<lambda>x. c * f x)"
  sorry
lemma v2_hidden: "v2_zero f \<Longrightarrow> v2_zero (\<lambda>x. 2 * f x)"
  sorry
hide_fact v2_hidden v2_zero_def
'''
        sketch = r'''proof -
  have zero1: "sum f {1..m} = (\<Sum>i=1..n. if i \<le> m then f i else 0)"
    if "m \<le> n" for f :: "nat \<Rightarrow> int" and m n :: nat
    using that
    sledgehammer
  have double1: "(\<Sum>i=1..n. g i) = (\<Sum>i=1..n. \<Sum>j=1..n. h i j)"
    if row1: "\<And>i. i \<in> {1..n} \<Longrightarrow> g i = (\<Sum>j=1..n. h i j)" for g :: "nat \<Rightarrow> int" and h and n :: nat
    sledgehammer
  have deep1: "v2_zero (\<lambda>x. 2 * (3 * (f x + 4 * (g x + 5 * f x))))" if "v2_zero f" "v2_zero g" for f g
    using that
    sledgehammer
  have card1: "card A = n" if "A = g ` {1..n}" "inj_on g {1..n}" for A :: "nat set" and g and n :: nat
    using that
    sledgehammer
  have def1: "(\<Sum>i\<in>A. v2_double i + v2_triple i) = (\<Sum>i\<in>A. 5 * i)" for A
    sledgehammer
  have both1: "v2_zero (\<lambda>x. f x + g x)" and both2: "v2_zero (\<lambda>x. 2 * g x)" if "v2_zero f" "v2_zero g" for f g
    using that
    sledgehammer
  have obtain1: "a \<le> b" if less1: "a < b" for a b :: nat
  proof -
    obtain k where "b = Suc (a + k)"
      using less1
      sledgehammer
    then show ?thesis by simp
  qed
  show ?thesis by simp
qed'''
        config = replace(self.config, provers=("dsp_nonexistent_prover",))

        def check(proof):
            return Checker(config, native_factory=OnlyFacts).check(
                control_record(proof, extra_context=context), backend_metadata=self.backend)

        result = check(sketch)
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual(0, result["search_summary"]["hammer_attempts"])
        found = [step["command"] for step in result["step_results"] if step["success"] and step["mode"] == "facts"]
        self.assertEqual(8, len(found))
        self.assertLessEqual({"chain of library rules", "library equation"}, set(found))
        self.assertIn("apply -\napply (rule v2_zero_add, assumption, assumption)", result["isabelle_proof"])
        # Rules that take an expression apart do not count towards the three rules of a chain.
        self.assertGreater(result["isabelle_proof"].count("rule v2_zero_"), 3)
        for name in ("sum.mono_neutral", "rule sum", "card_image", "v2_double_def", "v2_triple_def"):
            self.assertIn(name, result["isabelle_proof"])
        # Two library rules prove this step. The search tries them at the same time, so either can come first.
        self.assertRegex(result["isabelle_proof"], "atomize_elim, rule less_i(mp|ff)_Suc_add")
        # The hidden lemma fits one gap best, but no proof can name it.
        self.assertTrue(all(step["success"] for step in result["step_results"] if step["mode"] == "reconstruction"))
        false = check(sketch.replace(r'if "m \<le> n" for', r'if "n \<le> m" for'))
        self.assertFalse(false["verified"])
        self.assertEqual(0, false["search_summary"]["facts_successes"])
        self.assertEqual(3, false["search_summary"]["facts_attempts"])

    def test_fitting_facts_unfold_definitions_and_find_what_the_gap_does_not_cite(self):
        context = r'''
definition v2_gap :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "v2_gap m n = n - m"
definition v2_wide :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "v2_wide m n \<longleftrightarrow> 3 < v2_gap m n"
definition v2_total :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool" where "v2_total f a \<longleftrightarrow> f 0 = a"
lemma v2_total_add: "v2_total f a \<Longrightarrow> v2_total g b \<Longrightarrow> v2_total (\<lambda>x. f x + g x) (a + b)"
  sorry
lemma v2_total_mult: "v2_total f a \<Longrightarrow> v2_total g b \<Longrightarrow> v2_total (\<lambda>x. f x * g x) (a * b)"
  sorry
lemma v2_total_const: "0 < c \<Longrightarrow> v2_total (\<lambda>x. c) c"
  sorry
lemma v2_witness: obtains f where "v2_total f a" "f 1 = 5"
  sorry
hide_fact v2_total_def
'''
        sketch = r'''proof -
  have nested1: "v2_wide m (m + 5)" for m
    sledgehammer
  have uncited1: "v2_total (\<lambda>x. c) c" if pos1: "0 < c" for c
    sledgehammer
  have value1: "v2_total (\<lambda>x. f x + g x) (b + a)" if "v2_total f a" "v2_total g b" for f g a b
    using that
    sledgehammer
  have parts1: "v2_wide 0 9 \<and> v2_total (\<lambda>x. Suc c) (Suc c)" for c
    sledgehammer
  have all1: "\<forall>c>0. v2_total (\<lambda>x. c) c"
    sledgehammer
  have square1: "v2_total (\<lambda>x. (f x)\<^sup>2) (a * a)" if "v2_total f a" for f a
    using that
    sledgehammer
  obtain f where total1: "v2_total f 7" and at1: "f 1 = 5"
    sledgehammer
  show ?thesis by simp
qed'''
        config = replace(self.config, provers=("dsp_nonexistent_prover",))
        result = Checker(config, native_factory=OnlyFacts).check(
            control_record(sketch, extra_context=context), backend_metadata=self.backend)
        self.assertTrue(result["verified"], result["verify_error"])
        for text in ("unfold v2_wide_def v2_gap_def", "rule v2_total_const, fact", "rule back_subst[where P=",
                     "(intro conjI allI impI ballI)[1], fact", "unfold power2_eq_square, rule v2_total_mult",
                     "atomize_elim, rule v2_witness, fast"):
            self.assertIn(text, result["isabelle_proof"])

    def test_chain_rejects_a_type_that_cannot_exist(self):
        # No type has this class, so Isabelle rejects a proof that gives it to an unknown type.
        context = r'''
class v2_none = fixes v2_point :: 'a assumes v2_point: "v2_point \<noteq> v2_point"
lemma v2_trap [intro]: "(x :: 'a :: v2_none) = y"
  sorry
definition v2_ok :: "nat \<Rightarrow> bool" where "v2_ok n \<longleftrightarrow> True"
definition v2_fine :: "nat \<Rightarrow> bool" where "v2_fine n \<longleftrightarrow> True"
lemma v2_ok_trap: "(\<forall>x y :: 'b. x = y) \<Longrightarrow> v2_ok n"
  sorry
lemma v2_ok_fine: "v2_fine n \<Longrightarrow> v2_ok n"
  sorry
lemma v2_fine_less: "n < Suc n \<Longrightarrow> v2_fine n"
  sorry
hide_fact v2_ok_def v2_fine_def
'''
        sketch = '''proof -
  have ok1: "v2_ok 7"
    sledgehammer
  show ?thesis by simp
qed'''
        config = replace(self.config, provers=("dsp_nonexistent_prover",))
        result = Checker(config, native_factory=OnlyFacts).check(
            control_record(sketch, extra_context=context), backend_metadata=self.backend)
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertNotIn("v2_ok_trap", result["isabelle_proof"])
        self.assertTrue(all(s["success"] for s in result["step_results"] if s["mode"] == "reconstruction"))

    def test_sledgehammer_gets_a_second_round_on_what_auto_leaves(self):
        # linarith cannot prove this goal, and without the fixed methods nothing else tries auto before.
        goal = r"\<And>P Q (a::nat). (\<forall>x. P x \<longrightarrow> Q x) \<Longrightarrow> P a \<Longrightarrow> Q a"
        config = replace(self.config, provers=("linarith",), hammer_timeout_s=20, target_timeout_s=900)
        row = control_record(f'proof -\n show "{goal}"\n  sledgehammer\nqed', conclusion=goal)
        result = Checker(config).check(row, force_hammer=True, backend_metadata=self.backend)
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual((1, 0, 1), tuple(result["search_summary"][name] for name in (
            "hammer_attempts", "hammer_successes", "simplification_successes")))
        self.assertIn("apply auto\ndone", result["isabelle_proof"])

    def test_wrong_facts_are_dropped_and_hidden_assumptions_found(self):
        sketch = r'''proof -
  define g where "g x = x + (1::nat)"
  have value1: "g 2 = 3" unfolding g_def by simp
  have weak1: "m \<le> n" if "m < n" for m n :: nat
    using that v2_no_such_fact less_imp_le[OF refl] by simp
  have diff1: "\<exists>k. n = m + k" if "m \<le> n" for m n :: nat
  proof -
    obtain k where "n = m + k" using that by (metis le_Suc_ex)
    then show ?thesis by blast
  qed
  have name1: "m < Suc (m + n)" for m n :: nat by (simp add: v2_no_such_fact)
  show ?thesis by simp
qed'''
        result = Checker(self.config).check(control_record(sketch), backend_metadata=self.backend)
        self.assertTrue(result["verified"], result["verify_error"])
        proof = result["isabelle_proof"]
        self.assertIn('"g x = x + (1::nat)" for x', proof)
        self.assertIn("using that less_imp_le", proof)
        self.assertIn(r"using that \<open>m \<le> n\<close>", proof)
        self.assertNotIn("v2_no_such_fact", proof)
        repair, = (s for s in result["step_results"] if s["mode"] == "terminal_repair")
        self.assertEqual(("method_error", True), (repair["repair_reason"], repair["success"]))

    def test_a_claim_with_an_open_type_gets_the_number_type_of_the_target(self):
        sketch = r'''proof -
  have general1: "rev (rev xs) = xs" for xs
    sledgehammer
  have equal1: "of_nat m = of_nat n \<longleftrightarrow> m = n" for m n :: nat
    sledgehammer
  have list1: "rev (rev [True]) = [True]" by (rule general1)
  have sum1: "of_nat m + (of_nat n + of_nat k) = of_nat (m + n) + of_nat k" for m n k :: nat
  proof (rule zadd_int_left)
  qed
  show ?thesis by simp
qed'''
        config = replace(self.config, provers=("dsp_nonexistent_prover",))
        result = Checker(config).check(control_record(sketch, conclusion="(i::int) + 0 = i"),
                                       backend_metadata=self.backend)
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertIn(r'equal1: "(of_nat :: nat \<Rightarrow> int) m = of_nat n', result["isabelle_proof"])
        # The rule is about integers. It does not fit the claim, which leaves its type open, so Isabelle rejects it.
        self.assertIn(r'sum1: "(of_nat :: nat \<Rightarrow> int) m + ', result["isabelle_proof"])
        self.assertEqual([False, True], [step["success"] for step in result["step_results"]
                                         if step["command"] == "proof (rule zadd_int_left)"])
        # A general claim that has a proof stays general.
        self.assertIn('general1: "rev (rev xs) = xs" for xs', result["isabelle_proof"])
        shown = '''proof (intro allI)
  fix m n
  show "(of_nat m = of_nat n) = (m = n)"
    sledgehammer
qed'''
        conclusion = r"\<forall>m n. (of_nat m = (of_nat n :: int)) = (m = n)"
        result = Checker(config).check(control_record(shown, conclusion=conclusion), backend_metadata=self.backend)
        self.assertTrue(result["verified"], result["verify_error"])

    def test_failure_names_the_type_that_a_claim_left_open(self):
        config = replace(self.config, provers=('dsp_nonexistent_prover',))
        for claim, is_open in (('1 + 1 = (2::nat)', False), ('1 + 1 = 2', True)):
            with self.subTest(claim=claim):
                row = control_record(f'proof -\n have sum1: "{claim}"\n  sledgehammer\n show ?thesis by simp\nqed')
                result = Checker(config).check(row, force_hammer=True, backend_metadata=self.backend)
                self.assertFalse(result['verified'])
                self.assertIn('1 + 1 = ', result['verify_error'])
                self.assertEqual(is_open, "open type: 'a" in result['verify_error'], result['verify_error'])
        # The open type of a later claim has the same name. The first claim is finished and stays as it is.
        row = control_record('''proof -
  have sum1: "z = x + y" if "x + y = z" for x y z
    using that by simp
  have false1: "xs = ys" for xs ys
    sledgehammer
  show ?thesis by simp
qed''', conclusion="(i::int) + 0 = i")
        result = Checker(config).check(row, backend_metadata=self.backend)
        self.assertIn("open type: 'a", result["verify_error"])
        self.assertEqual(1, sum("have sum1" in s["command"] for s in result["step_results"]))

    def test_fitting_facts_cover_limits_and_derivatives(self):
        sketch = r'''proof -
  have derivative1: "((\<lambda>x. sin (c * x) / c) has_vector_derivative cos (c * x)) (at x)" if "c \<noteq> 0" for c x :: real
    using that
    sledgehammer
  have limit1: "(\<lambda>n. 2 * f n - g n / 3) \<longlonglongrightarrow> 2 * a - b / 3"
    if "f \<longlonglongrightarrow> a" "g \<longlonglongrightarrow> b" for f g :: "nat \<Rightarrow> real" and a b
    using that
    sledgehammer
  show ?thesis by simp
qed'''
        config = replace(self.config, provers=("dsp_nonexistent_prover",))
        result = Checker(config, native_factory=OnlyFacts).check(
            on_complex_main(control_record(sketch)), backend_metadata=self.backend)
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual(0, result["search_summary"]["hammer_attempts"])
        self.assertIn("has_real_derivative_iff_has_vector_derivative[THEN iffD1]", result["isabelle_proof"])

    def test_terminal_repair_preserves_local_assumptions_and_following_commands(self):
        sketch = ('proof -\n assume h: P\n have q: P using h by (rule FalseE)\n'
                  ' show P using q by assumption\nqed')
        result = Checker(self.config).check(control_record(sketch, conclusion=r'P \<Longrightarrow> P'),
                                           backend_metadata=self.backend)
        self.assertTrue(result['verified'], result['verify_error'])
        self.assertIn('show P using q', result['isabelle_proof'])
        self.assertNotIn('FalseE', result['isabelle_proof'])
        self.assertEqual(1, result['search_summary']['terminal_repair_successes'])

    def test_terminal_repair_cannot_close_false_or_use_the_target(self):
        config = replace(self.config, provers=('simp',))
        false = Checker(config).check(control_record('by simp', conclusion='False'),
                                       force_hammer=True, backend_metadata=self.backend)
        self.assertFalse(false['verified'])
        self.assertEqual(1, false['search_summary']['terminal_repair_attempts'])
        self.assertEqual(0, false['search_summary']['terminal_repair_successes'])
        # The target is not a fact yet. A wrong name leaves a gap: it proves nothing by itself.
        for proof in ('by (rule v2_control)', 'by (rule nonexistent_fact)', 'by nonexistent_method'):
            for conclusion, provable in (('True', True), ('False', False)):
                with self.subTest(proof=proof, conclusion=conclusion):
                    row = Checker(config).check(control_record(proof, conclusion=conclusion),
                                                force_hammer=True, backend_metadata=self.backend)
                    self.assertEqual(provable, row['verified'], row['verify_error'])
                    self.assertEqual(1, row['search_summary']['terminal_repair_attempts'])
                    self.assertNotIn(proof, row.get('isabelle_proof') or '')

    def test_finite_induction_uses_case_premises_and_explicit_witnesses(self):
        # A generic set theorem, independent of the dataset's substitution operators.
        goal = r"finite (A::nat set) \<Longrightarrow> A \<subseteq> S \<Longrightarrow> " \
               r"\<exists>B. finite B \<and> A \<subseteq> B \<and> B \<subseteq> S"
        sketch = r'''proof -
  assume fin: "finite A" and sub: "A \<subseteq> S"
  from fin show ?thesis using sub
  proof (induction A rule: finite_induct)
    case empty
    show ?case by (rule exI[where x="{}"], simp)
  next
    case (insert x F)
    have fsub: "F \<subseteq> S" using insert.prems by blast
    obtain B where b: "finite B" "F \<subseteq> B" "B \<subseteq> S"
      using insert.IH[OF fsub] by blast
    have xs: "x \<in> S" using insert.prems by blast
    show ?case using b xs by (intro exI[where x="insert x B"], auto)
  qed
qed'''
        result = Checker(self.config).check(control_record(sketch, conclusion=goal), backend_metadata=self.backend)
        self.assertTrue(result['verified'], result['verify_error'])
        self.assertEqual(0, result['search_summary']['terminal_repair_attempts'])

    def test_generic_candidate_timeout_falls_through_to_sledgehammer(self):
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import (
            timeout_hammer_case, run_proof_case)
        config = replace(self.config, step_timeout_s=0.1)
        native = NativeSearch(config)
        parent = native.infrastructure(deadline=time.monotonic()+config.target_timeout_s)
        case = timeout_hammer_case(config)
        result = run_proof_case(case, config=config, backend=self.backend, parent=parent,
                                directory=Checker(config).directory("timeout-hammer-"))
        self.assertTrue(result['ok'], result)
        row = result['result']
        # A method that needs more time gets a second and longer try.
        self.assertEqual(2, row['search_summary']['candidate_timeouts'])
        self.assertEqual(1, row['search_summary']['hammer_successes'])
        self.assertNotIn('dsp_regression_delay', row['isabelle_proof'])
        self.assertNotIn('apply (rule conjI)', row['isabelle_proof'])

    def test_a_slow_method_does_not_delay_the_others(self):
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import timeout_hammer_case
        case = timeout_hammer_case(self.config)
        class SlowFirst(NativeSearch):
            def request(self, record, sketch, **options):
                options['heuristics'] = (case.candidate, 'by simp')
                return super().request(record, sketch, **options)
        result = Checker(self.config, native_factory=SlowFirst).check(case.record, backend_metadata=self.backend)
        self.assertTrue(result['verified'], result['verify_error'])
        # The methods run at the same time, and the first proof ends the others. Isabelle notices this in
        # a sleeping method only after a second.
        self.assertEqual(['by simp'], [s['command'] for s in result['step_results']
                                       if s['mode'] == 'heuristic' and s['success']])
        self.assertLess(result['search_summary']['heuristic_seconds'], 2)
        self.assertEqual(0, result['search_summary']['hammer_attempts'])
        self.assertNotIn('dsp_regression_delay', result['isabelle_proof'])
        self.assertNotIn('apply (rule conjI)', result['isabelle_proof'])

    def test_terminal_timeout_rolls_back_partial_progress_and_reaches_hammer(self):
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import timeout_hammer_case
        config = replace(self.config, step_timeout_s=0.1, provers=('simp',))
        row = {**timeout_hammer_case(config).record,
               'isabelle_sketch':'by (rule conjI, dsp_regression_delay)'}
        result = Checker(config).check(row, force_hammer=True, backend_metadata=self.backend)
        self.assertTrue(result['verified'], result['verify_error'])
        stats = result['search_summary']
        self.assertEqual(1, stats['terminal_method_timeouts'])
        self.assertEqual(0, stats['candidate_timeouts'])
        self.assertEqual(1, stats['terminal_repair_successes'])
        self.assertEqual(1, stats['hammer_successes'])
        source = next(s for s in result['step_results'] if s.get('timeout_scope')=='terminal_method')
        hammer = next(s for s in result['step_results'] if s['mode']=='hammer')
        repair = next(s for s in result['step_results'] if s['mode']=='terminal_repair')
        self.assertEqual(source['source_state'], hammer['source_state'])
        self.assertEqual('method_timeout', repair['repair_reason'])
        self.assertNotIn('dsp_regression_delay', result['isabelle_proof'])
        self.assertNotIn('rule conjI', result['isabelle_proof'])
        self.assertEqual(row['isabelle_sketch'], result['isabelle_sketch'])

    def test_terminal_timeout_repair_preserves_following_source_commands(self):
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import timeout_hammer_case
        config = replace(self.config, step_timeout_s=0.1, provers=('simp',))
        row = {**timeout_hammer_case(config).record, 'isabelle_sketch':
               'proof -\n have h: True by dsp_regression_delay\n show ?thesis using h by simp\nqed'}
        result = Checker(config).check(row, backend_metadata=self.backend)
        self.assertTrue(result['verified'], result['verify_error'])
        self.assertEqual(1, result['search_summary']['terminal_repair_successes'])
        self.assertIn('show ?thesis using h by simp', result['isabelle_proof'])
        self.assertNotIn('dsp_regression_delay', result['isabelle_proof'])

    def test_set_argument_bridge_and_instantiated_helper_use_no_search(self):
        goal = (r"\<And>F::nat set \<Rightarrow> bool. \<And>A P Q. "
                r"F {x\<in>A. P x \<and> Q x} \<Longrightarrow> F {x\<in>A. Q x \<and> P x}")
        proof = r'''proof -
  fix F :: "nat set \<Rightarrow> bool" and A :: "nat set" and P Q :: "nat \<Rightarrow> bool"
  assume h: "F {x\<in>A. P x \<and> Q x}"
  have eq: "{x\<in>A. P x \<and> Q x} = {x\<in>A. Q x \<and> P x}" by auto
  show "F {x\<in>A. Q x \<and> P x}" using h by (simp only: eq)
qed'''
        goal2 = (r"\<And>F::nat set \<Rightarrow> bool. \<And>A B. "
                 r"(\<And>X Y. X \<subseteq> Y \<Longrightarrow> F Y \<Longrightarrow> F X) \<Longrightarrow> "
                 r"A \<subseteq> B \<Longrightarrow> F B \<Longrightarrow> F A")
        proof2 = r'''proof -
  fix F :: "nat set \<Rightarrow> bool" and A B :: "nat set"
  assume mono: "\<And>X Y. X \<subseteq> Y \<Longrightarrow> F Y \<Longrightarrow> F X"
    and sub: "A \<subseteq> B" and fb: "F B"
  show "F A" by (rule mono[OF sub fb])
qed'''
        for conclusion, body in ((goal,proof),(goal2,proof2)):
            with self.subTest(conclusion=conclusion):
                result = Checker(self.config).check(control_record(body, conclusion=conclusion),
                                                    backend_metadata=self.backend)
                self.assertTrue(result['verified'], result['verify_error'])
                self.assertEqual(0, result['search_summary']['terminal_repair_attempts'])
                self.assertEqual(0, result['search_summary']['hammer_attempts'])

    def test_required_source_command_timeout_still_aborts(self):
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import timeout_hammer_case
        config = replace(self.config, step_timeout_s=0.1)
        row = {**timeout_hammer_case(config).record, 'isabelle_sketch':'proof -\n show ?thesis\n apply dsp_regression_delay\n done\nqed'}
        result = Checker(config).check(row, backend_metadata=self.backend)
        self.assertFalse(result['verified'])
        self.assertEqual('timeout', result['failure_category'])
        self.assertEqual('search', result['step_results'][-1]['mode'])
        self.assertEqual(0, result['search_summary']['candidate_timeouts'])
        self.assertEqual(0, result['search_summary']['hammer_attempts'])

    def test_finished_proof_runs_as_it_stands(self):
        """The experiments without a Sketch: no search, no repair, and a limit for a command that hangs."""
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import timeout_hammer_case
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.checker import HEURISTICS
        from eval.sampled_evaluation.finished_proof import WithoutSearch
        config = replace(self.config, step_timeout_s=60, target_timeout_s=120)
        row = timeout_hammer_case(config).record  # Its delay is longer than the 30 seconds for one command.
        for proof, category in (("by simp", ""), ("by (rule refl)", "sketch_step_failure"),
                                ("apply dsp_regression_delay\ndone", "timeout")):
            with self.subTest(proof=proof):
                result = WithoutSearch(NativeSearch, config).request(
                    row, proof, action="search", heuristics=HEURISTICS,
                    directory=Checker(config).directory("test-finished-"),
                    deadline=time.monotonic() + config.target_timeout_s)
                self.assertEqual((not category, category), (result["success"], result["failure_category"]), result.get("error"))
                steps = result["step_results"]
                self.assertEqual([proof.partition("\n")[0]],
                                 [step["command"].strip() for step in steps if step["mode"] == "completion"])
                self.assertFalse({"search", "hammer", "heuristic", "terminal_repair"} & {step["mode"] for step in steps})

    # A method and an attribute that end like a proof step that has used up the memory.
    BREAKS = (r"method_setup v2_break = \<open>Scan.succeed (fn _ => SIMPLE_METHOD (fn _ => "
              r"raise Exn.Interrupt_Breakdown))\<close>" + "\n"
              r"attribute_setup v2_break = \<open>Scan.succeed (Thm.rule_attribute [] (fn _ => fn _ => "
              r"raise Exn.Interrupt_Breakdown))\<close>" + "\n")

    def test_the_search_goes_on_after_a_breakdown(self):
        from eval.sampled_evaluation.finished_proof import WithoutSearch
        config = replace(self.config, provers=("simp",))
        parent = NativeSearch(config).infrastructure(deadline=time.monotonic() + config.target_timeout_s)
        gap = "proof -\n show ?thesis\n sledgehammer\nqed"
        def check(sketch, *heuristics):
            class Native(PreparedNative):
                def request(self, record, sketch, **options):
                    return super().request(record, sketch, **{**options, "heuristics": heuristics})
            return Checker(config, native_factory=lambda cfg: Native(cfg, parent)).check(
                control_record(sketch, extra_context=self.BREAKS), backend_metadata=self.backend)

        for sketch, heuristics, repairs in (
                (gap, ("by v2_break",), []), ("by v2_break", (), ["method_breakdown"]),
                (gap.replace("sledgehammer", "unfolding refl[v2_break]\n sledgehammer"), (), []),
                (gap.replace("sledgehammer", "using TrueI refl[v2_break]\n by v2_break"), (), ["method_breakdown"])):
            with self.subTest(sketch=sketch, heuristics=heuristics):
                result = check(sketch, *heuristics)
                self.assertTrue(result["verified"], result["verify_error"])
                self.assertEqual(sketch.count("v2_break") + len(heuristics), result["search_summary"]["breakdowns"])
                self.assertEqual(1, result["search_summary"]["hammer_successes"])
                self.assertEqual(repairs, [step["repair_reason"] for step in result["step_results"]
                                           if step["mode"] == "terminal_repair"])
                self.assertNotIn("v2_break", result["isabelle_proof"])

        # No other method can replace a command such as apply, and the third breakdown ends every search.
        claims = "".join(f" have h{i}: True by v2_break\n" for i in range(4))
        for sketch, breakdowns, repairs in (
                (gap.replace("sledgehammer", "apply v2_break\n done"), 1, 0),
                (gap.replace(" show", claims + " show"), 3, 2)):
            with self.subTest(sketch=sketch):
                result = check(sketch)
                self.assertEqual((False, "interrupt_breakdown"), (result["verified"], result["failure_category"]))
                self.assertEqual(breakdowns, result["search_summary"]["breakdowns"])
                self.assertEqual(repairs, result["search_summary"]["terminal_repair_attempts"])
                self.assertEqual(breakdowns == 3, "ended after 3 breakdowns" in result["verify_error"])

        finished = WithoutSearch(lambda cfg: PreparedNative(cfg, parent), config).request(
            control_record("by v2_break", extra_context=self.BREAKS), "by v2_break", action="search", heuristics=(),
            directory=Checker(config).directory("test-breakdown-"), deadline=time.monotonic() + config.target_timeout_s)
        self.assertEqual((False, "interrupt_breakdown"), (finished["success"], finished["failure_category"]))
        self.assertFalse({"hammer", "heuristic", "terminal_repair"} & {step["mode"] for step in finished["step_results"]})

    def with_failing_sledgehammer(self, exception):
        """Let jobs use a copy of the worker whose Sledgehammer always ends like this. It can depend on !calls."""
        sources = Checker(self.config).directory("test-worker-") / "native"
        shutil.copytree(NATIVE_DIR, sources)
        with (sources / "dsp_sledgehammer.ML").open("a", encoding="utf-8", newline="\n") as stream:
            stream.write("structure DSP_Sledgehammer =\nstruct\n  open DSP_Sledgehammer;\n"
                         "  val calls = Unsynchronized.ref 0;\n"
                         f"  fun search _ _ _ = (calls := !calls + 1; raise {exception});\nend;\n")
        return patch("eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search.NATIVE_DIR", sources)

    def test_other_methods_follow_a_breakdown_of_sledgehammer(self):
        parent = NativeSearch(self.config).infrastructure(deadline=time.monotonic() + self.config.target_timeout_s)
        for conclusion in ("True", "False"):
            row = control_record("proof -\n show ?thesis\n sledgehammer\nqed", conclusion=conclusion)
            with self.subTest(conclusion=conclusion), self.with_failing_sledgehammer("Exn.Interrupt_Breakdown"):
                result = Checker(self.config, native_factory=lambda cfg: PreparedNative(cfg, parent)).check(
                    row, force_hammer=True, backend_metadata=self.backend)
                # Next comes the second round, on what auto leaves of the goal. Here auto proves the first goal.
                self.assertEqual(conclusion == "True", result["verified"], result["verify_error"])
                self.assertEqual((1, 1), tuple(result["search_summary"][name] for name in ("hammer_attempts", "breakdowns")))
                self.assertGreaterEqual(result["search_summary"]["simplification_attempts"], 1)
        self.assertEqual(("interrupt_breakdown", "hammer"),
                         (result["failure_category"], result["failed_obligation"]["mode"]))
        self.assertIsNone(completion_trigger(result["native_search"], result["failed_obligation"]))

    def test_prover_starts_where_sledgehammer_broke_off(self):
        parent = NativeSearch(self.config).infrastructure(deadline=time.monotonic() + self.config.target_timeout_s)
        claim = r"(\<Sum>i\<le>{0}. i * i * i) * 4 = ({0} * ({0} + 1)) * ({0} * ({0} + 1))"
        proof = ('proof (induction k)\n case 0\n show ?case by simp\nnext\n case (Suc k)\n'
                 r' have s1: "(\<Sum>i\<le>Suc k. i * i * i) * 4 = (\<Sum>i\<le>k. i * i * i) * 4 + Suc k * Suc k * Suc k * 4"'
                 ' by simp\n show ?case unfolding s1 Suc.IH by (simp add: algebra_simps)\nqed')
        def check(step, answers, *, broken=0, exception="Exn.Interrupt_Breakdown"):
            sketch = ("proof -\n" + "".join(f" have h{i}: True by v2_break\n" for i in range(broken)) +
                      f' have q1: "{claim.format("k")}" for k :: nat\n {step}\n show ?thesis by (rule q1)\nqed')
            prover = ScriptedProver(answers)
            with self.with_failing_sledgehammer(exception):
                result = Checker(self.config, native_factory=lambda cfg: PreparedNative(cfg, parent)).check(
                    control_record(sketch, conclusion=claim.format("(n::nat)"), extra_context=self.BREAKS),
                    proof_completion=prover, backend_metadata=self.backend)
            return result, prover

        result, prover = check("sledgehammer", [proof])
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertEqual([("hammer_breakdown", "local", "verified")], [
            (a["trigger"], a["scope"], a["status"]) for a in result["proof_completion"]["attempts"]])
        self.assertIn("STEP TO REPLACE (line 3 of the sketch)\n~~~\nsledgehammer", prover.prompts[0])
        # Not after a breakdown of another command, and not after the third, also if the gap had a timeout before it.
        late = "(if !calls = 1 then Hammer_Timeout else Exn.Interrupt_Breakdown)"
        for step, broken, exception, calls in (("apply v2_break\n done", 0, "Exn.Interrupt_Breakdown", 0),
                                               ("sledgehammer", 2, "Exn.Interrupt_Breakdown", 1),
                                               ("sledgehammer", 2, late, 2)):
            with self.subTest(step=step, exception=exception):
                result, prover = check(step, [], broken=broken, exception=exception)
                self.assertEqual((False, "interrupt_breakdown"), (result["verified"], result["failure_category"]))
                self.assertEqual(calls, result["search_summary"]["hammer_attempts"])
                self.assertNotIn("proof_completion", result)
                self.assertEqual([], prover.prompts)

    def test_total_heuristic_budget_leaves_hammer_an_opportunity(self):
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import timeout_hammer_case
        config=replace(self.config,step_timeout_s=0.1,provers=('simp',))
        case=timeout_hammer_case(config)
        class SlowNative(NativeSearch):
            def request(self,record,sketch,**options):
                options['heuristics']=(case.candidate,)*20
                return super().request(record,sketch,**options)
        row=Checker(config,native_factory=SlowNative).check(case.record,backend_metadata=self.backend)
        self.assertTrue(row['verified'],row['verify_error'])
        # Each candidate gets two tries, which together last less than half of the step limit.
        self.assertGreaterEqual(row['search_summary']['candidate_timeouts'],1)
        self.assertLessEqual(row['search_summary']['heuristic_attempts'],40)
        self.assertEqual(1,row['search_summary']['hammer_successes'])
        self.assertNotIn('dsp_regression_delay',row['isabelle_proof'])

    def test_with_little_time_fast_methods_run_and_sledgehammer_keeps_its_turn(self):
        """The search in the rest of a Sketch can start late, when a model has replaced a step before it."""
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import timeout_hammer_case
        # Sledgehammer and the replay of its proof could take longer than there is time.
        config = replace(self.config, target_timeout_s=90, hammer_timeout_s=90, step_timeout_s=1, provers=('simp',))
        case = timeout_hammer_case(config)
        class OnlySlowMethods(NativeSearch):
            def request(self, record, sketch, **options):
                options['heuristics'] = (case.candidate,) * 3
                return super().request(record, sketch, **options)
        for factory, closed_by, unused in ((NativeSearch, 'heuristic_successes', 'hammer_successes'),
                                           (OnlySlowMethods, 'hammer_successes', 'heuristic_successes')):
            with self.subTest(closed_by):
                result = Checker(config, native_factory=factory).check(case.record, backend_metadata=self.backend)
                self.assertTrue(result['verified'], result['verify_error'])
                # Fast methods run at the same time, so more than one can succeed.
                self.assertGreaterEqual(result['search_summary'][closed_by], 1)
                self.assertEqual(0, result['search_summary'][unused])

    def test_pair_sum_rules_are_generic_and_preserve_pointwise_assumptions(self):
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.checker import HEURISTICS
        config = replace(self.config, provers=('dsp_nonexistent_prover',))
        cases = [
            (True, r"\<And>p::('a*'b)set. \<And>f::'a \<Rightarrow> 'b \<Rightarrow> 'c::real_normed_vector. "
                r"finite p \<Longrightarrow> norm (\<Sum>(x,k)\<in>p. f x k) \<le> (\<Sum>(x,k)\<in>p. norm (f x k))",
                "by (simp only: case_prod_beta' norm_sum)"),
            (True, r"\<And>p::('a*'b)set. \<And>f g::'a \<Rightarrow> 'b \<Rightarrow> real. "
                r"(\<And>x k. (x,k)\<in>p \<Longrightarrow> f x k \<le> g x k) \<Longrightarrow> "
                r"(\<Sum>(x,k)\<in>p. f x k) \<le> (\<Sum>(x,k)\<in>p. g x k)",
                "by (simp only: case_prod_beta'; intro sum_mono; force)"),
            (True, r"\<And>p::('a*'b)set. \<And>f::'a \<Rightarrow> 'b \<Rightarrow> real. \<And>c t::real. "
                r"(\<Sum>(x,k)\<in>p. f x k) = t \<Longrightarrow> (\<Sum>(x,k)\<in>p. c * f x k) = c*t",
                "by (simp add: case_prod_beta' sum_distrib_left[symmetric] sum_distrib_right[symmetric])"),
            (False, r"\<And>p::('a*'b)set. \<And>f g::'a \<Rightarrow> 'b \<Rightarrow> real. "
                r"(\<Sum>(x,k)\<in>p. f x k) \<le> (\<Sum>(x,k)\<in>p. g x k)",
                "by (simp only: case_prod_beta'; intro sum_mono; force)"),
        ]
        for valid, goal, candidate in cases:
            with self.subTest(valid=valid, candidate=candidate):
                self.assertIn(candidate, HEURISTICS)
                # Restate the goal. ?thesis would be a function of the bound variables here.
                row = on_complex_main(control_record(
                    f'proof -\n have irrelevant: True by simp\n show "{goal}" using irrelevant\n sledgehammer\nqed', conclusion=goal))
                class RuleNative(NativeSearch):
                    def request(self, record, sketch, **options):
                        options['heuristics'] = (candidate,)
                        return super().request(record, sketch, **options)
                result = Checker(config, native_factory=RuleNative).check(row, backend_metadata=self.backend)
                self.assertEqual(valid, result['verified'], result['verify_error'])
                if valid:
                    self.assertEqual(1, result['search_summary']['heuristic_successes'])
                    self.assertEqual(0, result['search_summary']['hammer_attempts'])

    def test_forced_hammer_uses_normalized_pair_goal_and_available_library_hints(self):
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.sanitize_isabelle import sanitize_target
        goal = (r"\<And>p::('a*'b)set. \<And>f::'a \<Rightarrow> 'b \<Rightarrow> 'c::real_normed_vector. "
                r"norm (\<Sum>(x,k)\<in>p. f x k) \<le> (\<Sum>(x,k)\<in>p. norm (f x k))")
        row = control_record(f'proof -\n show "{goal}"\n sledgehammer\nqed', conclusion=goal)
        template = row['isabelle_theory_template'].replace('imports Main', 'imports Complex_Main')
        target = sanitize_target(template, row['isabelle_target_name'])
        row.update(isabelle_theory_template=template, isabelle_statement=target.statement,
            formal_statement=target.statement, isabelle_context_before_target=target.context_before_target,
            isabelle_target_proof_span=list(target.proof_span), isabelle_proof_prefix=target.proof_prefix)
        # Use the default provers, as real runs do. Isabelle2026 gives a tactic
        # prover such as metis too few slices to find this proof on its own.
        result = Checker(self.config).check(row, force_hammer=True, backend_metadata=self.backend)
        self.assertTrue(result['verified'], result['verify_error'])
        self.assertEqual(0, result['search_summary']['heuristic_attempts'])
        self.assertGreater(result['search_summary']['normalization_successes'], 0)
        self.assertGreater(result['search_summary']['hammer_successes'], 0)
        self.assertIn("apply (simp only: case_prod_beta')", result['isabelle_proof'])
        self.assertIn('norm_sum', result['prover_settings']['added_fact_hints'].split())
        self.assertTrue(result['prover_settings']['goal_before_search'])

    def test_scaled_norm_heuristics_preserve_required_sign_conditions(self):
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.sanitize_isabelle import sanitize_target
        # Disable ATP fallback: the valid obligation must be closed by the native
        # heuristic portfolio; the invalid variant must never acquire a sign fact.
        config = replace(self.config, provers=("dsp_nonexistent_prover",))
        goal = (r"\<And>c::real. \<And>u::'a::real_normed_vector. \<And>b::real. "
                r"0 \<le> c \<Longrightarrow> norm u \<le> b \<Longrightarrow> "
                r"norm (c *\<^sub>R u) \<le> b*c")
        for valid in (True, False):
            conclusion = goal if valid else goal.replace(r"0 \<le> c \<Longrightarrow> ", "")
            row = control_record(f'proof -\n show "{conclusion}"\n sledgehammer\nqed', conclusion=conclusion)
            template = row["isabelle_theory_template"].replace("imports Main", "imports Complex_Main")
            target = sanitize_target(template, row["isabelle_target_name"])
            row.update(isabelle_theory_template=template, isabelle_statement=target.statement,
                       isabelle_context_before_target=target.context_before_target,
                       isabelle_target_proof_span=list(target.proof_span), isabelle_proof_prefix=target.proof_prefix)
            result = Checker(config).check(row, backend_metadata=self.backend)
            self.assertEqual(valid, result["verified"], result.get("verify_error"))
            if valid:
                self.assertTrue(any(s["mode"] == "heuristic" and s["success"] for s in result["step_results"]))
                self.assertFalse(any(s["mode"] == "hammer" for s in result["step_results"]))

    def test_cached_import_parent_keeps_context_and_ancestor_guard(self):
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.import_cache import prepare_import_parents
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.parallel import plan_parallel
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import PreparedNative
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.sanitize_isabelle import sanitize_target
        row = control_record("by simp")
        template = row["isabelle_theory_template"].replace("imports Main", 'imports "HOL-Library.Finite_Map"')
        target = sanitize_target(template, row["isabelle_target_name"])
        row.update(isabelle_theory_template=template, isabelle_statement=target.statement,
                   isabelle_context_before_target=target.context_before_target,
                   isabelle_target_proof_span=list(target.proof_span), isabelle_proof_prefix=target.proof_prefix)
        inherited = next(c.record for c in proof_cases() if c.name == "inherited_theory_search")
        config = replace(self.config, threads=1)
        native = NativeSearch(config)
        parent = native.infrastructure(deadline=time.monotonic()+config.target_timeout_s)
        parents, _ = prepare_import_parents(config, [row, inherited], plan_parallel(config), parent)
        checker = Checker(config, native_factory=lambda cfg: PreparedNative(cfg, parent, import_parents=parents))
        result = checker.check(row, backend_metadata=self.backend)
        self.assertTrue(result["verified"], result.get("verify_error"))
        self.assertTrue(result["native_search"]["parent_session"].startswith("DSP_Imports_"))
        rejected = checker.check(inherited, backend_metadata=self.backend)
        self.assertFalse(rejected["verified"])
        self.assertEqual("context_error", rejected["failure_category"])
        self.assertIn("already inherited", rejected["verify_error"])

    def test_controls_in_both_input_modes(self):
        for mode in ("draft", "hol-light-proof"):
            with self.subTest(mode=mode):
                result = preflight(control_record("by simp", sketch_source=mode), config=self.config,
                                   backend_metadata=self.backend, sketch_source=mode)
                self.assertTrue(result["ok"], result)
                hammer = result["controls"]["hammer"]
                settings = hammer["prover_settings"]
                self.assertEqual("some", settings["native_outcome"])
                self.assertGreater(int(settings["candidate_count"]), 0)
                self.assertIn(settings["reconstruction_source"], {"preplayed", "native_tactic"})
                self.assertTrue(any(row["mode"] == "reconstruction" and row["success"]
                                    for row in hammer["step_results"]))

    def test_native_tactic_without_separate_preplay_is_executed_and_closed(self):
        config = replace(self.config, provers=("simp",))
        proof = "proof -\n show True\n sledgehammer\nqed"
        row = control_record(proof, extra_context="sledgehammer_params [falsify = true, abduce = 1]\n")
        result = Checker(config).check(row, force_hammer=True, backend_metadata=config.metadata())
        self.assertTrue(result["verified"], result["verify_error"])
        settings = result["prover_settings"]
        self.assertEqual("native_tactic", settings["reconstruction_source"])
        self.assertIn("falsify = SOME false", " ".join(settings["native_parameters"].split()))
        self.assertIn("abduce = SOME 0", settings["native_parameters"])
        self.assertIn("minimize = false", settings["native_parameters"])
        self.assertEqual("0", settings["preplay_count"])
        self.assertGreater(int(settings["candidate_count"]), 0)
        self.assertTrue(any(row["mode"] == "reconstruction" and row["success"]
                            for row in result["step_results"]))
        self.assertTrue(result["native_search"]["target_closed"])

    def test_native_reconstruction_without_pide_and_failed_preplay_filter(self):
        native = NativeSearch(self.config)
        deadline = time.monotonic() + self.config.target_timeout_s
        parent_dir, parent_session = native.infrastructure(deadline=deadline)
        directory = Checker(self.config).directory("reconstruction-regression-")
        theory = "DSP_Reconstruction_Test"
        source = NATIVE_DIR / "checks" / (theory + ".thy")
        shutil.copyfile(source, directory / source.name)
        copy_worker(directory)
        session = "DSP_Reconstruction_Test_" + uuid.uuid4().hex
        (directory / "ROOT").write_text(
            f"session {session} = {parent_session} +\n"
            f"  options [document = false]\n  theories {theory}\n", encoding="utf-8")
        code = native.run_build(directory, session, timeout_s=self.config.startup_timeout_s,
                                deadline=deadline, parent_dir=parent_dir)
        self.assertEqual(0, code, (directory / "build.log").read_text(encoding="utf-8"))

    def test_using_reconstruction_executes_separators_and_comments(self):
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import proof_cases, run_proof_case
        parent = NativeSearch(self.config).infrastructure(deadline=time.monotonic() + self.config.target_timeout_s)
        for case in proof_cases():
            if case.candidate is not None:
                with self.subTest(case=case.name):
                    result = run_proof_case(case, config=self.config, backend=self.backend, parent=parent,
                        directory=Checker(self.config).directory("using-regression-"))
                    self.assertTrue(result["ok"], result)

    def test_nested_isar_multiple_gaps_local_assumptions_and_symbols(self):
        proof = ("proof -\n have first: True\n  sledgehammer\n"
                 " have both: \\<open>True \\<and> True\\<close>\n"
                 " proof\n  show True using first\n   sledgehammer\n"
                 "  show True using first\n   sledgehammer\n qed\n"
                 " show True using both\n  sledgehammer\nqed")
        for mode in ("draft", "hol-light-proof"):
            result = Checker(self.config).check(control_record(proof, sketch_source=mode), backend_metadata=self.backend)
            self.assertTrue(result["verified"], result["verify_error"])
            self.assertNotIn("sledgehammer", result["isabelle_proof"])

    def test_multiple_subgoals_and_quoted_terms_are_reconstructed_and_closed(self):
        config = replace(self.config, provers=("simp",))
        proof = ('proof -\n have both: "True \\<and> True"\n'
                 '  apply (rule conjI)\n  sledgehammer\n'
                 ' from both show "True" by simp\nqed')
        result = Checker(config).check(control_record(proof), force_hammer=True,
                                       backend_metadata=config.metadata())
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertIn('"True \\<and> True"', result["isabelle_proof"])
        self.assertNotIn("\x7f", result["isabelle_proof"])
        steps = [step for step in result["step_results"]
                 if step["mode"] == "reconstruction" and step["success"]]
        self.assertGreaterEqual(len(steps), 2)
        self.assertTrue(any(step["command"].lstrip().startswith("apply") for step in steps))
        self.assertTrue(result["native_search"]["target_closed"])

    def test_partial_reconstruction_cannot_admit_the_remaining_subgoal(self):
        config = replace(self.config, provers=("simp",))
        proof = ('proof -\n have impossible: "True \\<and> False"\n'
                 '  apply (rule conjI)\n  sledgehammer\n'
                 ' then show "True" by simp\nqed')
        result = Checker(config).check(control_record(proof), force_hammer=True,
                                       backend_metadata=config.metadata())
        self.assertFalse(result["verified"])
        self.assertFalse(result["prove_success"])
        self.assertNotIn("native_replay", result)
        self.assertTrue(any(step["mode"] == "reconstruction" and step["success"]
                            for step in result["step_results"]))

    def test_local_blocks_short_proofs_and_local_definition_commands(self):
        proofs = [
            'proof -\n { have "True" .. }\n then show "True" .\nqed',
            'proof -\n define t where "t = True"\n'
            ' have ht: t unfolding t_def by simp\n'
            ' consider t using ht by blast\n then show True by cases simp\nqed',
            'proof -\n show "True"\n subgoal by simp\n done\nqed',
            'proof -\n show "True"\n apply simp\n sledgehammer\nqed',
        ]
        for proof in proofs:
            with self.subTest(proof=proof):
                result = Checker(self.config).check(control_record(proof), backend_metadata=self.backend)
                self.assertTrue(result["verified"], result["verify_error"])
                self.assertNotIn("\x7f", result["isabelle_proof"])

    def test_unavailable_prover_and_timeout_cannot_pass(self):
        proof = "proof -\n show True\n sledgehammer\nqed"
        config = replace(self.config, provers=("dsp_nonexistent_prover",))
        result = Checker(config).check(control_record(proof), force_hammer=True, backend_metadata=config.metadata())
        self.assertFalse(result["verified"])
        self.assertEqual("hammer_failure", result["failure_category"])
        self.assertEqual("dsp_nonexistent_prover", result["prover_settings"]["resolved_provers"])
        # Sub-millisecond settings are rejected rather than disabling ML timeouts.
        with self.assertRaisesRegex(ValueError, "0.001"):
            replace(self.config, step_timeout_s=0.000001)

    def test_babel_locale_source_modes_and_hundred_context(self):
        from eval.pipeline.hol_light_to_isabelle.v2_dsp.export_dsp import export_record
        from eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.extract_hol_light import extract_records as hundred
        babel = extract_records(topic="circle_average", target_key="circleAverage_center_independent")[0]
        for mode in ("draft", "hol-light-proof"):
            raw = {**babel, "draft": "Unfold both definitions and use integral_shift."}
            record = export_record(raw, sketch_source=mode)
            record["isabelle_sketch"] = "proof -\n show ?thesis unfolding circleAverage_def circleMap_def\n sledgehammer\nqed"
            result = Checker(self.config).check(record, backend_metadata=self.backend)
            self.assertTrue(result["verified"], result["verify_error"])
        record = hundred(topic="030_the_ballot_problem", target_key="all_countings")[0]
        self.assertTrue(Checker(self.config).check_context(record, backend_metadata=self.backend)["baseline_ok"])
        for mode in ("draft", "hol-light-proof"):
            raw = {**record, "draft": "Use all_countings_set and the cardinality of fixed-size subsets."}
            row = export_record(raw, expected_source="hundred-theorems", sketch_source=mode)
            row["isabelle_sketch"] = "by (simp add: all_countings_set n_subsets)"
            result = Checker(self.config).check(row, backend_metadata=self.backend)
            self.assertTrue(result["verified"], result["verify_error"])


    def test_corrected_real_run_sketches_in_circle_average_locale(self):
        """Manual syntax diagnostics; never counted as model-generated successes."""
        import json
        from eval.pipeline.hol_light_to_isabelle.v2_dsp.export_dsp import export_record
        examples = json.loads((Path(__file__).parent / "fixtures/DSP_Sketch_Syntax.json").read_text(encoding="utf-8"))
        raw = extract_records(topic="circle_average", target_key="circleAverage_center_independent")[0]
        raw["draft"] = "Unfold the definitions and apply integral_shift."
        for mode, name in [("draft", "draft_corrected"), ("hol-light-proof", "direct_corrected")]:
            with self.subTest(mode=mode):
                row = export_record(raw, sketch_source=mode)
                row["isabelle_sketch"] = examples[name]
                result = Checker(self.config).check(row, backend_metadata=self.backend)
                self.assertTrue(result["verified"], result["verify_error"])
                self.assertTrue(result["native_search"]["target_closed"])

    def test_isabelle_judges_the_form_of_a_sketch(self):
        parent = NativeSearch(self.config).infrastructure(deadline=time.monotonic() + self.config.target_timeout_s)
        checker = Checker(self.config, native_factory=lambda cfg: PreparedNative(cfg, parent))
        for sketch, failure in (
            ("using TrueI by simp", None),
            ("unfolding True_def\nproof (rule refl)\nqed", None),
            ("proof (cases True)\n case True then show ?thesis by simp\nqed simp_all", None),
            ("proof - show ?thesis using TrueI sledgehammer [timeout = 5] qed", None),
            ("apply simp\ndone", None),
            # A by without a proper method is a gap like one whose method fails.
            ("by", None),
            ("by\n unfold True_def\n rule refl", None),
            ("by simp\nqed", "sketch_step_failure"),
            ("proof -\n show ?thesis by simp", "incomplete_proof"),
            ("I could not find a proof.", "rejected_proof"),
        ):
            with self.subTest(sketch=sketch):
                result = checker.check(control_record(sketch), backend_metadata=self.backend)
                self.assertEqual(failure, result["failure_category"], result["verify_error"])
                self.assertEqual(failure is None, result["verified"])

    def test_hundred_rsum_bound_original_context_imports(self):
        """Real import graph + 153 masked helpers; no model or target proof supplied."""
        from eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.extract_hol_light import extract_records as hundred
        config = replace(self.config, theory_imports={**self.config.theory_imports,
            "Lebesgue_Measure": "HOL-Analysis.Lebesgue_Measure",
            "Tagged_Division": "HOL-Analysis.Tagged_Division"})
        record = hundred(topic="015_the_fundamental_theorem_of_integral_calculus", target_key="rsum_bound")[0]
        result = Checker(config).check_context(record, backend_metadata=config.metadata())
        self.assertTrue(result["baseline_ok"], result)
        self.assertIn("HOL-Analysis", result["native_result"]["import_resolution"]["session_dependencies"])

    def test_preflight_context_regressions_in_real_isabelle(self):
        from eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.extract_hol_light import extract_records as hundred
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.acceptance import PreparedNative
        parent = NativeSearch(self.config).infrastructure(deadline=time.monotonic() + self.config.target_timeout_s)
        checker = Checker(self.config, native_factory=lambda cfg: PreparedNative(cfg, parent))
        for topic, name in (
            ('078_the_cauchy-schwarz_inequality', 'norm_cauchy_schwarz'),
            ('089_the_factor_and_remainder_theorems', 'poly_add'),
            ('098_bertrand_s_postulate', 'bertrand'),
        ):
            with self.subTest(topic=topic):
                record = hundred(topic=topic, target_key=name)[0]
                self.assertTrue(checker.check_context(record, backend_metadata=self.backend)['baseline_ok'])

    def test_external_e_prover_reconstruction_and_target_completion(self):
        # The default True control may be solved by an integrated tactic. This
        # explicitly tests the bundled external ATP + preplay + reconstruction.
        config = replace(self.config, provers=("e",))
        proof = 'proof -\n show "True"\n sledgehammer\nqed'
        result = Checker(config).check(control_record(proof), force_hammer=True,
                                       backend_metadata=config.metadata())
        self.assertTrue(result["verified"], result["verify_error"])
        settings = result["prover_settings"]
        self.assertEqual("e", settings["resolved_provers"])
        self.assertEqual("preplayed", settings["reconstruction_source"])
        self.assertGreater(int(settings["preplayed_count"]), 0)
        self.assertTrue(result["native_search"]["target_closed"])

    def test_context_may_hide_constants_that_the_library_has_lost(self):
        context = ('definition v2_extra :: nat where "v2_extra = 1"\n'
                   'hide_const (open) UnivPoly.coeff  v2_extra\nhide_const (open) Module.smult\n')
        # The name is a free Boolean variable here. The constant of type nat would be a type error.
        row = control_record("by simp", extra_context=context, conclusion=r"v2_extra \<or> \<not> v2_extra")
        result = Checker(self.config).check(row, backend_metadata=self.backend)
        self.assertTrue(result["verified"], result["verify_error"])

    def test_an_imported_theory_may_use_the_names_of_library_constants(self):
        # FOL_Syntax of the AFP has an abbreviation "Not". No target that imports it could load the worker.
        native = NativeSearch(self.config)
        deadline = time.monotonic() + self.config.startup_timeout_s
        folder, parent = native.infrastructure(deadline=deadline)
        directory = Checker(self.config).directory("test-names-")
        names = "Trueprop Not Ex All conj implies less_eq less Ball sum power case_prod".split()
        (directory / "V2_Names.thy").write_text("theory V2_Names imports DSP_Native\nbegin\n" + "".join(
            f'abbreviation {name} :: "nat \\<Rightarrow> nat" where "{name} n \\<equiv> n"\n' for name in names) + "end\n",
            encoding="utf-8")
        (directory / "V2_Worker.thy").write_text(
            "theory V2_Worker imports V2_Names\nbegin\n" + copy_worker(directory) + "end\n", encoding="utf-8")
        session = "V2_Names_" + uuid.uuid4().hex
        (directory / "ROOT").write_text(f"session {session} = {parent} +\n  options [document = false]\n"
                                        "  theories V2_Worker\n", encoding="utf-8")
        native.compile(directory, session, "the worker does not load", deadline=deadline, parent_dir=folder)

    def test_imported_smt_setting_does_not_enable_oracle_proofs(self):
        row = control_record("by (smt)", extra_context="declare [[smt_oracle = true]]\n")
        result = Checker(self.config).check(row, backend_metadata=self.backend)
        self.assertTrue(result["verified"], result["verify_error"])
        self.assertTrue(result["native_search"]["target_closed"])
        self.assertNotIn("native_replay", result)

    def test_inherited_target_theory_is_rejected_before_search(self):
        case = next(c for c in proof_cases() if c.name == "inherited_theory_search")
        result = Checker(self.config).check(case.record, backend_metadata=self.backend)
        self.assertFalse(result["verified"])
        self.assertEqual("context_error", result["failure_category"])
        self.assertIn("already inherited", result["verify_error"])



if __name__ == "__main__":
    unittest.main()

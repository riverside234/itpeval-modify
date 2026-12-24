"""Run the comparison experiments of the sampled command without a lab prover or a live API account."""

from collections import Counter
from contextlib import asynccontextmanager, redirect_stderr
from dataclasses import replace
import io
import os
from pathlib import Path
import re
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import key, read_jsonl, repo_path
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.sketch_prompt import (
    CLOSING, ISABELLE_OUTPUT_RULES, ISABELLE_PROOF_REQUIREMENTS, helper_rules, proof_state_rules,
)
from eval.pipeline.hol_light_to_isabelle.context_helpers.contracts import ContextConfig
from eval.pipeline.hol_light_to_isabelle.context_helpers.source_index import SourceIndex
from eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.extract_hol_light import extract_records
from eval.pipeline.proof_transfer import llm
from eval.pipeline.translation.prompt import build_prompt
from eval.sampled_evaluation import direct_translation, draft, run as runner
from eval.sampled_evaluation.export_diagnostics import diagnostic

NATIVE = "eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp"
WORKFLOW = "eval.pipeline.hol_light_to_isabelle.context_helpers.workflow"
DRAFT_TEXT = "### Step 1\nClaim: the counts agree\nJustification: induction on a and b"
THEORY = "theory Ballot imports {} begin\nlemma ballot: {}\nend"
HOL_FILE = """
needs "Library/prime.ml";;                      (* setup command *)
let square = new_definition `square n = n * n`;;
let BASE = prove (`base`, ARITH_TAC);;
let UNUSED = prove (`unused`, MESON_TAC[BASE]);;
let UNUSED_TAC th = MESON_TAC[UNUSED; th];;
let UNUSED_DEF = new_definition `idle n = square n`;;
parse_as_infix("beats",(12,"right"));;
let beats = new_definition `a beats b <=> b < square a`;;
parse_as_infix("-->",(13,"right"));;
let funspace = new_definition `(s --> t) = {f:A->B | T}`;;
let vote_INDUCT,vote_RECURSION = define_type "vote = A | B";;
let STEP_TAC = REWRITE_TAC[square; BASE];;
let LEMMA_A = prove (`a`, STEP_TAC);;
let LEMMA_A = GSYM LEMMA_A;;
let PAIR = prove (`p /\\ q`, ARITH_TAC)
let LEFT_PART = CONJUNCT1 PAIR;;
let MOVED = prove (`moved`, ARITH_TAC);;
add_translation_invariants [MOVED];;
let THEOREM_B = prove (`UNUSED = b`, (* Not UNUSED *) DISCH_THEN(fun th -> MP_TAC th) THEN MESON_TAC[LEMMA_A; LEFT_PART]);;
let cube = new_definition `cube n = n * n * n`;;
let THEOREM_C = prove (`cube m beats k`, GEOM_ORIGIN_TAC `x:real^N`);;
let THEOREM_D = prove (`(s --> {A}) = {}`, SET_TAC[]);;
"""
BUILD_ERRORS = {
    "by blast": '*** Failed to finish proof (line 2 of "/lab/private/Ballot.thy"):\n*** goal (1 subgoal):\n***  1. False',
    "Triangle.Angles": '*** Cannot load theory "Triangle.Angles"\n*** Bad import of theory "Triangle.Angles"',
}


class ExperimentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.population = extract_records(topic="030_the_ballot_problem")

    def setUp(self):
        base = repo_path("eval/results")
        base.mkdir(parents=True, exist_ok=True)
        work = tempfile.TemporaryDirectory(dir=base)
        self.addCleanup(work.cleanup)
        self.work = Path(work.name)
        self.requests, self.builds, self.checks = [], [], Counter()
        self.models = Counter()  # The requests by model and thinking level.
        self.replies = {}  # An answer or an exception for the requests that contain the key.

    def reply(self, system, user):
        stage = ("draft" if system == draft.SYSTEM_PROMPT else
                 "itpeval" if "interactive theorem proving" in system else "sketch")
        self.requests.append((stage, system, user))
        for text, answer in self.replies.items():
            if text in user:
                return answer
        return {"draft": DRAFT_TEXT, "sketch": "by simp", "itpeval": THEORY.format("Main", '"True" by simp')}[stage]

    def sent(self, stage):
        return [(system, user) for name, system, user in self.requests if name == stage]

    def invoke(self, experiment, *flags, count=3, folder="main"):
        test, backend = self, {"backend": "isabelle-native", "isabelle_version": "Isabelle2026",
                               "backend_fingerprint": "fixture"}

        class Api:
            def __init__(self, **options):
                self.responses = SimpleNamespace(create=self.create)

            async def __aenter__(self):
                return self

            async def __aexit__(self, *error):
                pass

            async def create(self, **payload):
                test.models[payload["model"], payload["reasoning"]["effort"]] += 1
                answer = test.reply(*(message["content"][0]["text"] for message in payload["input"]))
                if isinstance(answer, Exception):
                    raise answer
                return {"status": "completed", "output_text": answer, "usage": {"input_tokens": 10, "output_tokens": 2}}

        class Claude(Api):
            def __init__(self, **options):
                self.messages = SimpleNamespace(stream=self.stream)

            @asynccontextmanager
            async def stream(self, **payload):
                test.models[payload["model"], payload["output_config"]["effort"]] += 1
                answer = test.reply(payload["system"][0]["text"], payload["messages"][0]["content"])

                async def message():
                    return {"stop_reason": "end_turn", "content": [{"type": "text", "text": answer}],
                            "usage": {"input_tokens": 3, "cache_read_input_tokens": 7, "output_tokens": 2}}

                yield SimpleNamespace(get_final_message=message)

        class Native:
            """The Isabelle worker of the pipeline."""
            def request(self, record, sketch, *, action, **options):
                test.checks[action] += 1
                result = {"success": True, "import_resolution": {"resolved_imports": ["Main"]}}
                if action == "search":
                    result.update(target_closed=True, isabelle_proof=sketch, step_results=[])
                return result

        class Build:
            """The plain Isabelle build of the direct translation."""
            def __init__(self, config):
                # Settings of the proof search must not reach ITPEval's check, or its saved results expire.
                test.assertEqual((1, 1200), (config.threads, config.target_timeout_s))

            def encode_symbols(self, text):
                return text.replace("\u2200", "\\<forall>")

            def run_build(self, directory, session, *, timeout_s, deadline):
                theory, = directory.glob("*.thy")
                text = theory.read_text(encoding="utf-8")
                if theory.stem != "Control":
                    test.builds.append((theory.stem, text, (directory / "ROOT").read_text(encoding="utf-8")))
                error = next((message for part, message in BUILD_ERRORS.items() if part in text), "")
                (directory / "build.log").write_text(error, encoding="utf-8")
                return int(bool(error))

        dataset = replace(runner.DATASETS["hundred-theorems"], results_dir=str(self.work / folder))
        metadata = {"isabelle_version_banner": "Isabelle2026", "distribution_sources_sha256": "fixture"}
        argv = ["run", "--dataset", "hundred-theorems", "--count", str(count), "--seed", "5", "--workers", "4",
                "--sketch-concurrency", "2", "--experiment", experiment, *flags]
        with patch.dict(runner.DATASETS, {"hundred-theorems": dataset}), patch.dict(
                runner.EXTRACT, {"hundred-theorems": lambda: self.population}), patch.object(
                runner, "REPORTS", self.work / folder / "eval-res"), patch("sys.argv", argv), patch.dict(
                "sys.modules", {"openai": SimpleNamespace(AsyncOpenAI=Api),
                                "anthropic": SimpleNamespace(AsyncAnthropic=Claude, __version__="1.0.0")}), patch.dict(
                os.environ, {"OPENAI_API_KEY": "fixture", "ANTHROPIC_API_KEY": "fixture"}), patch(
                WORKFLOW + ".prepare_batch", side_effect=lambda cfg, records, plan: (cfg, backend, lambda _: Native())), patch(
                NATIVE + ".parallel.available_cpus", return_value=60), patch(
                NATIVE + ".parallel.available_memory_bytes", return_value=256 * 1024**3), patch.object(
                runner.DspConfig, "metadata", return_value=metadata), patch.object(
                direct_translation, "build_sessions", side_effect=lambda cfg, sessions, plan: self.checks.update(sessions)), patch.object(
                direct_translation, "NativeSearch", Build):
            self.assertEqual(0, runner.main())
        self.run = self.work / folder / "context_helpers" / "sampled" / f"n{count}-seed-5"
        suffix = "-staged" if "--staged" in flags else "-inspection" if "--inspect-only" in flags else ""
        suffix = "-claude-sonnet-5-5" * ("claude-sonnet-5-5" in flags) + suffix
        report = self.work / folder / "eval-res" / (
            f"hundred-theorems-n{count}-seed-5-{'expand' if experiment == 'sketch' else experiment}{suffix}.md")
        failures = report.parent / "failure" / report.name
        return report.read_text(encoding="utf-8"), failures.read_text(encoding="utf-8")

    def outcomes(self, arm):
        return {row["target"][3]: row for row in read_jsonl(self.run / arm / "outcomes.jsonl")}

    def test_every_experiment_evaluates_the_same_theorems_in_the_same_order(self):
        samples, ids = [], set()
        for folder, experiments in (("main", ("itpeval", "draft", "sketch")), ("other", ("sketch",))):
            for experiment in experiments:
                report, _ = self.invoke(experiment, folder=folder)
                ids.add(re.search(r"Sample `(\w+)`", report)[1])
                samples.append([row["target"] for row in read_jsonl(
                    self.run / {"sketch": "expand"}.get(experiment, experiment) / "outcomes.jsonl")])
            self.assertEqual([list(key(row)) for row in read_jsonl(self.run / "records.jsonl")], samples[-1])
            self.assertFalse(list(self.run.glob("*.tmp")))
        self.assertEqual([samples[0]] * 4, samples)
        self.assertEqual(1, len(ids))
        self.assertEqual(3, len({tuple(target) for target in samples[0]}))
        self.assertEqual(6, self.checks["context"])  # Three in each folder. Draft and Sketch share them.

    def test_another_model_gets_the_same_requests_and_keeps_its_own_results(self):
        reports = {name: self.invoke(name)[0] for name in runner.EXPERIMENTS}
        self.assertEqual({("gpt-6.1-terra", "high"): 12}, dict(self.models))
        first, self.requests = sorted(self.requests), []
        saved = {path: path.read_bytes() for path in self.work.rglob("*") if path.is_file()}
        for name, before in reports.items():
            report, _ = self.invoke(name, "--model", "claude-sonnet-5-5")
            self.assertIn("Model **gpt-6.1-terra** · Thinking level **high**", before)
            self.assertIn("Model **claude-sonnet-5-5** · Thinking level **high**", report)
            self.assertIn("| 3 | 30 | 21 | 6 | 3/3 |", report)  # Input includes the cached tokens.
            self.assertEqual(*(re.search(r"Sample `(\w+)`", text)[1] for text in (before, report)))
            arm = {"sketch": "expand"}.get(name, name)
            self.assertEqual(self.outcomes(arm).keys(), self.outcomes(arm + "-claude-sonnet-5-5").keys())
        self.assertEqual(first, sorted(self.requests))
        self.assertEqual(12, self.models["claude-sonnet-5-5", "high"])
        self.assertEqual(3, self.checks["context"])  # The models share the context checks.
        self.assertEqual(saved, {path: path.read_bytes() for path in saved})
        self.requests = []
        for flags in ([], ["--model", "claude-sonnet-5-5"]):
            for name in runner.EXPERIMENTS:
                self.invoke(name, *flags)
        self.assertFalse(self.requests)  # Each model finds its own answers.

    def test_itpeval_sends_its_own_prompt_once_and_only_builds_the_answer(self):
        limit = RuntimeError("PRIVATE_PROVIDER_BODY")
        limit.status_code = 429
        self.replies = {
            '"ALL_COUNTINGS"': "```isabelle\n" + THEORY.format('Main "HOL-Analysis.Analysis" "HOL-Library.Multiset"',
                                                              '"\u2200x. x = x" by simp') + "\n```",
            '"BALLOT"': THEORY.format("Main", '"True" sorry'),
            '"VALID_COUNTINGS"': THEORY.format("Main", '"False" by blast'),
            '"VALID_COUNTINGS_SUC"': limit,
        }
        report, failures = self.invoke("itpeval", count=4)
        records = {row["hol_light_target_name"]: row for row in self.population}
        self.assertEqual(4, len(self.requests))
        for system, user in self.sent("itpeval"):
            name = re.search(r'proof of "(\w+)"', user)[1]
            record = records[name]
            source = direct_translation.theorem_source(record)
            self.assertEqual((system, user), tuple(build_prompt(
                title=name, src_prover="hol-light", tgt_prover="isabelle", source_content=source, mode="proofs")))
            self.assertIn(record["hol_light_proof"], source)
            self.assertIn('define_type\n "vote = A | B"', source)  # The definitions before the theorem.
            self.assertTrue(source.endswith(";;") and source.index("vote = A | B") < source.index(f"let {name} = prove"))
            self.assertNotIn(record["isabelle_statement"], user)
        exported = [diagnostic(row) for row in read_jsonl(self.run / "itpeval" / "verified.jsonl")]
        self.assertEqual(3, sum("isabelle_translation" in row for row in exported))  # Also the one that passed.
        self.assertEqual({row["isabelle_statement"] for row in self.population},
                         {row["isabelle_statement"] for row in exported})
        self.assertEqual({"HOL": 1, "HOL-Analysis": 1}, dict(self.checks))  # No context, Sketch or search.
        rows = self.outcomes("itpeval")
        self.assertEqual({"all_countings": None, "main_real": "incomplete_translation", "valid_countings": "isabelle_error",
                          "valid_countings_Suc_Suc": "translation_error"},
                         {name: row["failure_category"] for name, row in rows.items()})
        self.assertEqual(["Markdown fence", "Unicode symbols", "library heap"], rows["all_countings"]["allowances"])
        self.assertEqual(2, len(self.builds))  # Neither the refused nor the missing theory.
        name, theory, root = next(build for build in self.builds if "forall" in build[1])
        self.assertEqual("Ballot", name)
        self.assertTrue(theory.startswith("theory Ballot imports"))
        self.assertRegex(root, r'^session "ITPEval_\w+" = "HOL-Analysis" \+\n')
        self.assertIn('  sessions "HOL-Library"\n  theories "Ballot"\n', root)
        self.assertIn("Accepted by Isabelle **1/4 (25.0%)**", report)
        self.assertIn("Files passed **0/1 (0.0%)**", report)
        self.assertIn("Unicode symbols (1)", report)
        self.assertIn("| Translation | 4 | 30 |", report)
        self.assertIn("Translation refused before the build", failures)
        self.assertIn('Failed to finish proof (line 2 of "Ballot.thy")', failures)
        self.assertIn("HTTP 429", failures)
        self.assertNotIn("PRIVATE", report + failures + (self.run / "itpeval" / "translations.jsonl").read_text(encoding="utf-8"))

        self.requests, self.builds = [], []
        self.replies = {}
        report, _ = self.invoke("itpeval", count=4)
        self.assertEqual(1, len(self.requests))  # Only the request that failed.
        self.assertEqual(1, len(self.builds))
        self.assertIn("Accepted by Isabelle **2/4 (50.0%)**", report)
        self.assertIn("Reused 3 translations and 2 Isabelle results. Built 1 theories.", report)

    def test_itpeval_input_holds_everything_that_the_proof_uses(self):
        index = SourceIndex(HOL_FILE, ContextConfig())

        def shown(name):
            view = SimpleNamespace(index=index, root=index.preceding(name, len(HOL_FILE)))
            with patch.object(direct_translation, "load_source", return_value=view):
                return direct_translation.theorem_source({})

        source = shown("THEOREM_B")
        self.assertEqual(["square", "BASE", "STEP_TAC", "LEMMA_A", "LEMMA_A", "PAIR", "LEFT_PART", "THEOREM_B"],
                         re.findall(r"^let (\w+)", source, re.MULTILINE))
        self.assertTrue(source.startswith('needs "Library/prime.ml";;'))
        self.assertIn("let BASE = prove (`base`, ARITH_TAC);;", source)  # With its proof.
        for unused in ("add_translation_invariants", "parse_as_infix"):
            self.assertNotIn(unused, source)

        # Terms use the definitions of their constants. GEOM_ORIGIN_TAC uses the registered lemma without naming it.
        source = shown("THEOREM_C")
        self.assertEqual(["square", "beats", "MOVED", "cube", "THEOREM_C"],
                         re.findall(r"^let (\w+)", source, re.MULTILINE))
        self.assertIn('parse_as_infix("beats",(12,"right"));;', source)
        self.assertIn("add_translation_invariants [MOVED];;", source)
        self.assertNotIn("-->", source)

        # The constant is an operator, or a constructor with a short name.
        source = shown("THEOREM_D")
        self.assertEqual(["funspace", "vote_INDUCT", "THEOREM_D"], re.findall(r"^let (\w+)", source, re.MULTILINE))
        self.assertIn('parse_as_infix("-->",(13,"right"));;', source)

    def test_a_larger_itpeval_sample_reuses_the_smaller_one(self):
        self.replies = {'"BALLOT"': THEORY.format('Main "Triangle.Angles"', '"True" by simp')}
        self.invoke("itpeval", count=2)
        self.invoke("itpeval", count=4)
        self.assertEqual(4, len(self.requests))
        self.assertEqual(4, len(self.builds))
        self.assertEqual("import_error", self.outcomes("itpeval")["main_real"]["failure_category"])
        self.assertEqual(2, sum("proof_reused_from" in row for row in self.outcomes("itpeval").values()))
        self.invoke("itpeval", "--no-resume", count=4)
        self.assertEqual(8, len(self.requests))
        self.assertEqual(8, len(self.builds))

    def test_draft_experiment_only_adds_the_request_between_proof_and_sketch(self):
        self.invoke("sketch")
        direct = self.sent("sketch")
        self.requests = []
        report, _ = self.invoke("draft")
        self.assertEqual({"context": 3, "search": 6}, dict(self.checks))  # Both experiments share the context checks.
        self.assertIn("Verified **3/3 (100.0%)**", report)
        self.assertIn("Files passed **1/1 (100.0%)**", report)
        self.assertIn("| Draft | 3 | 30 |", report)
        self.assertIn("| Sketch | 3 | 30 |", report)
        self.assertIn("Draft and Sketch model", report)

        def material(user):
            return user.rpartition("\n\n")[0]

        self.assertEqual({material(user) for _, user in direct}, {material(user) for _, user in self.sent("draft")})
        for (source_rules, _), (draft_rules, user) in zip(direct, self.sent("sketch")):
            for rules in (ISABELLE_OUTPUT_RULES, ISABELLE_PROOF_REQUIREMENTS):
                self.assertIn(rules, source_rules)
                self.assertIn(rules, draft_rules)
            for rules in (proof_state_rules, helper_rules):
                self.assertIn(rules("source"), source_rules)
                self.assertIn(rules("draft"), draft_rules)
            self.assertIn(DRAFT_TEXT, user)
            self.assertNotIn("HOL LIGHT", user)
            self.assertTrue(user.endswith(CLOSING))
            self.assertIn(user[:user.index("MATHEMATICAL PROOF DRAFT")], {
                text[:text.index("SELECTED HOL LIGHT STATEMENT")] for _, text in direct})
        inputs = read_jsonl(self.run / "draft" / "inputs.jsonl")
        self.assertEqual({("draft", DRAFT_TEXT)}, {(row["sketch_source"], row["draft"]) for row in inputs})
        self.requests = []
        self.invoke("draft")
        self.assertFalse(self.requests)

    def test_failed_draft_is_reported_and_only_that_target_is_repeated(self):
        limit = RuntimeError("PRIVATE_PROVIDER_BODY")
        limit.status_code = 429
        self.replies = {"/main_real\n": limit}
        report, failures = self.invoke("draft", count=4)
        self.assertEqual((4, 3), (len(self.sent("draft")), len(self.sent("sketch"))))
        self.assertIn("Verified **3/4 (75.0%)**", report)
        self.assertIn("## Draft generation · `draft_error` (1)", failures)
        self.assertIn("HTTP 429", failures)
        self.requests, self.replies = [], {}
        report, failures = self.invoke("draft", "--staged", count=4)
        self.assertEqual((1, 1), (len(self.sent("draft")), len(self.sent("sketch"))))
        self.assertIn("All 4 targets verified.", failures)

    def test_itpeval_inspection_writes_the_requests_without_sending_them(self):
        report, _ = self.invoke("itpeval", "--inspect-only")
        self.assertFalse(self.requests or self.builds)
        self.assertIn("Offline inspection prepared 3 targets.", report)
        self.assertEqual(3, sum("HOL Light proof ===" in row["user"] for row in read_jsonl(
            self.run / "itpeval" / "inspection.jsonl")))

    def test_unsuitable_options_are_refused(self):
        for message, flags in {
            "needs --dataset hundred-theorems": ["--dataset", "babel-formal", "--experiment", "draft"],
            "does not use --proof-completion, --staged": ["--experiment", "itpeval", "--staged", "--proof-completion"],
            "same references as --experiment sketch": ["--experiment", "draft", "--inspect-only"],
            "not allowed with argument --model": ["--model", "claude-sonnet-5-5", "--llm-config", "profile.json"],
            "invalid choice: 'gpt-9'": ["--model", "gpt-9"],
        }.items():
            errors = io.StringIO()
            with self.subTest(flags=flags), redirect_stderr(errors), patch(
                    "sys.argv", ["run", "--dataset", "hundred-theorems", *flags]), self.assertRaises(SystemExit):
                runner.main()
            self.assertIn(message, errors.getvalue())

    def test_theories_are_named_and_refused_as_in_itpeval(self):
        header = 'theory "Foo"\n  imports Complex_Main "HOL-Library.Multiset" "HOL-Probability.Probability"\nbegin\n'
        self.assertEqual(("Foo", ["HOL-Library", "HOL-Probability"]), direct_translation.theory_header(header))
        self.assertEqual("HOL-Probability", direct_translation.parent_session(["HOL-Library", "HOL-Probability"]))
        self.assertEqual("HOL", direct_translation.parent_session(["HOL-Library"]))
        self.assertEqual(("Hello", []), direct_translation.theory_header("No theory here."))
        for text, category in {
            "lemma a: True by simp (* no sorry *)": None,
            "lemma a: True\n  oops\nlemma b: True by simp": "incomplete_translation",
            "axiomatization where a: False\nlemma b: False by (rule a)": "incomplete_translation",
            "definition a where \"a = True\"": "no_theorem",
            "lemma \"unfinished": None,  # Isabelle reports the open string.
        }.items():
            with self.subTest(text=text):
                self.assertEqual(category, (direct_translation.refusal(header + text) or [None])[0])

    def test_a_local_profile_gets_one_request_at_a_time(self):
        prompts = [(name, SimpleNamespace(system_prompt="rules", user_prompt=name)) for name in "ab"]
        found = []
        with patch.object(llm, "call_draft_model", side_effect=["first", ValueError("offline")]) as call:
            llm.call_draft_models(prompts, SimpleNamespace(backend="vllm"), concurrency=8,
                                  finish=lambda name, answer, error, seconds: found.append((name, answer, str(error))))
        self.assertEqual([("a", "first", "None"), ("b", None, "offline")], found)
        self.assertEqual(["a", "b"], [item.kwargs["user_prompt"] for item in call.call_args_list])


if __name__ == "__main__":
    unittest.main()

"""Run the comparison experiments of the sampled command without a lab prover or a live API account."""

from collections import Counter
from contextlib import asynccontextmanager, redirect_stderr
from dataclasses import replace
import io
import os
from pathlib import Path
import re
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import key, read_jsonl, repo_path
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.checker import HEURISTICS
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.sketch_prompt import (
    CLOSING, ISABELLE_OUTPUT_RULES, ISABELLE_PROOF_REQUIREMENTS, helper_rules, proof_state_rules,
)
from eval.pipeline.hol_light_to_isabelle.context_helpers.contracts import ContextConfig
from eval.pipeline.hol_light_to_isabelle.context_helpers.datasets import DRAFT_SKETCH
from eval.pipeline.hol_light_to_isabelle.context_helpers.source_index import SourceIndex
from eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.extract_hol_light import extract_records
from eval.pipeline.inference import batch
from eval.pipeline.proof_transfer import llm
from eval.pipeline.translation.prompt import build_prompt
from eval.sampled_evaluation import direct_translation, draft, finished_proof, original_dsp, run as runner
from eval.sampled_evaluation.export_diagnostics import diagnostic
from eval.sampled_evaluation.statement_context import statement_context
from inference.fixtures import FakeBatches

NATIVE = "eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp"
WORKFLOW = "eval.pipeline.hol_light_to_isabelle.context_helpers.workflow"
FOLDERS = {"sketch": "expand", **runner.REVISED}  # The other experiments are the names of their folders.
DRAFT_TEXT = "### Step 1\nClaim: the counts agree\nJustification: induction on a and b"
THEORY = "theory Ballot imports {} begin\nlemma ballot: {}\nend"
# Answers to the DSP prompts can go on with the marks of the examples and repeat the theorem.
SOLUTION = "### Solution\n\nThe counts agree by induction.*)\n\nFormal:\ntheorem wrong: True"
DSP_PROOF = "proof -\n  (* The counts agree by $\\frac{1}{2}$. *)\n  show ?thesis sledgehammer\nqed"
DSP_SKETCH = 'Formal:\ntheorem\n  assumes "a > 0"\n  shows "b > 0"\n' + DSP_PROOF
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
        self.dataset, self.time_limit = "hundred-theorems", 1200
        self.requests, self.builds, self.checks = [], [], Counter()
        self.models = Counter()  # The requests by model and thinking level.
        self.replies = {}  # An answer or an exception for the requests that contain the key.
        self.proofs = {}  # What the Isabelle worker got, by theorem.
        self.batches = FakeBatches(self.batched_reply)
        self.pause = lambda seconds: None  # What a run does between two looks at its batch.

    def reply(self, system, user):
        stage = ("draft" if system == draft.SYSTEM_PROMPT else
                 "atp" if system == finished_proof.DIRECT_SYSTEM else
                 "itpeval-statement" if finished_proof.PROOF_BODY in system else
                 "itpeval" if "interactive theorem proving" in system else
                 "sketch" if system != original_dsp.SYSTEM_PROMPT else
                 "dsp draft" if user.startswith(original_dsp.DRAFT_TASK) else "dsp sketch")
        self.requests.append((stage, system, user))
        for text, answer in self.replies.items():
            if text in user:
                return answer
        return {"draft": DRAFT_TEXT, "itpeval": THEORY.format("Main", '"True" by simp'),
                "dsp draft": SOLUTION, "dsp sketch": DSP_SKETCH}.get(stage, "by simp")

    def batched_reply(self, request):
        """The answer to one request of a batch. Batched and other requests are counted apart."""
        effort = (request.get("reasoning") or request["output_config"])["effort"]
        self.models["batched " + request["model"], effort] += 1
        system, user = ([message["content"][0]["text"] for message in request["input"]] if "input" in request else
                        (request["system"][0]["text"], request["messages"][0]["content"]))
        return self.reply(system, user)

    def sent(self, stage):
        return [(system, user) for name, system, user in self.requests if name == stage]

    def invoke(self, experiment, *flags, count=3, folder="main", status=0):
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
            def __init__(self, config):
                self.config = config

            def request(self, record, sketch, *, action, heuristics, **options):
                test.checks[action] += 1
                result = {"success": True, "import_resolution": {"resolved_imports": ["Main"]}}
                if action == "context":
                    return result
                test.proofs[key(record)] = action, sketch
                # Each command of a finished proof can take a quarter of the limit for the theorem.
                command = test.time_limit / 4
                limits = (command, command, ()) if action == "complete" else (20, 60, HEURISTICS)
                test.assertEqual(limits, (self.config.step_timeout_s, self.config.reconstruction_timeout_s, heuristics))
                failed = "by blast" in sketch
                step = {"mode": "completion" if action == "complete" else "search", "line": "2", "source_state": "1",
                        "command": "by blast", "success": False, "error": "Failed to finish proof"}
                return {**result, "success": not failed, "target_closed": not failed, "step_results": [step] * failed,
                        **({"failure_category": "sketch_step_failure", "error": "failed command: by blast\nFailed to finish proof"}
                           if failed else {"isabelle_proof": sketch.replace("sledgehammer", "by simp")})}

        class Build:
            """The plain Isabelle build of the direct translation."""
            def __init__(self, config):
                # Settings of the proof search must not reach ITPEval's check, or its saved results expire.
                test.assertEqual((1, test.time_limit), (config.threads, config.target_timeout_s))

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

        dataset = replace(runner.DATASETS[self.dataset], results_dir=str(self.work / folder))
        metadata = {"isabelle_version_banner": "Isabelle2026", "distribution_sources_sha256": "fixture"}
        argv = ["run", "--dataset", self.dataset, "--count", str(count), "--seed", "5", "--workers", "4",
                "--sketch-concurrency", "2", "--experiment", experiment, *flags]
        with patch.dict(runner.DATASETS, {self.dataset: dataset}), patch.dict(
                runner.EXTRACT, {self.dataset: lambda: self.population}), patch.object(
                runner, "REPORTS", self.work / folder / "eval-res"), patch("sys.argv", argv), patch.dict(
                "sys.modules", {name: SimpleNamespace(**client, **vars(self.batches.modules[name])) for name, client in {
                    "openai": {"AsyncOpenAI": Api}, "anthropic": {"AsyncAnthropic": Claude}}.items()}), patch.object(
                batch, "time", SimpleNamespace(monotonic=time.monotonic, sleep=self.pause)), patch.dict(
                os.environ, {"OPENAI_API_KEY": "fixture", "ANTHROPIC_API_KEY": "fixture"}), patch(
                WORKFLOW + ".prepare_batch", side_effect=lambda cfg, records, plan: (cfg, backend, Native)), patch(
                NATIVE + ".parallel.available_cpus", return_value=60), patch(
                NATIVE + ".parallel.available_memory_bytes", return_value=256 * 1024**3), patch.object(
                runner.DspConfig, "metadata", return_value=metadata), patch.object(
                direct_translation, "build_sessions", side_effect=lambda cfg, sessions, plan: self.checks.update(sessions)), patch.object(
                direct_translation, "NativeSearch", Build):
            self.assertEqual(status, runner.main())
        self.run = self.work / folder / "context_helpers" / "sampled" / f"n{count}-seed-5"
        suffix = "-staged" if "--staged" in flags else "-inspection" if "--inspect-only" in flags else ""
        suffix = "-claude-sonnet-5-5" * ("claude-sonnet-5-5" in flags) + suffix
        report = self.work / folder / "eval-res" / (
            f"{self.dataset}-n{count}-seed-5-{FOLDERS.get(experiment, experiment)}{suffix}.md")
        failures = report.parent / "failure" / report.name
        return report.read_text(encoding="utf-8"), failures.read_text(encoding="utf-8")

    def results(self, experiment, name, suffix=""):
        return read_jsonl(self.run / (FOLDERS.get(experiment, experiment) + suffix) / name)

    def outcomes(self, experiment, suffix=""):
        return {row["target"][3]: row for row in self.results(experiment, "outcomes.jsonl", suffix)}

    def test_every_experiment_evaluates_the_same_theorems_in_the_same_order(self):
        samples, ids = [], set()
        for folder, experiments in (("main", ("itpeval", "atp", "dsp", "draft", "itpeval-statement", "sketch")),
                                    ("other", ("sketch",))):
            for experiment in experiments:
                report, _ = self.invoke(experiment, folder=folder)
                ids.add(re.search(r"Sample `(\w+)`", report)[1])
                samples.append([row["target"] for row in self.results(experiment, "outcomes.jsonl")])
            self.assertEqual([list(key(row)) for row in read_jsonl(self.run / "records.jsonl")], samples[-1])
            self.assertFalse(list(self.run.glob("*.tmp")))
        self.assertEqual([samples[0]] * 7, samples)
        self.assertEqual(1, len(ids))
        self.assertEqual(3, len({tuple(target) for target in samples[0]}))
        self.assertEqual(6, self.checks["context"])  # Three in each folder. The experiments share them.

    def test_every_dataset_runs_every_experiment(self):
        # The theorems of most-match get more time in its config.
        for self.dataset, topic, self.time_limit in (("babel-formal", "lattice_like", 1200), ("most-match", "Cross3", 1800)):
            with self.subTest(dataset=self.dataset):
                self.population = runner.EXTRACT[self.dataset](topic=topic)
                self.requests, ids = [], set()
                self.checks.clear()
                for name in runner.EXPERIMENTS:
                    report, _ = self.invoke(name, folder=self.dataset)
                    self.assertIn(f"# {self.dataset} · ", report)
                    self.assertIn("**3/3 (100.0%)**", report)
                    ids.add(re.search(r"Sample `(\w+)`", report)[1])
                self.assertEqual(1, len(ids))
                self.assertEqual(3, self.checks["context"])  # The experiments share them.
                records = {row["target_key"]: row for row in read_jsonl(self.run / "records.jsonl")}

                direct, drafts = self.sent("sketch")[:3], self.sent("sketch")[3:]
                self.assertEqual({user.rpartition("\n\n")[0] for _, user in direct},
                                 {user.rpartition("\n\n")[0] for _, user in self.sent("draft")})
                self.assertEqual(3, len(drafts))
                for _, user in drafts:
                    self.assertIn(DRAFT_TEXT, user)
                    self.assertNotIn("HOL LIGHT", user)
                    self.assertIn(user[:user.index("MATHEMATICAL PROOF DRAFT")], {
                        text[:text.index("SELECTED HOL LIGHT STATEMENT")] for _, text in direct})
                self.assertEqual({DRAFT_SKETCH[row["source"]].prompt_version for row in records.values()}, {
                    row["sketch_prompt_version"] for row in read_jsonl(self.run / "draft" / "sketches.jsonl")})
                for stage, uses in {"atp": 1, "dsp draft": 1, "dsp sketch": 2}.items():
                    users = [user for _, user in self.sent(stage)]
                    self.assertEqual(3, len(users))
                    for row in records.values():
                        definitions, statement = statement_context(row)[0], finished_proof.given_statement(row)
                        self.assertTrue(definitions)
                        theorem = f"{finished_proof.DEFINITIONS}\n\n{definitions}\n\nTheorem:\n{statement}"
                        user, = (user for user in users if theorem in user)
                        self.assertEqual((1, uses), (user.count(definitions), user.count(statement)))
                        self.assertNotIn(row["hol_light_proof"], user)
                for stage in ("itpeval", "itpeval-statement"):
                    for _, user in self.sent(stage):
                        name = re.search(r'proof of "(\w+)"', user)[1]
                        row, = (row for row in records.values() if row["hol_light_target_name"] == name)
                        self.assertIn(row["hol_light_proof"], user)
                        self.assertEqual(stage != "itpeval", row["isabelle_statement"].strip() in user)
                    self.assertEqual(3, len(self.sent(stage)))

    def test_another_model_gets_the_same_requests_and_keeps_its_own_results(self):
        reports = {name: self.invoke(name)[0] for name in runner.EXPERIMENTS}
        self.assertEqual({("gpt-6.1-terra", "medium"): 24}, dict(self.models))
        first, self.requests = sorted(self.requests), []
        saved = {path: path.read_bytes() for path in self.work.rglob("*") if path.is_file()}
        for name, before in reports.items():
            report, _ = self.invoke(name, "--model", "claude-sonnet-5-5")
            self.assertIn("Model **gpt-6.1-terra** · Thinking level **medium**", before)
            self.assertIn("Model **claude-sonnet-5-5** · Thinking level **medium**", report)
            self.assertIn("| 3 | 30 | 21 | 6 | 3/3 |", report)  # Input includes the cached tokens.
            self.assertEqual(*(re.search(r"Sample `(\w+)`", text)[1] for text in (before, report)))
            self.assertEqual(self.outcomes(name).keys(), self.outcomes(name, "-claude-sonnet-5-5").keys())
        self.assertEqual(first, sorted(self.requests))
        self.assertEqual(24, self.models["claude-sonnet-5-5", "medium"])
        self.assertEqual(3, self.checks["context"])  # The experiments and the models share the context checks.
        self.assertEqual(saved, {path: path.read_bytes() for path in saved})
        self.requests = []
        for flags in ([], ["--model", "claude-sonnet-5-5"]):
            for name in runner.EXPERIMENTS:
                self.invoke(name, *flags)
        self.assertFalse(self.requests)  # Each model finds its own answers.

    def test_batches_hold_the_same_requests_and_share_the_answers(self):
        def results(name, suffix=""):
            return {target: (row["verified"], row["input_tokens"], row["output_tokens"], row.get("sketch_sha256"))
                    for target, row in self.outcomes(name, suffix).items()}

        for name in runner.EXPERIMENTS:
            self.assertIn("(api, medium, concurrency 2)", self.invoke(name)[0])
        expected, normal = {name: results(name) for name in runner.EXPERIMENTS}, sorted(self.requests)
        for model, flags in {"gpt-6.1-terra": [], "claude-sonnet-5-5": ["--model", "claude-sonnet-5-5"]}.items():
            with self.subTest(model=model):
                self.requests = []
                self.models.clear()
                self.batches.sent.clear()
                for name in runner.EXPERIMENTS:
                    report, _ = self.invoke(name, *flags, "--batch", folder="batched")
                    self.assertIn("(api, medium, Batch API)", report)
                    self.assertEqual(expected[name], results(name, "-claude-sonnet-5-5" * bool(flags)))
                self.assertEqual(normal, sorted(self.requests))
                self.assertEqual({("batched " + model, "medium"): 24}, dict(self.models))  # Nothing on the normal API.
                self.assertEqual([3] * 8, [len(requests) for requests in self.batches.sent.values()])
        self.requests = []
        for name in ("dsp", "atp", "itpeval"):  # A batched answer counts for a normal run and the other way round.
            self.invoke(name, folder="batched")
            self.invoke(name, "--batch")
        self.assertFalse(self.requests)

    def test_a_stopped_run_with_batches_goes_on_where_it_was(self):
        def stop(seconds):
            raise KeyboardInterrupt

        waiting, self.pause = self.pause, stop
        self.replies = {"valid_countings:": None}  # One Draft gets no answer.
        report, _ = self.invoke("dsp", "--batch", count=4, status=130)
        self.assertIn("Interrupted", report)
        self.assertEqual({"context": 4}, dict(self.checks))
        self.invoke("dsp", "--batch", count=4, status=130)  # The Drafts are there now, and the Sketches are on the way.
        self.assertEqual([4, 3], [len(requests) for requests in self.batches.sent.values()])
        self.pause = waiting
        # The failed Draft is sent again, and the batch with the other Sketches is picked up.
        self.replies = {}
        report, failures = self.invoke("dsp", "--batch", count=4)
        self.assertEqual([4, 3, 1, 1], [len(requests) for requests in self.batches.sent.values()])
        self.assertIn("All 4 targets verified.", failures)
        self.assertIn("Verified **4/4 (100.0%)**", report)
        # Only the theorem without a Draft has its context checked again, as with the normal API.
        self.assertEqual({"context": 5, "search": 4}, dict(self.checks))
        self.assertEqual({None}, {row["sketch_s"] for row in self.outcomes("dsp").values()})
        self.assertNotIn("Draft 0.0 s", report)
        self.invoke("dsp", "--batch", "--no-resume", count=4)
        self.assertEqual([4, 3, 1, 1, 4, 4], [len(requests) for requests in self.batches.sent.values()])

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

    def test_atp_shows_the_statement_with_its_definitions_and_runs_the_proof_as_it_stands(self):
        limit = RuntimeError("PRIVATE_PROVIDER_BODY")
        limit.status_code = 429
        self.replies = {
            "all_countings [code]:": "```isabelle\nlemma all_countings: \"a = b\"\n  using assms by simp\n```",
            "main_real:": "proof -\n  show ?thesis\n    sledgehammer\nqed",
            "valid_countings:": "proof (cases a)\n  by blast\nqed",
            "valid_countings_Suc_Suc:": limit,
        }
        report, failures = self.invoke("atp", count=4)
        shown = {}
        for system, user in self.sent("atp"):
            self.assertEqual(finished_proof.DIRECT_SYSTEM, system)
            task, definitions = user.split(f"\n\n{finished_proof.DEFINITIONS}\n\n")
            self.assertEqual(finished_proof.DIRECT_TASK, task)
            definitions, statement = definitions.split("\n\nTheorem:\n")
            shown[statement] = definitions
            self.assertNotRegex(definitions, r"lemma|theorem|\bby\b|proof|sorry|\(\*|HOL Light|imports|all_countings_set")
        self.assertEqual({row["isabelle_statement"] for row in self.population}, shown.keys())
        definitions, = (text for statement, text in shown.items() if statement.startswith("lemma valid_countings:"))
        self.assertRegex(definitions, r'\Adatatype vote = A \| B\n\ndefinition\n  "valid_countings a b =[^"]+"\Z')
        self.assertEqual({"context": 4, "complete": 2}, dict(self.checks))
        self.assertEqual(4, len(self.requests))
        self.assertEqual({"using assms by simp", "proof (cases a)\n  by blast\nqed"},
                         {proof for _, proof in self.proofs.values()})
        rows = self.outcomes("atp")
        self.assertEqual({"all_countings": None, "main_real": "rejected_proof", "valid_countings": "sketch_step_failure",
                          "valid_countings_Suc_Suc": "sketch_error"},
                         {name: row["failure_category"] for name, row in rows.items()})
        self.assertIn("# hundred-theorems · atp · no search", report)
        self.assertIn("Verified **1/4 (25.0%)** · Failed **3** · Blocked before the request **0**", report)
        self.assertIn("A pass proves the reference theorem.", report)
        self.assertIn("| Proof | 4 | 30 |", report)
        self.assertIn("- Proof prompt `direct_proof_p2`", report)
        self.assertIn("/all_countings` | Pass | new | new |", report)
        self.assertIn("## Isabelle proof check · `proof_step_failure` (1)", failures)
        self.assertIn("/valid_countings` (proof line 2)", failures)
        self.assertIn("## Proof refused by the safety guard · `rejected_proof` (1)", failures)
        self.assertIn("## Proof generation · `proof_error` (1)", failures)
        self.assertIn("HTTP 429", failures)
        self.assertNotRegex(report + failures, "(?i)sketch|draft|source helper|PRIVATE")
        exported = {row["target_key"]: diagnostic(row) for row in self.results("atp", "verified.jsonl")}
        self.assertEqual("using assms by simp", exported["all_countings"]["isabelle_sketch"])
        self.assertEqual(definitions, exported["valid_countings"]["isabelle_references"])
        self.assertNotIn("helper_lemmas", exported["valid_countings"])

        self.requests, self.replies = [], {}
        report, _ = self.invoke("atp", "--staged", count=4)
        self.assertEqual(1, len(self.requests))  # Only the request that failed.
        self.assertEqual(3, self.checks["complete"])
        self.assertIn("Reused 4 contexts, 3 proofs and 2 Isabelle results. Checked 1 proofs.", report)

    def test_a_statement_without_definitions_stands_alone(self):
        row = {"isabelle_statement": 'lemma a: "n = n"', "isabelle_proof_prefix": ""}
        self.assertEqual(f'{finished_proof.DIRECT_TASK}\n\nlemma a: "n = n"',
                         finished_proof.DirectProof.prompt(finished_proof.DirectProof, row).user_prompt)
        self.assertEqual('Informal:\n(*### Problem\n\nlemma a: "n = n"\n\n### Solution', original_dsp.problem(row))

    def test_results_of_the_first_prompts_stay_as_they_are(self):
        for name in runner.REVISED:
            self.invoke(name)
            # As if these were the results of the first prompts.
            (self.run / runner.REVISED[name]).rename(self.run / name)
            for path in (self.work / "main" / "eval-res").rglob(f"*-{runner.REVISED[name]}.md"):
                path.rename(path.with_name(path.name.replace(runner.REVISED[name], name)))
        saved = {path: path.read_bytes() for path in self.work.rglob("*") if path.is_file()}
        self.assertEqual(4, sum(path.suffix == ".md" for path in saved))
        sent, self.requests = sorted(self.requests), []
        for name in runner.REVISED:
            self.invoke(name)
        self.assertEqual(sent, sorted(self.requests))  # No earlier answer counts for the new prompts.
        self.assertEqual(3, self.checks["context"])  # The context checks do.
        self.assertEqual(saved, {path: path.read_bytes() for path in saved})
        self.assertEqual(4, len(list((self.work / "main" / "eval-res").rglob("*-p2.md"))))

    def test_itpeval_with_the_statement_adds_the_isabelle_side_of_the_pipeline(self):
        for name in ("sketch", "itpeval", "itpeval-statement"):
            report, _ = self.invoke(name)
        self.assertIn("# hundred-theorems · itpeval-statement · no search", report)
        self.assertIn("| Translation | 3 | 30 |", report)
        self.assertEqual({"complete"}, {action for action, _ in self.proofs.values()})
        plain = {user.partition(finished_proof.TRANSLATION)[0]: system for system, user in self.sent("itpeval")}
        pipeline = [user for _, user in self.sent("sketch")]
        self.assertEqual(3, len(self.sent("itpeval-statement")))
        for system, user in self.sent("itpeval-statement"):
            source, context = user.split("=== Isabelle/HOL context before the statement, without proofs ===\n")
            # The same request as before, except that it asks for the proof body.
            self.assertEqual(plain[source].replace(finished_proof.WHOLE_FILE, finished_proof.PROOF_BODY), system)
            context, statement = context.split("\n\n=== Isabelle/HOL statement ===\n")
            statement, end = statement.split("\n\n" + finished_proof.TRANSLATION)
            self.assertEqual("", end)
            # The same context and statement as in the main experiment.
            self.assertEqual(1, sum(f"\n~~~\n{context}\n~~~\n" in text and f"\n~~~\n{statement}\n~~~\n" in text
                                    for text in pipeline))
            self.assertIn(statement, {row["isabelle_statement"] for row in self.population})
        rows = self.results("itpeval-statement", "verified.jsonl")
        self.assertTrue(all(row["verified"] and row["isabelle_prompt_context"] for row in rows))
        self.assertFalse([row for row in rows if "source_helper_bundle" in row])

    def test_original_dsp_starts_from_the_statement_and_its_definitions(self):
        report, _ = self.invoke("dsp")
        self.assertEqual({"context": 3, "search": 3}, dict(self.checks))
        self.assertEqual({("search", DSP_PROOF)}, set(self.proofs.values()))  # Without the repeated theorem.
        self.assertIn("# hundred-theorems · dsp · native search", report)
        self.assertIn("Verified **3/3 (100.0%)**", report)
        self.assertIn("| Draft | 3 | 30 |", report)
        self.assertIn("| Sketch | 3 | 30 |", report)
        self.assertNotIn("Source helper", report)
        self.assertIn("- Draft prompt `dsp_draft_p2`\n- Sketch prompt `dsp_sketch_p2`", report)
        records = {row["isabelle_statement"]: row for row in self.results("dsp", "inputs.jsonl")}
        pool, seen = original_dsp.all_examples(), set()
        for stage in ("dsp draft", "dsp sketch"):
            self.assertEqual(3, len(self.sent(stage)))
            for _, user in self.sent(stage):
                *examples, theorem = user.split("Informal:\n")[1:]
                definitions, statement = theorem.partition("\n\n### Solution")[0].split("\n\nTheorem:\n")
                record = records[statement]
                self.assertEqual(f"(*### Problem\n\n{finished_proof.DEFINITIONS}\n\n{statement_context(record)[0]}", definitions)
                chosen = [text.removeprefix("Informal:\n") for text in original_dsp.examples_for(record)]
                shown = [text.partition("Formal:")[0] if stage == "dsp draft" else text for text in chosen]
                self.assertEqual(shown, [text.removesuffix("Example:\n").rstrip("\n") if stage == "dsp sketch"
                                         else text.removesuffix("Example:\n")[:-2] for text in examples])
                seen.update(chosen)
                rest = theorem.partition("### Solution")[2]
                self.assertEqual("" if stage == "dsp draft" else
                                 f"\n\nThe counts agree by induction.*)\n\nFormal:\n{statement}\n\n{original_dsp.CLOSING}", rest)
                self.assertNotRegex(user, "HOL Light|imports|all_countings_set")
                self.assertNotIn(record["hol_light_proof"], user)
        self.assertGreater(len(seen), 3)  # The theorems do not all get the same examples.
        self.assertEqual(20, len(pool))
        self.assertEqual({("The counts agree by induction.", "dsp")}, {
            (row["draft"], row["metadata"]["context_experiment"]["arm"]) for row in records.values()})

        self.requests = []
        report, _ = self.invoke("dsp", count=4)
        self.assertEqual(2, len(self.requests))  # A Draft and a Sketch for the one new theorem.
        self.assertIn("Reused 3 contexts, 3 Drafts, 3 Sketches and 3 proof results. Checked 1 Sketches.", report)

    def test_answers_may_repeat_the_statement(self):
        proof = "proof (induct n)\n  case 0\n  then show ?case by simp\nqed"
        for answer, expected in {
            proof: proof,
            f"private lemma (in ring) a [simp]:\n  fixes n :: \"nat\"\n  shows \"n = n\" (is \"?a = _\")\n{proof}": proof,
            f"Here it is:\n```isabelle\ntheorem a: \"by auto\"\n  {proof}\n```\nIt uses induction.": proof,
            'lemma a: "n = n" ..': "..",
            '(* lemma *) using assms by (rule b)': "(* lemma *) using assms by (rule b)",
            f"{proof}\n\nlemma b: True by simp": f"{proof}\n\nlemma b: True by simp",  # The guard refuses it.
            'lemma a: "n = n': 'lemma a: "n = n',
        }.items():
            with self.subTest(answer=answer):
                self.assertEqual(expected, finished_proof.proof_alone(answer))
        for refused in ("proof -\n  sorry\nqed", "sledgehammer", f"{proof}\n\nlemma b: True by simp", "lemma a: True", ""):
            with self.subTest(refused=refused), self.assertRaises(ValueError):
                finished_proof.read_proof(refused)
        for answer in ("(*By $a*b$.*)", "Informal:\n(*### Problem\n\nx\n\n### Solution\n\nBy $a*b$.\n*)\n\nFormal:\ntheorem", "By $a*b$."):
            with self.subTest(answer=answer):
                self.assertEqual("By $a*b$.", original_dsp.read_draft(answer))
        row = {"isabelle_statement": "lemma a: \"b\" ", "isabelle_proof_prefix": "unfolding b_def"}
        self.assertEqual("lemma a: \"b\"\n  unfolding b_def", finished_proof.given_statement(row))

    def test_inspection_writes_the_requests_without_sending_them(self):
        for experiment, marker in (("itpeval", "HOL Light proof ==="), ("itpeval-statement", "Isabelle/HOL statement ==="),
                                   ("atp", finished_proof.DIRECT_TASK)):
            with self.subTest(experiment=experiment):
                report, _ = self.invoke(experiment, "--inspect-only")
                self.assertFalse(self.requests or self.builds)
                self.assertIn("Offline inspection prepared 3 targets.", report)
                self.assertEqual(3, sum(marker in row["user"] for row in self.results(experiment, "inspection.jsonl")))

    def test_unsuitable_options_are_refused(self):
        for message, flags in {
            "does not use --proof-completion, --staged": ["--experiment", "itpeval", "--staged", "--proof-completion"],
            "--experiment atp does not use --helper-config": ["--experiment", "atp", "--helper-config", "helper.json"],
            "--experiment dsp does not use --proof-completion": ["--experiment", "dsp", "--proof-completion"],
            "same references as --experiment sketch": ["--experiment", "draft", "--inspect-only"],
            "the same definitions as --experiment atp": ["--experiment", "dsp", "--inspect-only"],
            "not allowed with argument --model": ["--model", "claude-sonnet-5-5", "--llm-config", "profile.json"],
            "invalid choice: 'gpt-9'": ["--model", "gpt-9"],
            "--inspect-only sends no requests": ["--inspect-only", "--batch"],
            "--batch needs an OpenAI or Claude model": [
                "--batch", "--llm-config", "eval/configs/inference/qwen_vllm.example.json"],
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

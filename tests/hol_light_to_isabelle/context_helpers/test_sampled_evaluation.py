"""Exercise the sampled runner without a lab prover or a live API account."""

import asyncio
from collections import Counter
from contextlib import asynccontextmanager
from dataclasses import replace
import os
from pathlib import Path
import tempfile
from threading import Lock
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import key, read_jsonl, repo_path, write_jsonl
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.extract_hol_light import extract_records
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.generate_sketch import _generate_async
from eval.pipeline.hol_light_to_isabelle.context_helpers.diagnostics import failure_detail
from eval.sampled_evaluation import run as runner
from eval.sampled_evaluation.failure_report import write_failure_report

NATIVE = "eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp"
WORKFLOW = "eval.pipeline.hol_light_to_isabelle.context_helpers.workflow"


class SampledEvaluationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.population = extract_records(topic="circle_average")

    def setUp(self):
        base = repo_path("eval/results")
        base.mkdir(parents=True, exist_ok=True)
        work = tempfile.TemporaryDirectory(dir=base)
        self.addCleanup(work.cleanup)
        self.work = Path(work.name)

    def test_unique_sample_is_seeded_and_reuses_its_saved_records(self):
        orderings = (self.population, list(reversed(self.population)))
        extract = Mock(side_effect=orderings)
        with patch.dict(runner.EXTRACT, {"babel-formal": extract}):
            first, sample = runner.load_sample(self.work / "first", dataset="babel-formal", count=5, seed=27)
            second, _ = runner.load_sample(self.work / "second", dataset="babel-formal", count=5, seed=27)
            resumed, _ = runner.load_sample(self.work / "first", dataset="babel-formal", count=5, seed=27)
        self.assertEqual(first, second)
        self.assertEqual(first, resumed)
        self.assertEqual(5, len({key(row) for row in first}))
        self.assertEqual(len(self.population), sample["population"])
        self.assertEqual(2, extract.call_count)

    def test_batches_async_requests_and_reports_and_resumes_failures(self):
        activity, requested = Counter(), []
        lock = Lock()
        backend = {"backend": "isabelle-native", "isabelle_version": "Isabelle2026", "backend_fingerprint": "fixture"}

        class Api:
            def __init__(self, **options):
                activity["clients"] += 1
                self.responses = SimpleNamespace(create=self.create)

            async def __aenter__(self):
                return self

            async def __aexit__(self, *error):
                activity["closed"] += 1

            async def create(self, **payload):
                activity["requests"] += 1
                number = activity["requests"]
                activity["active"] += 1
                activity["peak"] = max(activity["peak"], activity["active"])
                try:
                    await asyncio.sleep(0.01)
                    if number == 1:
                        error = RuntimeError("PRIVATE_PROVIDER_BODY")
                        error.code = "context_length_exceeded"
                        error.status_code = 400
                        raise error
                    return {"status": "completed", "output_text": "<think>PRIVATE_THINKING</think>by simp",
                            "usage": {"input_tokens": 10, "output_tokens": 2}}
                finally:
                    activity["active"] -= 1

        class Native:
            def request(self, record, sketch, *, action, **options):
                with lock:
                    activity[action] += 1
                result = {"success": True, "import_resolution": {"resolved_imports": ["Main"]}}
                if action == "search":
                    result.update(target_closed=True, isabelle_proof=sketch, step_results=[])
                return result

        def prepare(config, records, plan):
            requested.append(plan.requested_workers)
            return config, backend, lambda _: Native()

        report_dir = self.work / "eval-res"
        dataset = replace(runner.DATASETS["babel-formal"], results_dir=str(self.work))
        argv = ["run", "--dataset", "babel-formal", "--count", "4", "--seed", "8", "--sketch-concurrency", "2"]
        with patch.dict(runner.DATASETS, {"babel-formal": dataset}), patch.dict(
                runner.EXTRACT, {"babel-formal": lambda: self.population}), patch.object(
                runner, "REPORTS", report_dir), patch("sys.argv", argv), patch.dict(
                "sys.modules", {"openai": SimpleNamespace(AsyncOpenAI=Api)}), patch.dict(
                os.environ, {"OPENAI_API_KEY": "fixture"}), patch(
                WORKFLOW + ".prepare_batch", side_effect=prepare), patch(
                NATIVE + ".parallel.available_cpus", return_value=60), patch(
                NATIVE + ".parallel.available_memory_bytes", return_value=256 * 1024**3):
            self.assertEqual(0, runner.main())
            report, = report_dir.glob("*.md")
            summary = report.read_text(encoding="utf-8")
            self.assertIn("Verified **3/4 (75.0%)**", summary)
            self.assertIn("| prompt_context_overflow | 1 |", summary)
            self.assertIn(f"[Failure summary](failure/{report.name})", summary)
            failure_report = report_dir / "failure" / report.name
            text = failure_report.read_text(encoding="utf-8")
            self.assertIn("1 of 4 targets", text)
            self.assertIn("Sketch generation", text)
            self.assertIn("API prompt exceeds the configured context limit", text)
            self.assertNotIn("PRIVATE_", text)
            self.assertIn("Schedule **overlap** with a shared limit of 55 workers", summary)
            self.assertIn("Isabelle proof worker limit 55", summary)
            self.assertEqual(4, activity["requests"])
            self.assertEqual(2, activity["peak"])
            self.assertEqual(3, activity["search"])
            self.assertEqual(0, runner.main())
            with patch("sys.argv", [*argv, "--staged"]):
                self.assertEqual(0, runner.main())
            staged_report, = report_dir.glob("*-staged.md")
            self.assertIn("Schedule **staged**", staged_report.read_text(encoding="utf-8"))
        self.assertEqual([55, 55, 55], requested)
        self.assertEqual(2, activity["clients"])
        self.assertEqual(2, activity["closed"])
        self.assertEqual(5, activity["requests"])
        self.assertEqual(4, activity["search"])
        self.assertIn("Verified **4/4 (100.0%)**", report.read_text(encoding="utf-8"))
        self.assertIn("All 4 targets verified.", failure_report.read_text(encoding="utf-8"))
        self.assertNotIn("prompt_context_overflow", failure_report.read_text(encoding="utf-8"))
        self.assertTrue((report_dir / "failure" / staged_report.name).is_file())
        sketches = self.work / "context_helpers" / "sampled" / "n4-seed-8" / "expand" / "sketches.jsonl"
        self.assertEqual(5, len(read_jsonl(sketches)))
        self.assertNotIn("PRIVATE_", sketches.read_text(encoding="utf-8"))


    def test_completion_is_opt_in_and_reuses_sketches_in_both_schedules(self):
        activity = Counter()
        backend = {"backend": "isabelle-native", "isabelle_version": "Isabelle2026", "backend_fingerprint": "fixture"}

        class Native:
            def request(self, record, sketch, *, action, **options):
                activity[action] += 1
                imports = {"resolved_imports": ["Main"]}
                if action == "context":
                    return {"success": True, "import_resolution": imports}
                if action == "search":
                    failed = {"mode": "hammer", "line": "0", "source_state": "4", "success": False,
                              "command": "native Sledgehammer", "error": "native Sledgehammer timed out"}
                    result = {"success": False, "target_closed": False, "failure_category": "timeout",
                              "step_results": [failed], "error": failed["error"],
                              "prover_settings": {"goal_before_search": "P"}}
                    if options.get("capture_completion_site"):
                        result["completion_site"] = {
                            "command": "sledgehammer", "line": "3", "goals": ["True"],
                            "assumptions": ["P"], "chained_facts": [],
                            "proof_before": "proof -\n show True", "proof_after": "\nqed",
                        }
                    return result

                self_site = options.get("completion_site")
                if self_site:
                    self_test.assertEqual("using h by assumption", sketch)
                    self_test.assertEqual(["True"], self_site["goals"])
                    return {"success": False, "target_closed": False,
                            "failure_category": "sketch_step_failure", "error": "Undefined fact h"}
                self_test.assertEqual("by simp", sketch)
                return {"success": True, "target_closed": True, "isabelle_proof": sketch,
                        "step_results": [], "import_resolution": imports}

        @asynccontextmanager
        async def api(config):
            async def generate(*, system_prompt, user_prompt):
                if "EXACT COMMAND TO REPLACE" in user_prompt:
                    activity["local"] += 1
                    self.assertIn("OPEN ISABELLE SUBGOALS AT THE REPLACEMENT BOUNDARY\nTrue", user_prompt)
                    self.assertIn("NATIVE FAILURE PHASE\nhammer_timeout", user_prompt)
                    self.assertIn("GOAL REPORTED DURING NATIVE SEARCH (diagnostic)\nP", user_prompt)
                    self.assertIn("Earlier using and unfolding commands have already run", user_prompt)
                    return "<think>PRIVATE_THINKING</think>using h by assumption"
                if "LOCAL COMPLETION DIAGNOSTIC" in user_prompt:
                    activity["full"] += 1
                    self.assertIn("Undefined fact h", user_prompt)
                    self.assertIn("OPEN SUBGOALS IN THE FAILED SKETCH (diagnostic)\nTrue", user_prompt)
                    self.assertIn("FAILED SKETCH COMMAND AT LINE 3\nsledgehammer", user_prompt)
                    self.assertNotIn("EXACT COMMAND TO REPLACE", user_prompt)
                else:
                    activity["sketch"] += 1
                return "by simp"

            yield generate

        self_test = self
        report_dir = self.work / "eval-res"
        dataset = replace(runner.DATASETS["babel-formal"], results_dir=str(self.work))
        argv = ["run", "--dataset", "babel-formal", "--count", "1", "--seed", "8", "--workers", "2",
                "--sketch-concurrency", "2"]
        with patch.dict(runner.DATASETS, {"babel-formal": dataset}), patch.dict(
                runner.EXTRACT, {"babel-formal": lambda: self.population}), patch.object(
                runner, "REPORTS", report_dir), patch(
                WORKFLOW + ".prepare_batch", side_effect=lambda config, records, plan: (config, backend, lambda _: Native())), patch(
                NATIVE + ".generate_sketch.async_draft_model", api), patch(
                NATIVE + ".proof_completion.async_draft_model", api), patch(
                NATIVE + ".parallel.available_cpus", return_value=2), patch(
                NATIVE + ".parallel.available_memory_bytes", return_value=16 * 1024**3):
            with patch("sys.argv", argv):
                self.assertEqual(0, runner.main())
            self.assertEqual(0, activity["complete"])

            with patch("sys.argv", [*argv, "--proof-completion"]):
                self.assertEqual(0, runner.main())
                self.assertEqual(0, runner.main())  # cached checked completion
            self.assertEqual(1, activity["sketch"])
            self.assertEqual(2, activity["complete"])

            with patch("sys.argv", [*argv, "--proof-completion", "--staged", "--no-resume"]):
                self.assertEqual(0, runner.main())

        output = self.work / "context_helpers" / "sampled" / "n1-seed-8" / "expand"
        baseline, = read_jsonl(output / "verified.jsonl")
        result, = read_jsonl(output / "proof-completion" / "verified.jsonl")
        self.assertFalse(baseline["verified"])
        self.assertTrue(result["verified"])
        self.assertTrue(result["native_search"]["target_closed"])
        self.assertNotIn("failed_obligation", result)
        self.assertNotIn("PRIVATE_THINKING", str(result))
        self.assertEqual("hammer_timeout", result["proof_completion"]["trigger"])
        self.assertEqual("3", result["proof_completion"]["initial_failure"]["sketch_line"])
        self.assertEqual(["failed", "verified"],
                         [row["status"] for row in result["proof_completion"]["attempts"]])
        self.assertEqual(2, activity["sketch"])
        self.assertEqual(2, activity["local"])
        self.assertEqual(2, activity["full"])
        reports = list(report_dir.glob("*-proof-completion.md"))
        self.assertEqual(2, len(reports))
        for report in reports:
            contents = report.read_text(encoding="utf-8")
            self.assertIn("Verified by native search **0/1**", contents)
            self.assertIn("LLM completion verified **1/1**", contents)

    def test_failure_report_preserves_context_api_and_proof_diagnostics(self):
        output = self.work / "expand"
        report = self.work / "failure" / "test.md"
        import_error = 'worker returned no result\n*** Cannot load theory file "/lab/private/Angles.thy"'
        context_rows = [
            {"target": ["babel-formal", 1, "angles", name], "status": "failed",
             "failure_category": "import_error", "error": import_error}
            for name in ("first", "second")
        ]
        write_jsonl(output / "inspection.jsonl", context_rows)
        write_failure_report(report, output=output, total=3, outcomes=(), inspect_only=True)
        inspection = report.read_text(encoding="utf-8")
        self.assertIn("2 of 3 targets", inspection)
        self.assertIn("Context preparation", inspection)
        self.assertEqual(1, inspection.count('Cannot load theory file "Angles.thy"'))
        self.assertIn("angles/first", inspection)
        self.assertIn("angles/second", inspection)
        self.assertNotIn("/lab/private", inspection)

        obligation = {"mode": "hammer", "line": "0", "preceding_line": "31", "error": "timeout in ML"}
        timeout = {"failure_category": "timeout", "failed_phase": "hammer", "verified": False,
                   "native_search": {"error": "native Sledgehammer timed out"},
                   "target": ["babel-formal", 1, "angles", "proof"]}
        quota = {"failure_category": "sketch_error", "verified": False,
                 "target": ["babel-formal", 1, "angles", "draft"],
                 "sketch_error": "InferenceError: API request failed",
                 "sketch_response": {"status_code": 429}}
        timeout["failure_detail"] = failure_detail(timeout, {}, obligation)
        quota["failure_detail"] = failure_detail(quota, {}, {})
        write_failure_report(report, output=output, total=2, outcomes=[timeout, quota])
        verification = report.read_text(encoding="utf-8")
        self.assertIn("Sledgehammer timed out", verification)
        self.assertIn("after sketch line 31", verification)
        self.assertIn("HTTP 429 (rate limit or quota)", verification)
        self.assertNotIn("Angles.thy", verification)


class OverlapSchedulingTests(unittest.IsolatedAsyncioTestCase):
    async def test_proof_starts_with_requests_in_flight_and_shares_the_worker_limit(self):
        state = Counter()
        checkpoints, verified = set(), set()
        proof_started = asyncio.Event()

        def track():
            state["peak_combined"] = max(state["peak_combined"], state["api"] + state["proof"])

        @asynccontextmanager
        async def client(config):
            async def generate(*, system_prompt, user_prompt):
                state["api"] += 1
                track()
                try:
                    if user_prompt == "0":
                        await asyncio.sleep(0)
                    else:
                        await asyncio.wait_for(proof_started.wait(), timeout=1)
                    return "by simp"
                finally:
                    state["api"] -= 1

            yield generate

        async def verify(record):
            number = record["number"]
            self.assertIn(number, checkpoints)
            state["proof"] += 1
            state["overlapped"] += state["api"] > 0
            track()
            proof_started.set()
            try:
                await asyncio.sleep(0.01)
                verified.add(number)
            finally:
                state["proof"] -= 1

        jobs = (({"number": i}, SimpleNamespace(system_prompt="system", user_prompt=str(i))) for i in range(8))
        with patch(NATIVE + ".generate_sketch.async_draft_model", client):
            await _generate_async(iter(jobs), None, 3, lambda row: checkpoints.add(row["number"]), False,
                                  worker_limit=3, on_sketch_ready=verify)
        self.assertEqual(set(range(8)), verified)
        self.assertGreater(state["overlapped"], 0)
        self.assertEqual(3, state["peak_combined"])

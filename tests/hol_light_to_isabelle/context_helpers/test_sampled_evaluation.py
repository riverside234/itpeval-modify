"""Exercise the sampled runner without a lab prover or a live API account."""

import asyncio
from collections import Counter
from contextlib import asynccontextmanager
from dataclasses import replace
import json
import os
import random
from pathlib import Path
import tempfile
from threading import Lock
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import key, read_jsonl, repo_path, write_jsonl
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.extract_hol_light import extract_records
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.generate_sketch import _generate_async
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.input_contract import proof_completion_summary
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search import NativeFailure
from eval.pipeline.hol_light_to_isabelle.context_helpers.diagnostics import diagnostic_excerpt, failure_detail
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp import completion_config
from eval.pipeline.hol_light_to_isabelle.context_helpers import datasets
from eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.extract_hol_light import extract_records as extract_hundred
from eval.sampled_evaluation import run as runner
from inference.fixtures import fake_vllm
from eval.sampled_evaluation.failure_report import write_failure_report
from eval.sampled_evaluation.summary_report import _completion, _targets, write_report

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
        orderings = (self.population, list(reversed(self.population)), self.population)
        extract = Mock(side_effect=orderings)
        with patch.dict(runner.EXTRACT, {"babel-formal": extract}):
            first, sample = runner.load_sample(self.work / "first", dataset="babel-formal", count=5, seed=27)
            second, _ = runner.load_sample(self.work / "second", dataset="babel-formal", count=5, seed=27)
            resumed, _ = runner.load_sample(self.work / "first", dataset="babel-formal", count=5, seed=27)
        self.assertEqual(first, second)
        self.assertEqual(first, resumed)
        self.assertEqual(5, len({key(row) for row in first}))
        self.assertEqual(len(self.population), sample["population"])
        self.assertNotIn("excluded", sample)
        self.assertEqual(3, extract.call_count)

    def test_saved_sample_keeps_its_targets_and_follows_the_current_extraction(self):
        run = self.work / "n5-seed-27"
        extract = Mock(return_value=self.population)
        with patch.dict(runner.EXTRACT, {"babel-formal": extract}):
            first, sample = runner.load_sample(run, dataset="babel-formal", count=5, seed=27)
            manifest = (run / "sample.json").read_bytes()
            runner.load_sample(run, dataset="babel-formal", count=5, seed=27)
            self.assertEqual(manifest, (run / "sample.json").read_bytes())
            extract.return_value = [{**row, "hol_light_reference_context": "(* repaired *)"} for row in self.population]
            second, updated = runner.load_sample(run, dataset="babel-formal", count=5, seed=27)
            self.assertEqual(list(map(key, first)), list(map(key, second)))
            self.assertEqual({"(* repaired *)"}, {row["hol_light_reference_context"] for row in second})
            self.assertEqual(second, read_jsonl(run / "records.jsonl"))
            self.assertEqual(updated, json.loads((run / "sample.json").read_text(encoding="utf-8")))
            self.assertEqual({**sample, "records_sha256": None}, {**updated, "records_sha256": None})
            extract.return_value = [row for row in self.population if key(row) != key(first[0])]
            with self.assertRaisesRegex(ValueError, "1 targets that are no longer extracted .*another --seed"):
                runner.load_sample(run, dataset="babel-formal", count=5, seed=27)
            # A cohort from another population cannot be a prefix, and must not stop a new sample.
            larger, info = runner.load_sample(self.work / "n6-seed-27", dataset="babel-formal", count=6, seed=27)
            self.assertEqual(6, len(larger))
            self.assertIsNone(info["parent_sample"])

    def test_targets_of_loaded_theories_are_left_out_and_the_limit_is_explained(self):
        # Set belongs to Main. The dataset's Ramsey theory imports the library theory of the same name.
        topics = "052_the_number_of_subsets_of_a_set", "030_the_ballot_problem", "031_ramsey_s_theorem"
        population = [row for topic in topics for row in extract_hundred(topic=topic)]
        options = {"dataset": "hundred-theorems", "seed": 1}
        with patch.dict(runner.EXTRACT, {"hundred-theorems": lambda: population}):
            records, sample = runner.load_sample(self.work / "n4", count=4, **options)
            self.assertEqual({topics[1]}, {row["topic"] for row in records})
            self.assertEqual(4, sample["population"])
            self.assertEqual({"Ramsey": 1, "Set": 24}, sample["excluded"])
            with self.assertRaisesRegex(ValueError, r"requested 5 .* has 4\. .*25 pairs .*its proofs \(Ramsey, Set\)"):
                runner.load_sample(self.work / "n5", count=5, **options)
            # An older cohort that already contains such targets stays valid.
            legacy = self.work / "n2"
            write_jsonl(legacy / "records.jsonl", population[:2])
            (legacy / "sample.json").write_text(json.dumps({
                "version": 1, "count": 2, "population": len(population),
                "records_sha256": runner.fingerprint(population[:2]), **options}), encoding="utf-8")
            self.assertEqual(population[:2], runner.load_sample(legacy, count=2, **options)[0])

    def test_very_long_theorems_are_left_out_and_a_seed_keeps_its_other_theorems(self):
        options = {"dataset": "babel-formal", "seed": 27}
        total = len(self.population)
        with patch.dict(runner.EXTRACT, {"babel-formal": lambda: self.population}):
            before, _ = runner.load_sample(self.work / "n6-seed-27", count=6, **options)
            runner.load_sample(self.work / "n2-seed-27", count=2, **options)
            long = key(before[3])
            with patch.object(runner, "TOO_LONG", {long[2:]}):
                for folder, parent in ((self.work, "n2-seed-27"), (self.work / "empty", None)):
                    records, sample = runner.load_sample(folder / "n5-seed-27", count=5, **options)
                    self.assertEqual([row for row in before if key(row) != long], records)
                    self.assertEqual((total - 1, [long[3]], parent),
                                     (sample["population"], sample["too_long"], sample["parent_sample"]))
                with self.assertRaisesRegex(ValueError, "1 targets that are no longer extracted or sampled"):
                    runner.load_sample(self.work / "n6-seed-27", count=6, **options)
                with self.assertRaisesRegex(ValueError, f"has {total - 1}. .*{long[3]} are too long"):
                    runner.load_sample(self.work / "all", count=total, **options)
        report = self.work / "report.md"
        write_report(report, sample=sample, sample_id="id", arm="expand", output=self.work, duration=1.0,
                     workers=1, concurrency=1, error="Stopped")
        self.assertIn(f"It also leaves out `{long[3]}`", report.read_text(encoding="utf-8"))

    def test_the_very_long_theorems_exist_in_the_dataset(self):
        found = {key(row)[2:] for topic in {topic for topic, _ in runner.TOO_LONG} for row in extract_hundred(topic=topic)}
        self.assertEqual(3, len(runner.TOO_LONG & found))

    def test_setup_failure_stops_before_any_request_and_keeps_an_earlier_report(self):
        log = "itpeval/.runs/isabelle2026-native/infrastructure/fixture/build.log"
        failure = NativeFailure(
            "capability_error", "native infrastructure failed to compile (exit status 1); /lab/build.log\n"
            'DSP_Native FAILED (see also "isabelle build_log -H Error DSP_Native")\n'
            '*** ML error (line 507 of "/lab/private/dsp_native.ML"):\n'
            "*** Handler catches all exceptions.\n*** At command \"ML_file\" (line 11 of \"/lab/private/DSP_Native.thy\")",
            details={"build_log_path": str(repo_path(log))})
        report_dir = self.work / "eval-res"
        dataset = replace(runner.DATASETS["babel-formal"], results_dir=str(self.work))
        with patch.dict(runner.DATASETS, {"babel-formal": dataset}), patch.dict(
                runner.EXTRACT, {"babel-formal": lambda: self.population}), patch.object(
                runner, "REPORTS", report_dir), patch(
                WORKFLOW + ".prepare_batch", side_effect=failure), patch(
                NATIVE + ".generate_sketch.async_draft_model", side_effect=AssertionError("unexpected request")), patch(
                "sys.argv", ["run", "--dataset", "babel-formal", "--count", "2", "--seed", "3", "--workers", "1"]):
            self.assertEqual(1, runner.main())
            report, = report_dir.glob("*.md")
            for path in (report, report_dir / "failure" / report.name):
                text = path.read_text(encoding="utf-8")
                self.assertIn("**Run stopped.** SetupFailure", text)
                self.assertIn('ML error (line 507 of "dsp_native.ML"). Handler catches all exceptions', text)
                self.assertIn(log, text)
                self.assertNotIn("/lab/private", text)
            report.write_text("completed earlier", encoding="utf-8")
            self.assertEqual(1, runner.main())
            self.assertEqual("completed earlier", report.read_text(encoding="utf-8"))
            self.assertTrue(report.with_name(report.stem + "-stopped.md").is_file())
        self.assertFalse(list(self.work.rglob("sketches.jsonl")))

    def test_legacy_sample_extends_without_new_work_on_finished_targets(self):
        population = extract_records()[:60]
        dataset = replace(runner.DATASETS["babel-formal"], results_dir=str(self.work))
        root = self.work / "context_helpers" / "sampled"
        previous = root / "n2-seed-42"
        indexed = {key(row): row for row in population}
        legacy = [indexed[item] for item in random.Random(42).sample(sorted(indexed), 2)]
        write_jsonl(previous / "records.jsonl", legacy)
        (previous / "sample.json").write_text(json.dumps({
            "version": 1, "dataset": "babel-formal", "seed": 42, "count": 2,
            "population": len(population), "records_sha256": runner.fingerprint(legacy),
        }), encoding="utf-8")
        counts = Counter()
        backend = {"backend": "isabelle-native", "isabelle_version": "Isabelle2026",
                   "backend_fingerprint": "fixture", "itpeval_commit": "original"}

        class Native:
            def request(self, record, sketch, *, action, **options):
                counts[action] += 1
                if action == "context":
                    return {"success": True, "import_resolution": {"resolved_imports": ["Main"]}}
                if key(record) == key(legacy[0]):
                    return {"success": False, "failure_category": "timeout", "error": "Hammer timed out",
                            "step_results": [{"mode": "hammer", "success": False, "line": "1"}]}
                return {"success": True, "target_closed": True, "isabelle_proof": sketch, "step_results": []}

        @asynccontextmanager
        async def api(config):
            async def ask(**kwargs):
                counts["sketch"] += 1
                return "by simp"
            yield ask

        def invoke(count, *flags):
            with patch("sys.argv", ["run", "--dataset", "babel-formal", "--count", str(count),
                                    "--seed", "42", "--workers", "1", *flags]):
                self.assertEqual(0, runner.main())

        def sync(**kwargs):
            counts["sketch"] += 1
            return "by simp"

        with patch.dict(runner.DATASETS, {"babel-formal": dataset}), patch.dict(
                runner.EXTRACT, {"babel-formal": lambda: population}), patch.object(
                runner, "REPORTS", self.work / "eval-res"), patch(
                WORKFLOW + ".prepare_batch", side_effect=lambda cfg, records, plan: (cfg, backend, lambda _: Native())), patch(
                NATIVE + ".generate_sketch.async_draft_model", api), patch(
                NATIVE + ".generate_sketch.call_draft_model", sync):
            invoke(2)
            self.assertEqual({"context": 2, "sketch": 2, "search": 2}, dict(counts))
            snapshot = {file: file.read_bytes() for file in previous.rglob("*.jsonl")}
            backend["itpeval_commit"] = "report-only"
            counts.clear()
            invoke(50, "--staged")
            enlarged = root / "n50-seed-42"
            self.assertEqual(legacy, read_jsonl(enlarged / "records.jsonl")[:2])
            self.assertEqual({"context": 48, "sketch": 48, "search": 48}, dict(counts))
            rows = read_jsonl(enlarged / "expand" / "outcomes.jsonl")
            self.assertEqual(50, len(rows))
            self.assertFalse(rows[0]["verified"])
            self.assertEqual(2, sum("proof_reused_from" in row for row in rows))
            self.assertTrue(all(file.read_bytes() == data for file, data in snapshot.items()))
            counts.clear()
            with patch.dict(datasets.BY_SOURCE, {"babel-formal": replace(dataset, prompt_version="changed")}):
                invoke(3)
            self.assertEqual(3, counts["sketch"])
            self.assertEqual(3, counts["search"])

    def test_generated_validation_errors_stay_fixed_when_growing_the_sample(self):
        calls = Counter()
        backend = {"backend": "isabelle-native", "isabelle_version": "Isabelle2026", "backend_fingerprint": "fixture"}

        class Native:
            def request(self, record, sketch, *, action, **options):
                calls[action] += 1
                return {"success": True, "import_resolution": {"resolved_imports": ["Main"]}}

        def invalid(**kwargs):
            calls["sketch"] += 1
            return "by sorry"

        dataset = replace(runner.DATASETS["babel-formal"], results_dir=str(self.work))
        args = ["run", "--dataset", "babel-formal", "--seed", "17", "--workers", "1", "--staged"]
        with patch.dict(runner.DATASETS, {"babel-formal": dataset}), patch.dict(
                runner.EXTRACT, {"babel-formal": lambda: self.population}), patch.object(
                runner, "REPORTS", self.work / "eval-res"), patch(
                WORKFLOW + ".prepare_batch", side_effect=lambda cfg, records, plan: (cfg, backend, lambda _: Native())), patch(
                NATIVE + ".generate_sketch.call_draft_model", side_effect=invalid):
            for count in (1, 2):
                with patch("sys.argv", [*args, "--count", str(count)]):
                    self.assertEqual(0, runner.main())
            self.assertEqual(2, calls["sketch"])
            self.assertFalse(calls["search"])
            report = next((self.work / "eval-res" / "failure").glob("*n2-*.md"))
            self.assertIn("Sketch refused by the safety guard", report.read_text(encoding="utf-8"))

    def test_result_folders_are_named_after_the_prover(self):
        name = completion_config.prover_name
        self.assertEqual("muse-glimmer-xhigh", name())
        for prover, profile in completion_config.PROVERS.items():
            self.assertEqual(prover, name(profile))
            self.assertEqual(prover, name(repo_path(profile)))
        copy = self.work / "own.json"
        copy.write_bytes(repo_path(completion_config.DEFAULT_PROFILE).read_bytes())
        self.assertRegex(name(copy), "^[0-9a-f]{10}$")

    def test_default_completion_uses_local_muse_glimmer_and_never_rewrites_baseline(self):
        activity = Counter()
        backend = {"backend": "isabelle-native", "isabelle_version": "Isabelle2026", "backend_fingerprint": "fixture"}

        class Native:
            def request(self, record, sketch, *, action, **options):
                activity[action] += 1
                if action == "context":
                    return {"success": True, "import_resolution": {"resolved_imports": ["Main"]}}
                if action == "search":
                    return {"success": False, "failure_category": "timeout", "error": "Sledgehammer timed out",
                            "step_results": [{"mode": "hammer", "success": False, "line": "1"}]}
                return {"success": True, "target_closed": True, "step_results": [], "isabelle_proof": sketch}

        @asynccontextmanager
        async def api(config):
            self.assertEqual("api", config.backend)
            async def ask(**kwargs):
                activity["sketch"] += 1
                return "by simp"
            yield ask

        report_dir = self.work / "eval-res"
        dataset = replace(runner.DATASETS["babel-formal"], results_dir=str(self.work))
        args = ["run", "--dataset", "babel-formal", "--count", "2", "--seed", "12", "--workers", "1"]
        with patch.dict(runner.DATASETS, {"babel-formal": dataset}), patch.dict(
                runner.EXTRACT, {"babel-formal": lambda: self.population}), patch.object(
                runner, "REPORTS", report_dir), patch(
                WORKFLOW + ".prepare_batch", side_effect=lambda cfg, records, plan: (cfg, backend, lambda _: Native())), patch(
                NATIVE + ".generate_sketch.async_draft_model", api), patch(
                NATIVE + ".proof_completion.async_draft_model", side_effect=AssertionError("unexpected completion API")), fake_vllm(self.work) as state:
            with patch("sys.argv", args):
                self.assertEqual(0, runner.main())
            base = self.work / "context_helpers" / "sampled" / "n2-seed-12" / "expand"
            snapshot = {file: file.read_bytes() for folder in (report_dir, base)
                        for file in folder.rglob("*") if file.is_file()}
            profile = json.loads(repo_path(completion_config.DEFAULT_PROFILE).read_text(encoding="utf-8"))
            profile.update(server_manifest=str(state["manifest_path"]), base_url=state["profile"]["base_url"])
            state["manifest"].update({k: profile[k] for k in ("model", "model_revision", "tokenizer_revision")})
            state["manifest"]["settings"].update(reasoning_parser="muse_glimmer", max_num_seqs=4)
            state["model"] = profile["model"]
            state["content"] = "<think>PRIVATE_REASONING</think>by simp"
            state["manifest_path"].write_text(json.dumps(state["manifest"]), encoding="utf-8")
            state["profile_path"].write_text(json.dumps(profile), encoding="utf-8")
            local = str(state["profile_path"])
            for patcher in (patch.object(completion_config, "DEFAULT_PROFILE", local),
                            patch.dict(completion_config.PROVERS, {"muse-glimmer-xhigh": local})):
                patcher.start()
                self.addCleanup(patcher.stop)
            with patch("sys.argv", [*args, "--proof-completion"]):
                self.assertEqual(0, runner.main())
                report, = report_dir.glob("*-proof-completion-muse-glimmer-xhigh.md")
                text = report.read_text(encoding="utf-8")
                self.assertIn("GuilhermeCBR/Muse-Glimmer-1.5-30B-W8", text)
                self.assertIn("xhigh", text)
                self.assertIn("84", text)
                self.assertIn("48", text)
                self.assertIn("2 identical Sketches", text)
                self.assertEqual(0, runner.main())
                self.assertNotIn("| Completion | 2 |", report.read_text(encoding="utf-8"))
            self.assertTrue(all(file.read_bytes() == data for file, data in snapshot.items()))
            self.assertEqual(2, activity["sketch"])
            self.assertEqual(2, activity["complete"])
            chats = [payload for path, payload in state["calls"] if path == "/v1/chat/completions"]
            self.assertEqual(2, len(chats))
            for payload in chats:
                self.assertEqual({"reasoning_effort": "xhigh"}, payload["chat_template_kwargs"])
                self.assertEqual("GuilhermeCBR/Muse-Glimmer-1.5-30B-W8", payload["model"])
            results = read_jsonl(base / "proof-completion-muse-glimmer-xhigh" / "verified.jsonl")
            self.assertNotIn("PRIVATE_REASONING", str(results))
            self.assertTrue(all(row["verified"] for row in results))

            def batched(jobs, config, *, finish, **options):
                for identity, _ in jobs:
                    activity["sketch"] += 1
                    finish(identity, "by simp", None, None)

            # The batch holds the Sketch requests only. Completion still asks the local model.
            with patch("sys.argv", [*args, "--count", "3", "--proof-completion", "--batch"]), patch(
                    NATIVE + ".generate_sketch.call_batched_models", batched):
                self.assertEqual(0, runner.main())
            self.assertEqual(3, activity["complete"])
            self.assertEqual(3, len([path for path, _ in state["calls"] if path == "/v1/chat/completions"]))
            self.assertEqual(3, activity["sketch"])
            # The baseline ran twice. The completion arm only added one search.
            self.assertEqual(5, activity["search"])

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
                            "usage": {"input_tokens": 10, "output_tokens": 2,
                                      "input_tokens_details": {"cached_tokens": 4}}}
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
            self.assertIn("Files passed **0/1 (0.0%)**", summary)
            self.assertIn("| `circle_average` | 3/4 | Fail |", summary)
            self.assertIn("| prompt_context_overflow | 1 |", summary)
            self.assertIn("| Sketch | 4 | 30 | 12 | 6 | 3/4 |", summary)
            self.assertIn(f"[Failure summary](failure/{report.name})", summary)
            failure_report = report_dir / "failure" / report.name
            text = failure_report.read_text(encoding="utf-8")
            self.assertIn("1 of 4 targets", text)
            self.assertIn("Sketch generation", text)
            self.assertIn("API prompt exceeds the configured context limit", text)
            self.assertNotIn("PRIVATE_", text)
            self.assertIn("Schedule **overlap** with a shared limit of 55 workers", summary)
            self.assertIn("Isabelle proof worker limit 15", summary)  # 60 CPUs, and four provers for each worker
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
        self.assertIn("Files passed **1/1 (100.0%)**", report.read_text(encoding="utf-8"))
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
                            "local_facts": ["h1: P"], "chained_facts": [],
                            "proof_before": "proof -\n show True", "proof_after": "\nqed",
                        }
                    return result

                self_site = options.get("completion_site")
                if self_site:
                    self_test.assertEqual(["True"], self_site["goals"])
                    if sketch == "by simp":
                        return {"success": True, "target_closed": True, "step_results": [],
                                "isabelle_proof": "proof -\n show True by simp\nqed", "import_resolution": imports}
                    self_test.assertEqual("using h by assumption", sketch)
                    return {"success": False, "target_closed": False,
                            "completion_feedback": {"line": "1", "command": "using h", "goals": ["True"]},
                            "failure_category": "sketch_step_failure", "error": "Undefined fact h"}
                self_test.assertEqual("by simp", sketch)
                return {"success": True, "target_closed": True, "isabelle_proof": sketch,
                        "step_results": [], "import_resolution": imports}

        @asynccontextmanager
        async def api(config):
            async def generate(*, system_prompt, user_prompt):
                if "TASK: CORRECT THE REJECTED REPLACEMENT" in user_prompt:
                    activity["feedback_repair"] += 1
                    self.assertIn("REJECTED REPLACEMENT OF THE STEP\n~~~\nusing h by assumption", user_prompt)
                    self.assertNotIn("PRIVATE_THINKING", user_prompt)
                    self.assertIn("Undefined fact h", user_prompt)
                    # Exercise full fallback on the first run, then success on the staged run.
                    return "using h by assumption" if activity["feedback_repair"] == 1 else "by simp"
                if "TASK: REPLACE THE STEP" in user_prompt:
                    activity["local"] += 1
                    self.assertIn("GOALS OF THE STEP\n~~~\nTrue", user_prompt)
                    self.assertIn("STEP TO REPLACE (line 3 of the sketch)\n~~~\nsledgehammer", user_prompt)
                    self.assertIn("h1: P", user_prompt)
                    return "<think>PRIVATE_THINKING</think>using h by assumption"
                if "TASK: WRITE THE WHOLE PROOF" in user_prompt:
                    activity["full"] += 1
                    self.assertIn("Undefined fact h", user_prompt)
                    self.assertIn("GOALS OF THE FAILED STEP\n~~~\nTrue", user_prompt)
                    self.assertIn("FAILED STEP AND REST OF THE SKETCH (from line 3 of the sketch)\n~~~\nsledgehammer",
                                  user_prompt)
                    self.assertNotIn("STEP TO REPLACE", user_prompt)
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

            with patch("sys.argv", [*argv, "--proof-completion", "--completion-llm-config", "sketch"]):
                self.assertEqual(0, runner.main())
                self.assertEqual(0, runner.main())  # cached checked completion
            self.assertEqual(1, activity["sketch"])
            self.assertEqual(3, activity["complete"])

            def batched(jobs, config, *, finish, **options):
                (identity, prompt), = jobs
                self.assertNotIn("TASK: ", prompt.user_prompt)
                activity["sketch"] += 1
                finish(identity, "by simp", None, None)

            # With --batch, the same model answers the completion requests through the normal API.
            with patch("sys.argv", [*argv, "--proof-completion", "--completion-llm-config", "sketch", "--staged", "--batch",
                                    "--no-resume"]), patch(NATIVE + ".generate_sketch.call_batched_models", batched):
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
        self.assertEqual(["local", "feedback_repair"],
                         [a["scope"] for a in result["proof_completion"]["attempts"]])
        self.assertEqual(2, activity["feedback_repair"])
        self.assertEqual(1, activity["full"])
        reports = list(report_dir.glob("*-proof-completion.md"))
        self.assertEqual(2, len(reports))
        for report in reports:
            contents = report.read_text(encoding="utf-8")
            self.assertIn("Verified by native search **0/1**", contents)
            self.assertIn("LLM completion verified **1/1**", contents)
            closed = 1 if "staged" in report.name else 0
            self.assertIn(f"Feedback Repair closed **{closed}/1**", contents)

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
        self.assertEqual('Failed to load "X.thy". Undefined constant c', diagnostic_excerpt(
            '*** Failed to load "C:\\\\lab\\\\X.thy":\n*** Undefined constant c\n*** At command "definition"'))
        self.assertEqual("Undefined fact h", diagnostic_excerpt("NativeFailure: Undefined fact h:"))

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

    def test_reports_keep_timeouts_breakdowns_and_rejected_steps_apart(self):
        def outcome(name, trigger, *attempts):
            verified = attempts[-1][2] == "verified"
            return {"target": ["hundred-theorems", 1, "topic", name], "verified": verified,
                    "failure_category": None if verified else "sketch_step_failure",
                    "failure_detail": {"stage": "prove", "reason": "bad"},
                    "proof_completion": {"trigger": trigger, "verified": verified, "attempts": [
                        {"trigger": cause, "scope": scope, "status": status, "sketch_line": "7"}
                        for cause, scope, status in attempts]}}

        rows = [outcome("a", "hammer_timeout", ("hammer_timeout", "local", "verified")),
                outcome("b", "hammer_timeout", ("hammer_timeout", "local", "local_closed"),
                        ("rejected_step", "local", "failed")),
                outcome("c", "rejected_step", ("rejected_step", "local", "local_closed"),
                        ("target_timeout", "full", "verified")),
                outcome("d", "hammer_breakdown", ("hammer_breakdown", "local", "verified"))]
        summary = {"proof_completion": proof_completion_summary(rows), "verified": 3, "completion_timeout_s": 900,
                   "feedback_repair_enabled": True}
        text = "\n".join([*_completion(summary, rows), *_targets(rows)])
        for line in ("verified **1/2** Sketches that stopped at a timeout", "`hammer_timeout` recovered 1/2",
                     "verified **1/1** Sketches that stopped at a rejected step",
                     "verified **1/1** Sketches that stopped at a breakdown of Sledgehammer",
                     "| Breakdown of Sledgehammer | Local | 1 | 0 | 1 | 0 |",
                     "| `topic/d` | — | Pass (local after a breakdown of Sledgehammer) |",
                     "| Timeout | Local | 2 | 1 | 1 | 0 |", "| Timeout | Full | 1 | 0 | 1 | 0 |",
                     "| Rejected step | Local | 2 | 1 | 0 | 1 |", "| `topic/a` | — | Pass (local) |",
                     "| `topic/c` | — | Pass (full after a rejected step) |"):
            self.assertIn(line, text)
        self.assertNotIn("`rejected_step` recovered", text)
        self.assertNotIn("`hammer_breakdown` recovered", text)
        path = self.work / "failure" / "causes.md"
        write_failure_report(path, output=self.work, total=4, outcomes=rows)
        self.assertIn("**Local** at line 7 after `rejected_step` failed", path.read_text(encoding="utf-8"))

    def test_failure_report_names_a_breakdown_of_isabelle(self):
        path = self.work / "failure" / "breakdown.md"
        row = {"verified": False, "failure_category": "interrupt_breakdown", "failed_phase": "hammer",
               "target": ["hundred-theorems", 30, "topic", "valid_countings"],
               "native_search": {"error": "Isabelle broke off this step (Interrupt_Breakdown), for example because"}}
        obligation = {"mode": "hammer", "error": "exception Interrupt_Breakdown raised", "preceding_line": "25"}
        row["failure_detail"] = failure_detail(row, {}, obligation)
        write_failure_report(path, output=self.work, total=1, outcomes=[row])
        report = path.read_text(encoding="utf-8")
        for value in ("## Isabelle proof check (Sledgehammer) · `interrupt_breakdown` (1)",
                      "Isabelle broke off this step (Interrupt_Breakdown), for", "(after sketch line 25)"):
            self.assertIn(value, report)

    def test_failure_report_distinguishes_the_original_timeout_and_repair_diagnostics(self):
        path = self.work / "failure" / "review.md"
        row = {"verified": False, "failure_category": "timeout", "failed_phase": "reconstruction",
               "target": ["hundred-theorems", 49, "topic", "Cayley_Hamilton"],
               "failure_detail": {"reason": "No reconstruction", "stage": "prove",
                                  "timeout_kind": "reconstruction_timeout", "line": 12,
                                  "sketch_excerpt": "sledgehammer", "goal": "D 0 * A = E"},
               "proof_completion": {"trigger": "hammer_timeout", "initial_failure": {"sketch_line": 2},
                                    "attempts": [{"scope": "local", "status": "local_closed",
                                                  "sketch_line": 2, "next_sketch_line": 12},
                                                 {"scope": "feedback_repair", "status": "failed",
                                                  "stage": "isabelle", "error": "Undefined fact h"},
                                                 {"scope": "full", "status": "failed", "stage": "isabelle",
                                                  "error": "failed command: have constant\\nType unification failed"}]}}
        write_failure_report(path, output=self.work, total=1, outcomes=[row])
        report = path.read_text(encoding="utf-8")
        for value in ("sketch line 12", "hammer_timeout", "reconstruction_timeout", "advanced to line 12",
                      "Undefined fact h", "Type unification failed", "D 0 * A = E"):
            self.assertIn(value, report)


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

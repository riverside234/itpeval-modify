"""Regressions from the setup/search audit; no native or model calls."""
import re
import shutil
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import RESULTS_DIR, repo_path
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.checker import Checker
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.input_contract import normalize_proof
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search import (
    EARLIER_PARENT, NativeFailure, NativeSearch, WORKER_FILES, resolve_imports,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.preflight import control_record
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.runtime import DspConfig, NATIVE_DIR


BACKEND = {"backend": "isabelle-native", "isabelle_version": "Isabelle2026"}


class NativeAuditTests(unittest.TestCase):
    def setUp(self):
        base = repo_path(RESULTS_DIR)
        base.mkdir(parents=True, exist_ok=True)
        self.temp = tempfile.TemporaryDirectory(prefix="native-audit-", dir=base)
        self.addCleanup(self.temp.cleanup)
        self.path = Path(self.temp.name)

    def test_worker_sources_avoid_catch_all_handlers(self):
        # Isabelle/ML stops with "Handler catches all exceptions" and no target
        # can run. Use Exn.capture and Exn.reraise instead.
        catch_all = re.compile(r"\bhandle\s+(?:_|[a-z][A-Za-z_0-9']*)\s*=>")
        self.assertTrue(catch_all.search("f x handle exn => (report (); Exn.reraise exn)"))
        self.assertFalse(catch_all.search('f x handle ERROR message => NONE'))
        for path in sorted(NATIVE_DIR.rglob("*")):
            if path.suffix in {".ML", ".thy"}:
                source = re.sub(r"\(\*.*?\*\)", "", path.read_text(encoding="utf-8"), flags=re.S)
                self.assertIsNone(catch_all.search(source), path.name)

    def test_shared_session_file_is_rewritten_only_when_it_changes(self):
        native = NativeSearch(DspConfig())
        with patch("eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search.RUNTIME_DIR",
                   str(self.path)), patch.object(native, "run_build", return_value=0):
            directory, name = native.infrastructure(deadline=time.monotonic() + 10)
            root = directory / "ROOT"
            self.assertIn(name, root.read_text(encoding="utf-8"))
            written = root.stat().st_mtime_ns
            native.infrastructure(deadline=time.monotonic() + 10)
            self.assertEqual(written, root.stat().st_mtime_ns)
            root.write_text("", encoding="utf-8")  # An interrupted write must not survive.
            native.infrastructure(deadline=time.monotonic() + 10)
            self.assertIn(name, root.read_text(encoding="utf-8"))

    def parent_session(self, config=DspConfig(), sources=NATIVE_DIR):
        module = "eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search."
        native = NativeSearch(config)
        with patch(module + "NATIVE_DIR", sources), patch(module + "RUNTIME_DIR", str(self.path)), patch.object(
                native, "run_build", return_value=0):
            return native.infrastructure(deadline=time.monotonic() + 10)

    def test_a_change_to_the_worker_keeps_all_heaps(self):
        # The import heaps are built on this session, so a new name rebuilds them all.
        sources = self.path / "native"
        shutil.copytree(NATIVE_DIR, sources)
        folder, first = self.parent_session(sources=sources)
        self.assertEqual({"ROOT", "DSP_Native.thy"}, {path.name for path in folder.iterdir()})
        self.assertNotIn("ML_file", (sources / "DSP_Native.thy").read_text(encoding="utf-8"))
        for name in (*WORKER_FILES, "release_sources.json"):
            (sources / name).write_text("changed", encoding="utf-8")
        self.assertEqual(first, self.parent_session(sources=sources)[1])
        self.assertNotEqual(first, self.parent_session(DspConfig(base_session="HOL-Library"), sources)[1])
        with (sources / "DSP_Native.thy").open("a", encoding="utf-8") as stream:
            stream.write("(* changed *)\n")
        self.assertNotEqual(first, self.parent_session(sources=sources)[1])

    def test_the_worker_writes_every_name_in_full(self):
        # It is compiled after the imports of the target. FOL_Syntax of the AFP has its own "Not", for example.
        for name in WORKER_FILES:
            source = (NATIVE_DIR / name).read_text(encoding="utf-8")
            self.assertNotIn("@{", source)
            for kind, constant in re.findall(r"\\<\^(\w+)>\\<open>(.*?)\\<close>", source):
                with self.subTest(file=name, kind=kind):
                    self.assertRegex(constant, r"^\w+(\.\w+)+$")

    def test_heaps_from_before_the_worker_moved_are_reused(self):
        folder, name = self.parent_session()
        earlier = folder.parent / EARLIER_PARENT
        earlier.mkdir()
        root = (folder / "ROOT").read_text(encoding="utf-8").replace(name, "DSP_Native_" + EARLIER_PARENT)
        (earlier / "ROOT").write_text(root, encoding="utf-8")
        self.assertEqual((earlier, "DSP_Native_" + EARLIER_PARENT), self.parent_session())
        self.assertEqual(["ROOT"], [path.name for path in earlier.iterdir()])  # Its own sources stay as they are.
        self.assertNotIn(EARLIER_PARENT, self.parent_session(DspConfig(base_session="HOL-Library"))[1])

    def test_a_broken_worker_is_reported_before_the_library_build(self):
        native = NativeSearch(DspConfig())
        with patch("eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search.RUNTIME_DIR",
                   str(self.path)), patch.object(native, "run_build", return_value=1) as build:
            with self.assertRaisesRegex(NativeFailure, "native worker failed to compile") as caught:
                native.check_worker((self.path / "parent", "DSP_Native_x"), deadline=time.monotonic() + 10)
        self.assertEqual("capability_error", caught.exception.category)
        folder = build.call_args.args[0]
        self.assertEqual({"ROOT", "DSP_Worker.thy", *WORKER_FILES}, {path.name for path in folder.iterdir()})
        self.assertIn("= DSP_Native_x +", (folder / "ROOT").read_text(encoding="utf-8"))
        self.assertIn('ML_file "dsp_native.ML"', (folder / "DSP_Worker.thy").read_text(encoding="utf-8"))

    def test_submillisecond_ml_limits_cannot_silently_disable_timeouts(self):
        for name in ("step_timeout_s", "hammer_timeout_s", "preplay_timeout_s"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "0.001"):
                DspConfig(**{name: 0.000001})
            self.assertEqual(0.001, getattr(DspConfig(**{name: 0.001}), name))

    def test_quoted_qualified_and_escaped_unsafe_methods_are_rejected(self):
        for name in ('"tactic"', '"raw_tactic"', 'Pure.raw_tactic',
                     r'"Pure.ta\099tic"', '"Pure.raw_tactic"'):
            proof = 'by (' + name + r' \<open>all_tac\<close>)'
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "forbidden"):
                normalize_proof(proof)
        for name in ('quick_and_dirty', '"quick_and_dirty"', 'smt_oracle', 'SMT.smt_oracle'):
            proof = 'proof -\n supply [[' + name + ' = true]]\n show True by simp\nqed'
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "forbidden"):
                normalize_proof(proof)

    def test_safe_quoted_methods_and_mathematical_text_remain_valid(self):
        for proof in ('by "simp"', 'by ("simp" only: TrueI)',
                      'proof -\n have "Local.tactic = Local.tactic" by simp\n show True by simp\nqed',
                      'proof -\n have "tactic = tactic" by simp\n show True by simp\nqed',
                      r'proof - show \<open>True\<close> by simp qed'):
            self.assertEqual(proof, normalize_proof(proof))

    def test_unsafe_sketch_is_rejected_before_any_native_build(self):
        native = NativeSearch(DspConfig())
        proof = r'by ("tactic" \<open>all_tac\<close>)'
        with patch.object(native, "run_build") as build:
            with self.assertRaisesRegex(ValueError, "forbidden"):
                native.request(control_record("by simp"), proof, action="search", heuristics=(),
                               directory=self.path / "search", deadline=time.monotonic() + 10)
        build.assert_not_called()
        fake = Mock()
        result = Checker(DspConfig(), native_factory=lambda _: fake, results_dir=str(self.path)).check(
            control_record(proof), backend_metadata=BACKEND)
        self.assertEqual("rejected_proof", result["failure_category"])
        fake.request.assert_not_called()

    def test_target_import_cannot_hide_behind_a_theory_file_suffix(self):
        for target in ('V2Control', 'V2Control.thy', 'Session.V2Control', 'Session.V2Control.thy'):
            with self.subTest(target=target), self.assertRaisesRegex(NativeFailure, "selected target theory"):
                resolve_imports('theory V2Control imports "' + target + '" begin',
                                DspConfig(), theory_name="V2Control")

    def test_timeout_diagnostics_retain_the_failed_phase_and_log(self):
        factory = Mock()
        factory.return_value.process.returncode = -9
        def timeout():
            (self.path / "build.log").write_text("Running DSP_Job\nlast operation\n", encoding="utf-8")
            raise TimeoutError("worker startup deadline exceeded")
        factory.return_value.run.side_effect = timeout
        native = NativeSearch(DspConfig(), process_factory=factory)
        with patch.object(DspConfig, "environment", return_value={}):
            with self.assertRaises(NativeFailure) as caught:
                native.run_build(self.path, "DSP_Job", timeout_s=2, deadline=time.monotonic() + 2)
        error = caught.exception
        self.assertEqual("timeout", error.category)
        self.assertEqual(-9, error.details["build_returncode"])
        self.assertEqual(str(self.path / "build.log"), error.details["build_log_path"])
        self.assertIn("last operation", str(error))
        self.assertTrue((self.path / "command.json").is_file())

    def test_failed_recheck_cannot_retain_an_old_native_success(self):
        row = {**control_record("by simp"), "isabelle_proof": "by simp",
               "native_search": {"success": True}, "native_replay": {"success": True},
               "prover_settings": {"native_outcome": "some"}, "workdir": "old-job",
               "replay_theory_path": "old.thy", "replay_log_path": "old.log",
               "build_log_path": "old-build.log", "verify_fingerprint": "old-identity"}
        fake = Mock()
        fake.request.side_effect = TimeoutError("fresh native search timed out")
        result = Checker(DspConfig(), native_factory=lambda _: fake, results_dir=str(self.path)).check(
            row, backend_metadata=BACKEND)
        self.assertFalse(result["verified"])
        self.assertEqual("timeout", result["failure_category"])
        for name in ("native_search", "native_replay", "prover_settings", "replay_theory_path",
                     "replay_log_path", "build_log_path", "verify_fingerprint"):
            self.assertNotIn(name, result, name)
        self.assertNotEqual("old-job", result["workdir"])

    def test_context_contamination_cannot_count_as_native_completion(self):
        fake = Mock()
        fake.request.return_value = {"success": False, "target_closed": False,
            "failure_category": "context_error", "step_results": [],
            "error": "target or later fact leaked into the input context"}
        row = {**control_record("by simp"), "isabelle_proof": "by simp"}
        result = Checker(DspConfig(), native_factory=lambda _: fake, results_dir=str(self.path)).check(
            row, backend_metadata=BACKEND)
        self.assertFalse(result["verified"])
        self.assertEqual("context_error", result["failure_category"])
        self.assertEqual("search", fake.request.call_args.kwargs["action"])
        fake.replay.assert_not_called()


if __name__ == "__main__":
    unittest.main()

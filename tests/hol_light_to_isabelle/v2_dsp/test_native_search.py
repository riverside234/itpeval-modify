"""Protocol/driver tests never claim to validate Isabelle mathematics."""
import importlib.resources
import json
import tempfile
import time
import unittest
import xml.etree.ElementTree as ET
from pathlib import Path
from unittest.mock import Mock, patch

from eval.pipeline.hol_light_to_isabelle.common import RESULTS_DIR, repo_path
from eval.pipeline.hol_light_to_isabelle.v2_dsp.native_search import (
    NativeFailure, NativeSearch, RESULT_VERSION, WORKER_FILES, imports_of, read_result,
)
from eval.pipeline.hol_light_to_isabelle.v2_dsp.preflight import control_record
from eval.pipeline.hol_light_to_isabelle.v2_dsp.runtime import DspConfig, NATIVE_DIR


class NativeSearchTests(unittest.TestCase):
    def setUp(self):
        base = repo_path(RESULTS_DIR)
        base.mkdir(parents=True, exist_ok=True)
        self.temp = tempfile.TemporaryDirectory(prefix="native-protocol-", dir=base)
        self.addCleanup(self.temp.cleanup)
        self.path = Path(self.temp.name)
        self.request = {"request_id": "owned", "input_sha256": "a" * 64, "action": "search"}

    def result(self, **attrs):
        root = ET.Element("dsp_result", schema=RESULT_VERSION, success="true", target_closed="true", **self.request)
        for name, value in attrs.items():
            root.set(name, value)
        for name in ("proof", "category", "error", "attempts", "settings"):
            ET.SubElement(root, name).text = "by simp" if name == "proof" else ""
        path = self.path / "result.xml"
        ET.ElementTree(root).write(path, encoding="utf-8")
        return path

    def test_result_requires_matching_request_hash_and_successful_process(self):
        path = self.result()
        self.assertTrue(read_result(path, self.request, returncode=0)["success"])
        self.assertFalse(read_result(path, self.request, returncode=1)["success"])
        for attrs in ({"request_id": "stale"}, {"input_sha256": "bad"}, {"schema": "old"},
                      {"action": "context"}, {"target_closed": "false"}, {"success": "maybe"}):
            with self.subTest(attrs=attrs), self.assertRaises(NativeFailure):
                read_result(self.result(**attrs), self.request, returncode=0)

    def test_zero_exit_without_result_or_with_partial_result_never_passes(self):
        path = self.path / "missing.xml"
        with self.assertRaises(NativeFailure):
            read_result(path, self.request, returncode=0)
        path.write_text("<dsp_result", encoding="utf-8")
        with self.assertRaises(NativeFailure):
            read_result(path, self.request, returncode=0)

    def test_duplicate_or_missing_fields_are_rejected(self):
        path = self.result()
        root = ET.parse(path).getroot()
        ET.SubElement(root, "proof").text = "sorry"
        ET.ElementTree(root).write(path)
        with self.assertRaises(NativeFailure):
            read_result(path, self.request, returncode=0)

    def test_result_proof_cannot_contain_a_search_placeholder(self):
        path = self.result()
        root = ET.parse(path).getroot()
        root.find("proof").text = "by sledgehammer"
        ET.ElementTree(root).write(path)
        with self.assertRaises(ValueError):
            read_result(path, self.request, returncode=0)

    def test_failed_hammer_retains_native_diagnostics_even_with_zero_process_exit(self):
        path = self.result(success="false", target_closed="false")
        root = ET.parse(path).getroot()
        root.find("proof").text = ""
        root.find("category").text = "missing_reconstruction"
        root.find("error").text = "native Sledgehammer returned no usable reconstruction"
        diagnostics = {
            "resolved_provers": "e vampire", "native_outcome": "some",
            "preplay_count": "1", "preplayed_count": "0", "candidate_count": "0",
            "reconstruction_source": "preplayed", "native_messages": "Native preplay failed.",
        }
        for name, value in diagnostics.items():
            ET.SubElement(root.find("settings"), "param", name=name).text = value
        ET.ElementTree(root).write(path, encoding="utf-8")
        result = read_result(path, self.request, returncode=0)
        self.assertFalse(result["success"])
        self.assertEqual("missing_reconstruction", result["failure_category"])
        self.assertEqual(diagnostics, result["prover_settings"])

    def test_driver_loads_only_imports_and_passes_preceding_context(self):
        config = DspConfig()
        native = NativeSearch(config)
        record = control_record("by simp")
        directory = self.path / "search"
        def build(folder, session, **options):
            request_xml = ET.parse(folder / "request.xml").getroot()
            self.assertEqual(folder / ("ready-" + request_xml.get("request_id")), options["ready_path"])
            self.assertIn('File.write (Path.explode "' + options["ready_path"].name + '")',
                          (folder / "DSP_Driver.thy").read_text())
            attrs = {k: request_xml.get(k) for k in ("request_id", "input_sha256", "action")}
            root = ET.Element("dsp_result", schema=RESULT_VERSION, success="true", target_closed="true", **attrs)
            for name in ("proof", "category", "error", "attempts", "settings"):
                ET.SubElement(root, name).text = "by simp" if name == "proof" else ""
            ET.ElementTree(root).write(folder / "result.xml", encoding="utf-8")
            return 0
        with patch.object(native, "infrastructure", return_value=(self.path, "DSP_Infrastructure")), patch.object(
                native, "encode_symbols", side_effect=lambda text: text), patch.object(native, "run_build", side_effect=build):
            result = native.request(record, "by simp", directory=directory, action="search", heuristics=(),
                                    deadline=time.monotonic() + 30)
        self.assertTrue(result["success"])
        driver = (directory / "DSP_Driver.thy").read_text()
        self.assertIn('imports DSP_Native "Main"', driver)
        self.assertNotIn('imports V2Control', driver)
        for name in WORKER_FILES:  # The parent heap holds no worker.
            self.assertLess(driver.index(f'ML_file "{name}"'), driver.index("File.write"))
            self.assertEqual((NATIVE_DIR / name).read_bytes(), (directory / name).read_bytes())
        request = json.loads((directory / "input.json").read_text())
        self.assertNotIn("v2_control", request["prefix"])
        self.assertNotIn("sorry", request["prefix"])
        self.assertEqual(["v2_control"], request["forbidden_names"])
        self.assertEqual("60", request["reconstruction_timeout_s"])
        self.assertTrue((directory / "line_mapping.json").is_file())

    def test_completion_request_keeps_oracle_and_uses_the_exact_native_segments(self):
        record = control_record("by simp")
        native = NativeSearch(DspConfig(reconstruction_timeout_s=None))
        directory = self.path / "completion"
        before = 'proof -' + "\n" + ' have h: "True" by simp' + "\n" + ' show "True"' + "\n"
        after = "\nqed"
        site = {"proof_before": before, "proof_after": after}
        with patch.object(native, "infrastructure", return_value=(self.path, "Prepared")), patch.object(
                native, "run_build", return_value=0), patch.object(native, "encode_symbols", side_effect=lambda text: text), patch(
                "eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search.read_result", return_value={"success": True}):
            native.request(record, "using h by assumption", action="complete", heuristics=(),
                           directory=directory, deadline=time.monotonic() + 30, capture_completion_site=True,
                           completion_site={**site, "line": "4", "command": "sledgehammer"})
        request = json.loads((directory / "input.json").read_text(encoding="utf-8"))
        self.assertEqual(record["isabelle_statement"], request["statement"])
        self.assertEqual(record["isabelle_proof_prefix"], request["proof_prefix"])
        self.assertEqual(before, request["completion_prefix"])
        self.assertEqual(after, request["completion_suffix"])
        self.assertEqual("true", request["capture_completion_site"])
        self.assertEqual("3", request["suffix_line_offset"])
        self.assertNotIn("completion_own_proof", request)
        # The Sketch's own proof of a rejected claim comes first in the rest. The worker keeps or drops it.
        with patch.object(native, "infrastructure", return_value=(self.path, "Prepared")), patch.object(
                native, "run_build", return_value=0), patch.object(native, "encode_symbols", side_effect=lambda text: text), patch(
                "eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search.read_result", return_value={"success": True}):
            native.request(record, "have h: P", action="complete", heuristics=(), directory=self.path / "claim",
                           deadline=time.monotonic() + 30, capture_completion_site=True,
                           completion_site={**site, "line": "4", "command": "have h:\n 0", "own_proof": "\n by simp"})
        request = json.loads((self.path / "claim" / "input.json").read_text(encoding="utf-8"))
        self.assertEqual(("\n by simp" + after, "\n by simp", "4"), tuple(request[name] for name in (
            "completion_suffix", "completion_own_proof", "suffix_line_offset")))
        with self.assertRaises(ValueError):
            native.request(record, "by simp", action="complete", heuristics=(), directory=directory,
                           deadline=time.monotonic() + 30, capture_completion_site=True)
        self.assertIsNone(request["reconstruction_timeout_s"])
        self.assertEqual("20", request["step_timeout_s"])
        for body in ("by sorry", "by sledgehammer", "by (tactic fake)"):
            with self.subTest(body=body), self.assertRaises(ValueError):
                native.request(record, body, action="complete", heuristics=(),
                               directory=directory, deadline=time.monotonic() + 30, completion_site=site)

    def test_reads_completion_site_only_from_a_failed_capture_request(self):
        path = self.result(success="false", target_closed="false")
        root = ET.parse(path).getroot()
        site = ET.SubElement(root, "completion_site")
        ET.SubElement(site, "line").text = "7"
        ET.SubElement(site, "proof_before").text = "proof -\n show True"
        ET.SubElement(site, "step_kind").text = "command"
        ET.SubElement(site, "own_proof").text = " by simp"
        ET.SubElement(ET.SubElement(site, "goals"), "item").text = "True"
        ET.ElementTree(root).write(path, encoding="utf-8")
        with self.assertRaises(NativeFailure):
            read_result(path, self.request, returncode=0)
        request = {**self.request, "capture_completion_site": "true"}
        result = read_result(path, request, returncode=0)["completion_site"]
        self.assertEqual(("7", "command", " by simp"), (result["line"], result["step_kind"], result["own_proof"]))
        self.assertEqual(["True"], result["goals"])
        self.assertEqual([], result["local_facts"])

    def test_feedback_requires_a_failed_local_patch_and_preserves_fragment_line_numbers(self):
        path = self.result(action="complete", success="false", target_closed="false")
        root = ET.parse(path).getroot()
        state = ET.SubElement(root, "completion_feedback")
        ET.SubElement(state, "line").text = "2"
        ET.SubElement(state, "command").text = "by blast"
        ET.SubElement(ET.SubElement(state, "goals"), "item").text = "P"
        ET.ElementTree(root).write(path, encoding="utf-8")
        request = {**self.request, "action": "complete", "capture_completion_site": "true"}
        with self.assertRaises(NativeFailure):
            read_result(path, request, returncode=0)
        request.update(completion_prefix="proof -", completion_suffix="\nqed", suffix_line_offset="80")
        result = read_result(path, request, returncode=0)
        self.assertNotIn("completion_site", result)
        self.assertEqual("2", result["completion_feedback"]["line"])
        self.assertEqual(["P"], result["completion_feedback"]["goals"])
        self.assertNotIn("completion_feedback", read_result(path, request, returncode=1))
        with self.assertRaises(NativeFailure):
            read_result(path, {**request, "capture_completion_site": "false"}, returncode=0)
        root.set("success", "true")
        root.set("target_closed", "true")
        ET.ElementTree(root).write(path, encoding="utf-8")
        with self.assertRaises(NativeFailure):
            read_result(path, request, returncode=0)
        root.set("success", "false")
        root.set("target_closed", "false")
        ET.SubElement(root, "completion_site")
        ET.ElementTree(root).write(path, encoding="utf-8")
        with self.assertRaises(NativeFailure):
            read_result(path, request, returncode=0)

    def test_suffix_snapshot_requires_local_capture_and_restores_original_sketch_lines(self):
        path = self.result(action="complete", success="false", target_closed="false")
        root = ET.parse(path).getroot()
        site = ET.SubElement(root, "completion_site")
        ET.SubElement(site, "line").text = "3"
        for mode, line in (("completion", "2"), ("search", "2"), ("hammer", "0"), ("terminal_repair", "3")):
            ET.SubElement(root.find("attempts"), "attempt", success="false", mode=mode, line=line)
        ET.ElementTree(root).write(path, encoding="utf-8")
        request = {**self.request, "action": "complete", "capture_completion_site": "true"}
        with self.assertRaises(NativeFailure):
            read_result(path, request, returncode=0)
        request.update(completion_prefix="proof -", completion_suffix="\n have r: P\n by simp",
                       suffix_line_offset="3")
        result = read_result(path, request, returncode=0)
        self.assertEqual("6", result["completion_site"]["line"])
        self.assertEqual(["2", "5", "0", "6"], [step["line"] for step in result["step_results"]])
        with self.assertRaises(NativeFailure):
            read_result(path, {**request, "capture_completion_site": "false"}, returncode=0)

    def test_request_excludes_later_theorems_from_executable_prefix(self):
        record = control_record("by simp")
        record["isabelle_theory_template"] = record["isabelle_theory_template"].rsplit("end", 1)[0] + 'lemma later_secret: "False" sorry\nend\n'
        native = NativeSearch(DspConfig())
        with patch.object(native, "infrastructure", return_value=(self.path, "Prepared")), patch.object(
                native, "run_build", return_value=0), patch.object(native, "encode_symbols", side_effect=lambda x:x), patch(
                "eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search.read_result", return_value={"success": True}):
            native.request(record, "by simp", action="search", heuristics=(),
                           directory=self.path / "job", deadline=time.monotonic()+20)
        request = json.loads((self.path / "job/input.json").read_text(encoding="utf-8"))
        self.assertNotIn("later_secret", request["prefix"])
        self.assertIn("later_secret", request["forbidden_names"])

    def test_session_dependencies_and_budgeted_build_options(self):
        native = NativeSearch(DspConfig(session_roots=(str(self.path),), session_dependencies=("HOL-Analysis",), threads=2))
        command = native.build_command(self.path, "Job", parent_dir=self.path / "infra")
        self.assertEqual("build", command[1])
        self.assertIn("parallel_proofs=0", command)
        self.assertIn("timeout_scale=1.0", command)
        self.assertIn("threads=2", command)
        self.assertNotIn("ML_process", command)
        self.assertEqual(["Main", "HOL-Analysis.Analysis"], imports_of('theory X imports Main "HOL-Analysis.Analysis" begin'))

    def test_driver_startup_budget_is_separate_from_search_budget(self):
        config = DspConfig(startup_timeout_s=7)
        factory = Mock()
        factory.return_value.run.return_value = 0
        native = NativeSearch(config, process_factory=factory)
        ready = self.path / "ready-request"
        with patch.object(DspConfig, "environment", return_value={}):
            self.assertEqual(0, native.run_build(self.path, "Job", timeout_s=100,
                                                deadline=200, ready_path=ready))
        self.assertEqual(7, factory.call_args.kwargs["startup_timeout_s"])
        self.assertEqual(ready, factory.call_args.kwargs["ready_path"])
        self.assertEqual(100, factory.call_args.kwargs["timeout_s"])
        self.assertEqual(200, factory.call_args.kwargs["deadline"])

    def test_resources_are_available_through_the_python_package(self):
        root = importlib.resources.files("eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp") / "native"
        for name in ("ROOT", "DSP_Native.thy", *WORKER_FILES, "release_sources.json"):
            self.assertTrue((root / name).is_file(), name)
        adapter = (root / "dsp_sledgehammer.ML").read_text()
        self.assertIn("SH_Some", adapter)
        self.assertIn("Played", adapter)
        self.assertIn("Markup.sendbackN", adapter)
        self.assertNotIn("<hammer>", adapter)


if __name__ == "__main__":
    unittest.main()

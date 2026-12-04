"""Export verified proofs with their Isabelle context for jEdit."""

from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import repo_path, sha256, write_jsonl
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.sanitize_isabelle import sanitize_target
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search import AUXILIARY_SOURCES
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.runtime import DspConfig
from eval.sampled_evaluation.export_theories import export_theories


def verified_record(*, extra_context=""):
    template = (
        'theory ExportScope imports Bare_Import begin\n' + extra_context
        + 'lemma earlier: "True" sorry\n'
        'context\n  fixes n :: nat\nbegin\n'
        'lemma wanted: "n = n"\n  using earlier\n  sorry\n'
        'lemma later: "True" sorry\nend\nend\n'
    )
    target = sanitize_target(template, "wanted")
    return {
        "verified": True, "source": "hol-most-match", "theorem_id": 1,
        "topic": "ExportScope", "target_key": "wanted", "sample_idx": 0,
        "isabelle_target_name": "wanted", "isabelle_statement": target.statement,
        "isabelle_context_before_target": target.context_before_target,
        "isabelle_theory_template": template, "isabelle_target_proof_span": list(target.proof_span),
        "isabelle_proof_prefix": target.proof_prefix,
        "isabelle_proof": 'proof -\n  have refl_n: "n = n" by simp\n  show ?thesis by (rule refl_n)\nqed',
        "native_search": {"import_resolution": {
            "original_imports": ["Bare_Import"], "resolved_imports": ["Study.Bare_Import"],
            "session_dependencies": ["Study"],
        }},
    }


class TheoryExportTests(unittest.TestCase):
    def setUp(self):
        base = repo_path("eval/results")
        base.mkdir(parents=True, exist_ok=True)
        folder = tempfile.TemporaryDirectory(dir=base)
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.verified = self.root / "verified.jsonl"
        self.output = self.root / "jedit"

    def test_passed_samples_keep_theory_name_scope_and_checked_body(self):
        row = verified_record()
        write_jsonl(self.verified, [row, {"verified": False}, {**row, "sample_idx": 1}])
        files = export_theories(self.verified, self.output)
        self.assertEqual(2, len(files))
        self.assertNotEqual(files[0].parent, files[1].parent)
        for path in files:
            self.assertEqual("ExportScope.thy", path.name)
            text = path.read_text(encoding="utf-8")
            self.assertIn('theory ExportScope imports Main "Study.Bare_Import" begin', text)
            self.assertIn('lemma earlier: "True" sorry', text)
            self.assertIn('context\n  fixes n :: nat\nbegin', text)
            self.assertIn(row["isabelle_statement"] + "\n  using earlier\n  " + row["isabelle_proof"], text)
            self.assertNotIn("lemma later", text)
            self.assertLess(text.index("quick_and_dirty = false"), text.index("lemma wanted"))
            self.assertEqual(text.count("sorry"), 1)
            self.assertTrue(text.endswith("\nend\nend\n"))
        self.assertEqual(files, export_theories(self.verified, self.output))

    def test_local_auxiliary_source_is_exported_without_overwriting_edits(self):
        row = verified_record(extra_context='ML_file "support.ML"\n')
        support = "(* Support for the isolated test theory. *)\n"
        library = self.root / "libraries"
        source = library / "Study" / "support.ML"
        source.parent.mkdir(parents=True)
        source.write_bytes(support.encode("utf-8"))
        write_jsonl(self.verified, [row])
        config = DspConfig(session_roots=(str(library),))
        with patch.dict(AUXILIARY_SOURCES, {("ExportScope", "support.ML"): ("Study/support.ML", sha256(support))}):
            path, = export_theories(self.verified, self.output, config=config)
            self.assertEqual(support, (path.parent / "support.ML").read_text(encoding="utf-8"))
            edited = "(* Edited in jEdit. *)\n" + path.read_text(encoding="utf-8")
            path.write_text(edited, encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "different contents"):
                export_theories(self.verified, self.output, config=config)
            self.assertEqual(edited, path.read_text(encoding="utf-8"))

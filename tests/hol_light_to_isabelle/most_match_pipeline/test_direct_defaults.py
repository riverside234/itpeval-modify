"""The committed most-match failure, direct CLI defaults, and repair diagnostics."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.common import repo_path, RESULTS_DIR
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.extract_hol_light import extract_records
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.v2_dsp import run, export_dsp, generate_sketch, prove
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.v2_dsp.direct_sketch_prompt import build_direct_sketch_prompt
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.v2_dsp.sketch_prompt import build_sketch_prompt
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import write_jsonl, read_jsonl
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.checker import failure_obligation, search_summary
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.input_contract import summarize_results

ENGINE = 'eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.'
MODE = 'hol-light-proof'
LOG = ('eval/results/hol_light_to_isabelle_v2/most-match/v2-dsp-isabelle2026/'
       'canonical-models-finite-subset-instance/direct/verified.jsonl')


class DirectDefaultTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = extract_records(topic='Canonical_Models', target_key='finite_subset_instance')[0]

    def setUp(self):
        base = repo_path(RESULTS_DIR)
        base.mkdir(parents=True, exist_ok=True)
        folder = tempfile.TemporaryDirectory(prefix='direct-default-', dir=base)
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name)
        self.source = self.path/'records.jsonl'
        write_jsonl(self.source, [self.raw])

    def call(self, main, *args):
        stdout = io.StringIO()
        with patch.object(sys, 'argv', ['test', *map(str,args)]), redirect_stdout(stdout):
            main()
        return stdout.getvalue()

    def test_committed_failure_is_explicit_method_before_any_search(self):
        row = read_jsonl(repo_path(LOG))[0]
        self.assertEqual('finite_subset_instance', row['target_key'])
        self.assertEqual('sketch_step_failure', row['failure_category'])
        self.assertIn('intro impI', row['failed_obligation']['command'])
        self.assertIn(r'\<exists>t.', row['failed_obligation']['error'])
        self.assertEqual(0, row['search_summary']['hammer_attempts'])
        self.assertEqual(0, row['search_summary']['heuristic_attempts'])

    def test_run_and_generation_default_to_direct_with_bounded_context(self):
        for entry, args in ((run.main, ['--config','unused.local.json']), (generate_sketch.main, [])):
            with self.subTest(entry=entry.__module__):
                preview = json.loads(self.call(entry, '--records', self.source, '--dry-run', *args))
                self.assertEqual(MODE, preview['sketch_source'])
                self.assertFalse(preview['draft_used'])
                self.assertIn(self.raw['hol_light_proof'], preview['user_prompt'])
                self.assertIn(self.raw['isabelle_prompt_context'], preview['user_prompt'])
                self.assertNotIn(self.raw['isabelle_theory_template'], preview['user_prompt'])
                self.assertIn('direct', preview.get('outputs',{}).get('output', 'direct'))

    def test_export_and_prove_commands_default_to_direct(self):
        exported = self.path/'inputs.jsonl'
        self.call(export_dsp.main, '--records', self.source, '--output', exported)
        self.assertEqual(MODE, read_jsonl(exported)[0]['sketch_source'])
        with patch(ENGINE+'prove.DspConfig.load', return_value=object()), patch(
                ENGINE+'prove.prove_sketches', return_value=[]) as execute:
            self.call(prove.main, '--config', 'unused.local.json', '--input', exported)
        self.assertEqual(MODE, execute.call_args.kwargs['sketch_source'])

    def test_explicit_draft_inputs_keep_the_previous_mode(self):
        source = self.path/'drafts.jsonl'
        write_jsonl(source, [{**self.raw, 'draft':'Induct on the finite set and extend its finite witness.'}])
        for entry, args in ((run.main, ['--config','unused.local.json']), (generate_sketch.main, [])):
            preview = json.loads(self.call(entry, '--drafts', source, '--dry-run', *args))
            self.assertEqual('draft', preview['sketch_source'])
            self.assertTrue(preview['draft_used'])
        exported = self.path/'draft-inputs.jsonl'
        self.call(export_dsp.main, '--sketch-source','draft','--input',source,'--output',exported)
        self.assertEqual('draft', read_jsonl(exported)[0]['sketch_source'])

    def test_conflicting_mode_and_missing_direct_input_fail_before_inference(self):
        for entry, args in ((run.main, ['--config','unused','--records',self.source,'--sketch-source','draft']),
                            (generate_sketch.main, ['--dry-run']), (export_dsp.main, []),
                            (prove.main, ['--config','unused'])):
            with self.subTest(entry=entry.__module__), redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as exc:
                    self.call(entry, *args)
                self.assertEqual(2, exc.exception.code)

    def test_source_and_draft_prompts_share_the_proof_state_rules(self):
        direct = build_direct_sketch_prompt(export_dsp.export_record(self.raw, sketch_source=MODE))
        draft = build_sketch_prompt(export_dsp.export_record({**self.raw, 'draft':'Induct on the finite set.'}))
        for phrase in ('meta-implication', 'case_name.prems', 'case_name.IH',
                       'existential needs a witness', 'A bare proof applies',
                       'never fix or assume them again'):
            self.assertIn(phrase, direct.system_prompt)
            self.assertIn(phrase, draft.system_prompt)
        self.assertEqual('most_match_sketch_v8', draft.version)
        self.assertNotIn('draft', direct.system_prompt.lower())

    def test_repair_diagnostics_retain_inner_failure_and_report_success_separately(self):
        original = dict(mode='search', success=False, source_state='4', line='12',
                        command='by (intro impI)', error='Failed to apply initial proof method')
        hammer = dict(mode='hammer', success=False, source_state='4', error='timed out')
        repair = dict(mode='terminal_repair', success=False, source_state='4', line='12',
                      command=original['command'], error='native Sledgehammer timed out')
        detail = failure_obligation([original, hammer, repair])
        self.assertEqual('hammer', detail['mode'])
        self.assertTrue(detail['hammer_attempted'])
        self.assertEqual(original['command'], detail['repair_of_command'])
        self.assertEqual('12', detail['repair_of_line'])
        success = {**repair, 'success':True, 'error':''}
        stats = search_summary([original, dict(mode='facts', success=False), {**hammer, 'success':True}, success])
        self.assertEqual((1,1), (stats['terminal_repair_attempts'],stats['terminal_repair_successes']))
        self.assertEqual((1,0), (stats['facts_attempts'],stats['facts_successes']))
        row = {**export_dsp.export_record(self.raw, sketch_source=MODE), 'sample_idx':0,
               'verified':True, 'step_results':[original, success]}
        summary = summarize_results([row], mode=MODE)['search_activity']
        self.assertEqual(1, summary['terminal_repair_successes'])
        self.assertEqual(1, summary['samples_with_gap_filling'])
        self.assertEqual(0, summary['sledgehammer_calls'])


class CompactCanonRegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.row = read_jsonl(repo_path(
            'eval/results/hol_light_to_isabelle_v2/most-match/v2-dsp-isabelle2026/'
            'canonical-models-compact-canon-qfree/direct/verified.jsonl'))[0]

    def test_committed_timeout_occurs_after_successful_hammer_and_repair(self):
        row = self.row
        self.assertEqual('compact_canon_qfree', row['target_key'])
        self.assertEqual('timeout', row['failure_category'])
        self.assertEqual('56', row['failed_obligation']['line'])
        self.assertEqual('by blast', row['failed_obligation']['command'])
        self.assertEqual(2, row['search_summary']['hammer_successes'])
        self.assertEqual(2, row['search_summary']['reconstruction_successes'])
        self.assertEqual(1, row['search_summary']['terminal_repair_successes'])
        last = row['step_results'][-1]
        self.assertEqual('search', last['mode'])
        self.assertGreaterEqual(float(last['duration_seconds']), 10)
        self.assertIn('Timeout after', last['error'])
        earlier = next(s for s in row['step_results'] if s.get('line')=='39'
                       and s['mode']=='search' and not s['success'])
        self.assertIn('Failed to apply initial proof method', earlier['error'])
        self.assertIn('satisfies M', earlier['error'])

    def test_direct_prompt_preserves_bounded_inputs_and_adds_general_helper_guidance(self):
        raw = extract_records(topic='Canonical_Models', target_key='compact_canon_qfree')[0]
        record = export_dsp.export_record(raw, sketch_source=MODE)
        prompt = build_direct_sketch_prompt(record)
        self.assertEqual('most_match_direct_sketch_v10', prompt.version)
        self.assertIn(raw['hol_light_proof'], prompt.user_prompt)
        self.assertIn(raw['isabelle_prompt_context'], prompt.user_prompt)
        self.assertNotIn(raw['isabelle_theory_template'], prompt.user_prompt)
        self.assertLessEqual(len(raw['isabelle_prompt_context']), 8000)
        for phrase in ('mono[OF sub pV]', 'order of binders',
                       'prove their equality', 'obtains declaration'):
            self.assertIn(phrase, prompt.system_prompt)
        self.assertEqual(self.row['hol_light_proof'], raw['hol_light_proof'])
        self.assertEqual(self.row['isabelle_statement'], raw['isabelle_statement'])
        draft = build_sketch_prompt(export_dsp.export_record({**raw, 'draft':'Use finite satisfiability.'}))
        self.assertIn('HELPER APPLICATIONS', draft.system_prompt)
        self.assertIn(raw['isabelle_prompt_context'], draft.user_prompt)
        self.assertNotIn(raw['hol_light_proof'], draft.user_prompt)
        self.assertEqual('most_match_sketch_v8', draft.version)

    def test_terminal_timeout_metrics_and_failed_repair_keep_actual_search_error(self):
        original = dict(mode='search', success=False, source_state='9', line='56',
                        command='by blast', error='Timeout after 10s', timeout_scope='terminal_method')
        hammer = dict(mode='hammer', success=False, source_state='9', line='0',
                      command='native Sledgehammer', error='no executable reconstruction')
        repair = dict(mode='terminal_repair', success=False, source_state='9', line='56',
                      command='by blast', error='no executable reconstruction', repair_reason='method_timeout')
        steps = [original, hammer, repair]
        stats = search_summary(steps)
        self.assertEqual(1, stats['terminal_method_timeouts'])
        self.assertEqual(0, stats['candidate_timeouts'])
        self.assertEqual(0, stats['terminal_repair_successes'])
        failure = failure_obligation(steps)
        self.assertEqual('hammer', failure['mode'])
        self.assertEqual('no executable reconstruction', failure['error'])
        self.assertEqual('method_timeout', failure['repair_reason'])
        self.assertEqual('56', failure['repair_of_line'])
        row = {**self.row, 'step_results':steps}
        summary = summarize_results([row], mode=MODE)
        self.assertEqual(0, summary['verified_samples'])
        self.assertEqual(1, summary['search_activity']['terminal_method_timeouts'])
        self.assertEqual(1, summary['search_activity']['sledgehammer_calls'])
        self.assertEqual(0, search_summary(self.row['step_results'])['terminal_method_timeouts'])


class CompactPremiseRegressionTests(unittest.TestCase):
    def test_p14_reaches_compactness_and_new_references_expose_required_premise(self):
        row=read_jsonl(repo_path('eval/results/hol_light_to_isabelle_v2/most-match/v2-dsp-isabelle2026/'
            'canonical-models-compact-canon-qfree/direct-p14/verified.jsonl'))[0]
        self.assertEqual('hammer',row['failed_obligation']['mode'])
        self.assertEqual('78',row['failed_obligation']['preceding_line'])
        self.assertEqual(3,row['search_summary']['candidate_timeouts'])
        self.assertEqual(0,row['search_summary']['terminal_method_timeouts'])
        self.assertIn('by (rule ps_mono[OF ps_inst ut])',row['isabelle_sketch'])
        raw=extract_records(topic='Canonical_Models',target_key='compact_canon_qfree')[0]
        ref=raw['isabelle_prompt_context']
        self.assertIn('lemma compact_prop:',ref)
        self.assertIn(r'\<phi> \<in> A \<longrightarrow> qfree \<phi>',ref)
        self.assertIn('qfree_formsubst',ref)
        self.assertIn('canonical_canon_of_prop',ref)
        self.assertLessEqual(len(ref),8000)
        self.assertEqual(row['isabelle_theory_template'],raw['isabelle_theory_template'])
        self.assertNotIn('lemma compact_canon_qfree:',ref)
        origins=[s['origin'] for s in raw['metadata']['prompt_context']['isabelle']['selected_snippets'] if s['origin']]
        self.assertTrue(all('/stmts/isabelle/' in s for s in origins))
        self.assertFalse(any('Canonical_Models.thy' in s for s in origins))
        direct=build_direct_sketch_prompt(export_dsp.export_record(raw,sketch_source=MODE))
        self.assertIn('enumerate every premise',direct.system_prompt)
        # Old saved records remain usable for backend-only retries.
        from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.context import validate_prompt_context
        validate_prompt_context(row)

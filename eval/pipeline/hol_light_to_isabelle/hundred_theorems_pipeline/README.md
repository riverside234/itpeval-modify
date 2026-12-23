# Hundred Theorems: HOL Light to Isabelle V2

Draft and Sketch support the existing GPT API and an optional local Qwen
server. Standalone generators accept `--llm-config`; saved-Draft runners
accept `--sketch-llm-config`. See [vLLM setup and commands](../../../../vllm/README.md).


This is the same experiment as [Babel Formal](../babel_formal_pipeline/README.md):
a selected HOL Light proof and masked source reference produce a mathematical
Draft; the unchanged oracle Isabelle declaration and masked target context
then feed either the ITPEval baseline or the DSP baseline.

## Inputs and alignment

Use the aligned `eval/data/proofs.json` and `eval/data/stmts.json` records
whose source is `hundred-theorems`. Only HOL Light completed proofs are read.
The [optional reference proof mode](../README.md#include-isabelle-helper-proofs-in-the-model-context) uses aligned earlier Isabelle proofs in model prompts. The default reference context is masked.

The current aligned inputs contain **58 file groups**. A target needs the
same theorem on both sides of a group, and 24 groups provide **157 targets**.

| Pairs | Count |
|---|---:|
| Same name on both sides, ignoring case | 93 |
| Different names, listed in `manifests/hundred_targets.json` | 64 |

They include helper lemmas from the library files, so they are not 157
statements of the famous 100 theorems. The 24 pairs in `Set` can never be
checked, because every Isabelle session already contains that theory. This
leaves 133 targets for experiments.

The other 34 groups have no pair.

| Reason | Groups |
|---|---|
| The Isabelle file does not contain the HOL Light theorem | 002, 004, 010, 017, 025, 026, 035, 042, 051, 057, 064, 066, 071, 073, 075, 079, 085, 091, 097 |
| The two statements differ too much for a direct translation | 037, 046, 054, 061, 072, 090 |
| The HOL Light theorem is computed by a program and has no literal statement | 014 |
| The Isabelle file has no named theorem | 001, 093, 096 |
| The Isabelle theory belongs to Main | 044, 058, 060, 063, 069 |

All matches have `semantic_alignment_verified=false`. The renamed pairs were
chosen by comparing both statements and still need a human review. Three
entries have the status `rejected`. They remove pairs whose names match but
whose statements differ. Use `manifests/hundred_targets.json`
or `--manifest <repo-relative-path>` to add renamed mappings. For example:

```json
{
  "source": "hundred-theorems",
  "direction": "hol-light-to-isabelle",
  "targets": [
    {
      "topic": "<exact topic from inventory>",
      "target_key": "<stable experiment key>",
      "hol_light_target_name": "<actual source declaration>",
      "isabelle_target_name": "<actual target declaration>",
      "status": "verified",
      "semantic_alignment_verified": true,
      "notes": "<statement equivalence review>"
    }
  ]
}
```

Replace the placeholders after reviewing the two statements. The checked-in
manifest has no `verified` entry yet. `--verified-only` therefore needs reviewed
entries before it can produce records. Duplicate or ambiguous source/target
names are excluded from automatic pairing. The coverage report identifies
unmatched declarations and masked source statements without an extracted
source proof. The first parser version supports exported `let NAME = prove
(...)` declarations; local bindings and tuple-producing proof wrappers are
not automatically treated as individual exported targets.

## Masking

The supplied statement files retain some proof code. The loader repairs
remaining HOL Light `prove` phrases and Isabelle `by`, structured, `apply`,
and implicit dot proofs before they enter a reference context. For residual
OCaml tuple/local proof producers, a literal combined proposition is retained
when available. Dynamic proof-producing functions without a literal statement
are omitted. Quoted formulas, nested comments, and document cartouches are
handled lexically.

Isabelle `by sorry` becomes a canonical `sorry` placeholder. The repair
preserves theorem names, attributes, private modifiers, definitions, and
theory scopes. Raw file hashes and the masking version are retained in
metadata alongside hashes of the normalized inputs. Source proof spans
refer to the original completed HOL Light file; the target proof span
refers to the normalized masked Isabelle template.

The record schema is the same as Babel's. `source` is `hundred-theorems`;
the Draft/export/prover stages retain that provenance. Earlier target helper
lemmas remain admitted background facts in both baselines. The selected target
and newly generated intermediate claims must be proved.

## Prepare records

Run from the lab repository root:

```bash
cd /data/not_backed_up/yxu209/itpeval-modify

python -m eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.inventory \
  --expected-root /data/not_backed_up/yxu209/itpeval-modify \
  --all-topics --names \
  --output eval/results/hol_light_to_isabelle_v2/hundred-theorems/inventory.json

python -m eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.extract_hol_light \
  --expected-root /data/not_backed_up/yxu209/itpeval-modify \
  --all-topics --all-targets
```

Defaults:

```text
eval/results/hol_light_to_isabelle_v2/hundred-theorems/
├── inventory.json                         # explicitly requested above
├── hundred_theorems_v2_records.jsonl       # 157 records for current inputs
├── hundred_theorems_v2_records.jsonl.coverage.json
├── hundred_theorems_v2_drafts.jsonl
├── v2-itpeval/
└── v2-dsp-isabelle2026/                 # draft/<profile>/ and direct/<profile>/
```

The coverage report includes every selected file group and any skipped
target/error. `--fail-fast` stops extraction on the first parser/context error.
`--topic` expects the complete title printed by inventory. `--id` is the
aligned JSON `theorem_id` (17–74 here), not the leading 001–100 filename number.

To prepare just one target instead:

```bash
python -m eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.extract_hol_light \
  --expected-root /data/not_backed_up/yxu209/itpeval-modify \
  --topic 030_the_ballot_problem --target-key all_countings \
  --output eval/results/hol_light_to_isabelle_v2/hundred-theorems/single_records.jsonl
```

## Generate a shared Draft

Generate one target from the full prepared record file:

```bash
python -m eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.generate_draft \
  --expected-root /data/not_backed_up/yxu209/itpeval-modify \
  --topic 030_the_ballot_problem --target-key all_countings \
  --output eval/results/hol_light_to_isabelle_v2/hundred-theorems/single_drafts.jsonl
```

The default model is `gpt-6.1-terra` with medium reasoning effort, using the
existing API configuration. Only visible content is used as the Draft.
Prompt text and hidden reasoning are absent from saved records. The prompt
follows the same translation instructions as Babel, without a brevity limit.

Add `--dry-run` to inspect the prompt without an API call or output file.
For a complete batch, omit the topic/target filters and the single output
override; this creates the default `hundred_theorems_v2_drafts.jsonl`.

## ITPEval baseline

Check the selected masked theory with Isabelle2024 before generating sketches:

```bash
python -m eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.v2_itpeval.verify_isabelle \
  --expected-root /data/not_backed_up/yxu209/itpeval-modify \
  --preflight \
  --input eval/results/hol_light_to_isabelle_v2/hundred-theorems/hundred_theorems_v2_records.jsonl \
  --topic 030_the_ballot_problem --target-key all_countings
```

Run one saved Draft:

```bash
python -m eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.v2_itpeval.run \
  --expected-root /data/not_backed_up/yxu209/itpeval-modify \
  --drafts eval/results/hol_light_to_isabelle_v2/hundred-theorems/single_drafts.jsonl \
  --topic 030_the_ballot_problem --target-key all_countings \
  --samples 1 \
  --sketch-output eval/results/hol_light_to_isabelle_v2/hundred-theorems/v2-itpeval/single_sketches.jsonl \
  --output eval/results/hol_light_to_isabelle_v2/hundred-theorems/v2-itpeval/single_verified.jsonl
```

The runner preflights the masked template before paid Sketch calls. The
generated complete proof replaces only the selected oracle placeholder.
`--skip-sketch` verifies saved sketches. `--dry-run` previews the Sketch prompt
without an installed prover or API call.

## DSP baseline

The shared backend uses **native Isabelle2026**, with saved-Draft
and direct HOL Light proof inputs. There is no separate replay stage. Set up
the lab computer as described in [the native Isabelle2026 guide](../babel_formal_pipeline/v2_dsp/README.md).
The separate `v2_itpeval` baseline retains Isabelle2024.

Preflight accepts raw records without requiring a Draft:

~~~bash
python -m eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.v2_dsp.preflight \
  --expected-root /data/not_backed_up/yxu209/itpeval-modify \
  --config eval/configs/hol_light_to_isabelle/v2_dsp_2026.local.json \
  --input eval/results/hol_light_to_isabelle_v2/hundred-theorems/hundred_theorems_v2_records.jsonl \
  --topic 030_the_ballot_problem --target-key all_countings
~~~

Direct-mode smoke run (the native CLI default; `--sketch-source hol-light-proof` is optional):

~~~bash
python -m eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.v2_dsp.run_hundred \
  --expected-root /data/not_backed_up/yxu209/itpeval-modify \
  --config eval/configs/hol_light_to_isabelle/v2_dsp_2026.local.json \
  --sketch-source hol-light-proof \
  --records eval/results/hol_light_to_isabelle_v2/hundred-theorems/hundred_theorems_v2_records.jsonl \
  --topic 030_the_ballot_problem --target-key all_countings \
  --samples 1
~~~

For saved-Draft mode, use `--sketch-source draft` and replace `--records` with
`--drafts <saved_drafts.jsonl>`. `--dry-run` previews prompts without native
execution or inference; `--sketch-llm-config` selects API or Qwen/vLLM.
Defaults are under `hundred-theorems/v2-dsp-isabelle2026/`, separated by mode
and inference profile. Export/Sketch/prove/final flags match Babel's runner.
`--skip-sketch` runs the native prover on saved Sketches. `--skip-prove` was removed.
`verified` reports native checked target completion; there is no second proof verification step.

## rsum_bound retry and general timeout/Sledgehammer regressions

The latest retry (`20261104T002751Z-cfc4b7f0`) confirmed that candidate timeout
recovery reaches Sledgehammer. It also exposed an invalid bare-search test body,
a chained-fact mismatch in the norm-sum heuristic, unsupported arithmetic methods,
and search timeouts on the pair-indexed sum goal.

Checker p12 fixes the test body and heuristic, removes unsupported methods,
and prepares pair-indexed goals for Hammer with a checked normalization step and
bounded hints drawn from available library facts. These changes apply to all
three native dataset pipelines. Both sketch prompt modes now ask for explicit
summand matching, relevant chained facts, supported methods, and complete Isar
bodies. The original saved sketches are preserved for regression testing.

After syncing the changes, rerun the same four failed checks:

```bash
cd /data/not_backed_up/yxu209/itpeval-modify
python -m eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.v2_dsp.retry_rsum_bound \
  --expected-root "$PWD" \
  --config eval/configs/hol_light_to_isabelle/v2_dsp_2026.local.json
```

`--plan-only` previews four focused proof checks:

- A general candidate-timeout-to-Sledgehammer regression on a conjunction goal,
  requiring discarded partial progress, real Hammer reconstruction and closure.
- Both previously failed, unchanged saved `rsum_bound` sketches.
- The failed triangle obligation isolated in the original masked context,
  with heuristics disabled so Sledgehammer must actually be exercised.

No LLM calls, standalone context tests, broad previously passed capability tests,
full native fixture or separate replay. Required setup and import heaps still
run. Overall OK requires all four checks; a standalone probe cannot make a failed
full sketch pass. The command exits nonzero if any check fails.

The six compact report files are pushable under
`eval/preflight_results/isabelle2026-rsum-bound/<timestamp>/`; full work files
remain ignored. `search_summary` records Hammer attempts/successes and candidate
timeouts and normalization steps even when detailed traces are shortened.
`prover_settings.added_fact_hints` and `goal_before_search` expose what Hammer
received; `failed_obligation` retains the current source line and goal. See the
[diagnosis and limitations](../babel_formal_pipeline/v2_dsp/PROVER_REVIEW.md).

Hundred Theorems jobs reuse heaps containing exactly their original imports,
including single-worker runs. The latest report measured worker startup at
16-18 seconds versus 273-306 seconds before caching; the one-time import heap
build took 194 seconds. A changed native adapter triggers a fresh heap build.
Batch admission defaults to 12 GiB per worker (not an OS limit). Native success
for this fix still needs the lab run.

## Batch runs and interpretation

For all targets, use the complete records/Draft JSONL for the selected mode,
omit topic/target filters and omit single-file output overrides.
Both baselines preserve all requested samples and failed targets in the
denominator. Use the same saved Drafts and `--samples K` for a comparison.
Output paths, work artifacts, and resume state are separate from Babel's.

Native context acceptance is separate from parsing acceptance. These
Hundred Theorems files originate from several Isabelle libraries and AFP
developments; their imports and tool versions must be available in the
configured runtime. A native preflight failure stays an explicit context
failure. The adapter does not replace imports, add missing mathematical
assumptions, or silently substitute a theorem from another library.
Resolve dependencies for the matching Isabelle2026 release before treating a
target context as accepted. Run the shared `v2_dsp.lab_preflight --dataset both --all-targets`
from the Babel package for a consolidated report under
`eval/preflight_results/isabelle2026/`; see the linked guide for the full command.

The local regression suite validates all 58 aligned groups, the 157 emitted
contexts, compatibility paths, visible-only Draft generation, both handoffs,
and the native checker using fake transports. Native Isabelle2026 and live API experiments
still require the lab environment.

The default backend remains in `v2_dsp/`. Original DSP/PISA/Isabelle2021 is preserved
in the separate `v2_dsp_pisa/` frontend, with `v2_dsp_2021.example.json` and isolated
outputs. Neither DSP backend performs separate replay verification. See the
[Babel guide](../babel_formal_pipeline/v2_dsp/README.md) for the full
`--dataset both --all-targets --expected-contexts 320` lab command. Matching AFP
sources are required for 42 Hundred candidates; the 24 inherited core Set targets
are reported separately as unavailable context in preflight.

The November 2 context fixes preserve lifting registration commands during proof
masking (`hundred_theorems_repair_p3`). Re-extract older factor/remainder Polynomial
records before experiments and regenerate their dependent Draft/Sketch artifacts.
The shared full preflight extracts fresh contexts when `--input` is omitted.
Bertrand contexts require the pinned AFP companion `bertrand.ML`; the native loader
stages it automatically from `session_roots` without importing the target theory.
See the [native review](../babel_formal_pipeline/v2_dsp/PROVER_REVIEW.md).

The [context workflow](../context_helpers/README.md) compares full references with
bounded dependency retrieval and optional native Isabelle fact inspection.

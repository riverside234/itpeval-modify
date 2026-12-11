# Sampled Mode B evaluation

Activate the main ITPEval environment and run from the lab checkout.

~~~bash
cd /data/not_backed_up/yxu209/itpeval-modify

python -m eval.sampled_evaluation.run \
  --dataset most-match --count 50 --seed 42 \
  --config eval/configs/hol_light_to_isabelle/v2_dsp_most_match_2026.example.json \
  --llm-config eval/configs/inference/api.example.json \
  --workers 55 --sketch-concurrency 24
~~~

Choose `babel-formal`, `hundred-theorems`, or `most-match`. For Babel Formal and
Hundred Theorems, omit `--config` to use `v2_dsp_2026.local.json` if present, or
the corresponding example config. Use your AFP-enabled configuration for
targets that import AFP theories. Most-match defaults to the config shown above.

The runner samples 50 distinct extracted targets by default. Omit `--seed`
to generate one. The sample and seed are saved before the context check.
Repeat the command with the same dataset, count, and seed to reuse that
sample and resume compatible Sketches and verified proofs. Use a distinct
seed for another concurrent evaluation of the same dataset.

After the shared context checks, Isabelle can start each proof as soon as
its sketch is saved. Work still in progress holds one slot per theorem,
so the combined number of requests and proof jobs stays within `--workers`
(55 by default). Isabelle's own CPU and memory limits still apply. OpenAI
Sketch requests use one async client with up to eight requests in flight.
Set that limit with `--sketch-concurrency`. As Sketch requests finish, their
slots become available to Isabelle. For a 55-worker most-match timing run,
start with `--sketch-concurrency 24`. Five earlier attempts across two
most-match theorems averaged 47 s in Sketch and 61 s in Isabelle. Balancing
the two stages gives roughly `55 * 47 / (47 + 61)`, or 24 Sketch slots.
Measure elapsed time and HTTP 429 failures on the sampled run.

Use `--staged` to generate the full batch before proof checking. Its compact
report has a `-staged` suffix. Add `--no-resume` when timing a fresh run on
the same sampled cohort. It regenerates the sketches and replaces that
cohort's proof results. vLLM profiles use the staged schedule with
`--sketch-concurrency 1`.

Add `--inspect-only` to sample targets and assemble their Mode B prompts
offline. Use the same seed for the live run. See
[Mode B settings](../pipeline/hol_light_to_isabelle/context_helpers/README.md#mode-b-source-proof-expansion)
for the helper configuration.

Full records, Sketches, and native work files are under the dataset's
`eval/results/hol_light_to_isabelle_v2/` directory in
`context_helpers/sampled/n50-seed-42/`. The example writes the short report
`eval-res/most-match-n50-seed-42-expand.md` at the repo root. Verification
rates use the full sample as the denominator, including targets whose
contexts were unavailable.

The main summary links to `eval-res/failure/most-match-n50-seed-42-expand.md`.
The failure report gives the recorded reason, affected targets, and any
known Isabelle sketch line. The runner refreshes both reports when resuming
the same sample. Offline inspections report problems with context preparation.

## LLM proof completion

Add the flag to reuse the sampled cohort and its compatible saved Sketches.

~~~bash
python -m eval.sampled_evaluation.run \
  --dataset most-match --count 50 --seed 42 \
  --config eval/configs/hol_light_to_isabelle/v2_dsp_most_match_2026.example.json \
  --llm-config eval/configs/inference/api.example.json \
  --workers 55 --sketch-concurrency 24 --proof-completion
~~~

The Sketch profile is also used for proof completion. Each LLM phase observes
the `--sketch-concurrency` cap, and a theorem continues to hold one shared
worker slot during completion. Both overlap and `--staged` scheduling support
the flag. Use `--staged` for vLLM with `--sketch-concurrency 1`.

If a local repair succeeds and a later block times out, the next local request
uses the checked prefix and the new subgoals. Each distinct timed-out block
can receive one local attempt within the shared per-Sketch time budget.
Only a fully verified theorem counts toward the verification rate.

Verified results, outcomes, and proof work files for this mode are under
`expand/proof-completion/` in the sample directory. The report and failure
summary have a `-proof-completion` suffix. The report shows native passes and
LLM recoveries from Hammer and reconstruction timeouts separately. The
`--export-theories` option reads the checked results for the selected mode.

See the [native configuration](../pipeline/hol_light_to_isabelle/babel_formal_pipeline/v2_dsp/README.md#proof-completion-and-time-budgets)
for the reconstruction and completion time budgets.

## Export proofs for Isabelle/jEdit

Add `--export-theories DIR` to the sampled command to export every verified
proof when the run finishes. For an existing run, use the exporter directly.

```bash
RUN="$PWD/eval/results/hol_light_to_isabelle_v2/most-match/context_helpers/sampled/n50-seed-42/expand"

python -m eval.sampled_evaluation.export_theories \
  --verified "$RUN/verified.jsonl" \
  --output-dir "$RUN/jedit"
```

Each passing sample gets one `.thy` file in its own target subfolder. The
filename matches the original theory name. Open one copy at a time when
multiple targets share a theory name. The editor file carries the earlier
theory context, the target's locale and proof prefix, and the checked proof
body. Earlier masked lemmas retain their benchmark admissions. The target
uses the strict proof settings. Search for `Translated target proof` to jump
to its declaration.

Use the same Isabelle release and dependencies as the evaluation. Select
HOL as the logic and include the relevant sessions in jEdit for qualified
imports. For example, a theory importing `FOL_Compactness.Skolem_Normal_Form`
can be opened with the lab Isabelle using the following command.
[Isabelle/jEdit command-line reference](https://isabelle.in.tum.de/library/Doc/JEdit/JEdit.html#sec:command-line)

```bash
itpeval/_toolchains/Isabelle2026/bin/isabelle jedit -l HOL \
  -d "$PWD/external/afp-2026/thys" -i FOL_Compactness \
  "$THEORY_FILE"
```

Set `THEORY_FILE` to the exported `.thy` path. Pass the original native
`--config` to the standalone exporter for custom import mappings in older
records or auxiliary sources outside the default AFP directory. Choose a
fresh output directory for a changed cohort or an edited theory.

The Apply2Isar paper's examples show why explicit `have` and `show`
statements make the argument easier to follow. Give important intermediate
facts meaningful names, reference the facts at their point of use, and keep
local assumptions with their subproof. Keep straightforward justifications
concise. The export presents these structures as saved in the verified
proof. [Apply2Isar, sections 3 and 4.1](https://arxiv.org/abs/2603.07771)

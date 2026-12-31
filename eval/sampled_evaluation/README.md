# Sampled Mode B evaluation

Activate the main ITPEval environment and run from the lab checkout.

~~~bash
cd /data/not_backed_up/yxu209/itpeval-modify

python -m eval.sampled_evaluation.run \
  --dataset most-match --count 50 --seed 42 \
  --config eval/configs/hol_light_to_isabelle/v2_dsp_most_match_2026.example.json \
  --model gpt-6.1-terra \
  --workers 55 --sketch-concurrency 24
~~~

Choose `babel-formal`, `hundred-theorems`, or `most-match`. For Babel Formal and
Hundred Theorems, omit `--config` to use `v2_dsp_2026.local.json` if present, or
the corresponding example config. Use your AFP-enabled configuration for
targets that import AFP theories. Most-match defaults to the config shown above.

The runner samples 50 distinct targets by default. Omit `--seed`
to generate one. The sample and seed are saved before the context check.
Repeat the command with the same dataset, count, and seed to reuse that
sample and resume compatible Sketches and completed checks. Use a distinct
seed for another concurrent evaluation of the same dataset.

`--count` can be at most the number of targets that Isabelle can check.

| Dataset | Largest `--count` |
|---|---:|
| `babel-formal` | 163 |
| `hundred-theorems` | 325 |
| `most-match` | 353 |

A target needs the same theorem in the HOL Light file and in its paired
Isabelle file. Targets are left out if Isabelle already loads their theory with
its original proofs. This affects the 24 `Set` pairs and the `Ramsey` pair of
[Hundred Theorems](../pipeline/hol_light_to_isabelle/hundred_theorems_pipeline/README.md#inputs-and-alignment).

No experiment samples these three theorems of Hundred Theorems. Their proofs use
most of a very long file, so that ITPEval's request would need 640,000 to 936,000
characters:

- `transcendental_pi` (topic 053)
- `Hermite_Lindemann_aux4` and `Hermite_Lindemann'` (topic 056)

All other theorems keep their order for a seed, so earlier samples without these
three stay the same. A saved sample that contains one of them is refused.

## Choose the model

`--model` selects the API model for all requests of any dataset and experiment.

| `--model` | Key in `eval/.env` | Profile |
|---|---|---|
| `gpt-6.1-terra` (default) | `OPENAI_API_KEY` | [api.example.json](../configs/inference/api.example.json) |
| `claude-sonnet-5-5` | `ANTHROPIC_API_KEY` | [claude_sonnet_5_5.example.json](../configs/inference/claude_sonnet_5_5.example.json) |

~~~bash
python -m eval.sampled_evaluation.run --dataset hundred-theorems --count 100 --seed 42 \
  --workers 60 --sketch-concurrency 48 --model claude-sonnet-5-5
~~~

- The thinking level is `medium` for every model and experiment, and the prompts are
  the same. For another level, add for example `"reasoning_effort": "high"` to a copy
  of the profile and pass the copy with `--llm-config`. Its results replace those of
  the default level, because the folders and reports are named after the model only.
  Every report shows its level.
- The same seed gives the same theorems for every model.
- The default model writes to the folders and reports named below. Claude's have the
  suffix `-claude-sonnet-5-5`, such as `expand-claude-sonnet-5-5/`, so the results
  of one model never replace those of another. The models share the Isabelle context
  checks.
- The output limit is 16,000 tokens for GPT and 64,000 for Claude. Both limits
  include the thinking. An answer that reaches the limit counts as failed.
- Claude can decline a request. That target counts as failed, and no other model
  answers in its place. The next run sends the request again.
- Claude needs version 0.78 or newer of the `anthropic` package. Update it with
  `pip install -U anthropic`.

To add a model, write its profile and add it to `MODELS` in [run.py](run.py). Models
whose name starts with `claude-` use Claude's API, and all others use OpenAI's.
`--llm-config PROFILE` takes a JSON profile instead of `--model`, for example for a
local server. The [Qwen profiles](../../vllm/README.md) keep their own thinking levels.

## Batch API

`--batch` sends the requests of any experiment through the batch API of OpenAI or
Claude. A batch costs half as much as the normal API, but its answers can take up to
24 hours. Most batches finish within an hour.

~~~bash
python -m eval.sampled_evaluation.run --dataset hundred-theorems --count 100 --seed 42 \
  --workers 60 --model claude-sonnet-5-5 --batch
~~~

The prompts, the thinking level, the folders and the report names stay the same, and
an answer saved with `--batch` also counts for a run without it, and the other way round.
Only these points differ:

- All requests of a step go out together, and their answers come back together. Isabelle
  starts with the proofs after that. `draft` and `dsp` need two batches, one after the
  other.
- `--sketch-concurrency` has no effect on batched requests, because the provider decides
  how many run at once.
- `--proof-completion` stays on the normal API or the local server. With an API model, its
  `--completion-concurrency` is still `--sketch-concurrency` by default.
- Claude keeps the shared rules of the requests in its cache for an hour instead of five
  minutes, as its documentation advises for batches.
- The report says `Batch API` and gives no time per request.

**You can stop a waiting run with Ctrl+C.** The batch goes on at the provider, and the same
command picks it up again. Keep `--batch` in it and don't add `--no-resume`, or the requests
are sent once more and you pay twice. `batches.jsonl` in the folder of the run lists every
batch. The providers keep the answers for about 29 days.

Several experiments can wait at the same time. Start one, stop it when it has printed
`BATCH ... sent`, and start the next. Repeat the commands later to collect the answers.

A request that fails or expires counts as failed, and the next run sends it again. OpenAI
also limits how many tokens can wait in all batches of an account. If a batch exceeds
that limit, the runner splits it and sends the parts one after another.

## Build on the lab

Compiling the Isabelle libraries takes most of the setup time, so build each dataset
once on the lab computer. The command compiles the native adapter, builds one heap for
each set of original imports, runs the proof controls, and opens all contexts. It sends
no model requests.

For `babel-formal` and `most-match`:

~~~bash
python -m eval.pipeline.hol_light_to_isabelle.v2_dsp.lab_preflight \
  --expected-root "$PWD" --dataset babel-formal --all-targets \
  --config eval/configs/hol_light_to_isabelle/v2_dsp_2026.local.json \
  --workers 60 --expected-contexts 163

python -m eval.pipeline.hol_light_to_isabelle.v2_dsp.lab_preflight \
  --expected-root "$PWD" --dataset most-match --all-targets \
  --workers 60 --expected-contexts 353
~~~

For `hundred-theorems`:

~~~bash
python -m eval.pipeline.hol_light_to_isabelle.v2_dsp.lab_preflight \
  --expected-root "$PWD" --dataset hundred-theorems --all-targets \
  --config eval/configs/hol_light_to_isabelle/v2_dsp_2026.local.json \
  --workers 60 --expected-contexts 353
~~~

| Dataset | Import heaps | Config of the sampled runs |
|---|---:|---|
| `babel-formal` | none, because every theory imports only `Main` | `v2_dsp_2026.local.json` |
| `hundred-theorems` | 33 | `v2_dsp_2026.local.json` |
| `most-match` | 15 | `v2_dsp_most_match_2026.example.json`, the default of both commands |

Sampled runs with the same config reuse these heaps. Only `itpeval` doesn't, because it builds
whole theories. Its first run compiles the libraries that it needs. A change to the Python code
or to the proof search keeps the heaps. A change to `native/DSP_Native.thy` in the adapter,
to the session roots, or to `--dependency-threads` rebuilds them once. Commit the
compact report under `eval/preflight_results/isabelle2026/`, or `isabelle2026-most-match/`
for most-match, to share the outcome. The 24 `Set` contexts and the `Ramsey` context of
Hundred Theorems appear there as unavailable.

For `most-match`, `--failed-from` with an earlier report repeats only the checks that failed
there. Leave out `--all-targets`, and set `--expected-contexts` to the number of failed contexts:

~~~bash
python -m eval.pipeline.hol_light_to_isabelle.v2_dsp.lab_preflight \
  --expected-root "$PWD" --dataset most-match \
  --failed-from eval/preflight_results/isabelle2026-most-match/20261227T085218Z-e1dab2b9 \
  --workers 60 --expected-contexts 42
~~~

Some targets import large libraries such as `HOL-Probability` and
`Algebraic_Numbers`, so the first build can take long. It stops after two hours
(`dependency_timeout_s` in the config). Finished heaps are kept, so run the same
command again to continue.

Up to eight heaps build at the same time, and each needs about 12 GB of free
memory, 4 GB of it for Java. With less memory, fewer heaps build at once.
`--dependency-jobs` lowers the number by hand.

Each proof job runs four provers at once (`threads` in the config), so 128 CPUs
serve 32 proof jobs. A larger `--workers` still lets more model requests overlap
with them. See [the search steps and time limits](../pipeline/hol_light_to_isabelle/babel_formal_pipeline/v2_dsp/README.md#search-at-a-gap).

No other computer needs a build. The unit tests and `--inspect-only` run
without Isabelle.

## Comparison experiments

`--experiment` replaces one part of the pipeline and leaves the rest of the
command as it is. Every experiment works with every `--dataset`. Run the experiments
one after another, because each of them uses all workers.

~~~bash
RUN=(--dataset hundred-theorems --count 100 --seed 42 --workers 60 --sketch-concurrency 48)

python -m eval.sampled_evaluation.run "${RUN[@]}"
python -m eval.sampled_evaluation.run "${RUN[@]}" --experiment draft
python -m eval.sampled_evaluation.run "${RUN[@]}" --experiment dsp
python -m eval.sampled_evaluation.run "${RUN[@]}" --experiment atp
python -m eval.sampled_evaluation.run "${RUN[@]}" --experiment itpeval
python -m eval.sampled_evaluation.run "${RUN[@]}" --experiment itpeval-statement
~~~

| `--experiment` | Model requests per theorem | HOL Light proof | Isabelle statement | Isabelle context | Search at the gaps |
|---|---|---|---|---|---|
| `sketch` (default) | Sketch | yes | yes | yes | yes |
| `draft` | mathematical Draft, then Sketch | for the Draft only | yes | yes | yes |
| `dsp` | informal Draft, then Sketch | no | yes | definitions only | yes |
| `atp` | proof | no | yes | definitions only | no |
| `itpeval` | whole theory | yes | no | no | no |
| `itpeval-statement` | proof | yes | yes | yes | no |

The three columns after the requests say what the model sees. Isabelle always checks
the answer in the original context of the theorem and against the reference
statement, so a pass means that the reference theorem is proved. Only `itpeval` is
different. A pass there means that Isabelle accepts the theory that the model wrote.

Folders and reports are named after the experiment. `expand` stands for the default,
and `atp` and `dsp` write to `atp-p2` and `dsp-p2`. The runner refuses an option that an
experiment doesn't use. `--proof-completion` works with `sketch` and `draft` only.
`--inspect-only` writes the requests of `atp`, `itpeval` and `itpeval-statement` to
`inspection.jsonl` in their folder without sending them.

**The same seed gives the same theorems.** The sample depends only on the
dataset, the count and the seed. The first experiment saves it in
`n100-seed-42/`, and the others read it from there. Every report shows a sample
id. Reports with equal ids cover the same theorems in the same order.

### Draft before the Sketch

The Draft request holds exactly the material of the default Sketch request and
asks for a proof in numbered claims. The Sketch request then has the same
Isabelle context, theorem and rules as by default, with the Draft in place of
all HOL Light text. Context selection, search and checking don't change, and the
experiments reuse each other's context checks. `drafts.jsonl` holds the
Drafts. A target whose Draft request fails counts as failed, and the next run
repeats only that request. Add `--proof-completion` as usual.

### Statement with its definitions: `atp` and `dsp`

These two start from the Isabelle statement, without the HOL Light proof. The model also
sees what it needs to understand the statement:

- the definitions, types and notation behind its words, and everything that these use
  in turn;
- the locale, class or context that the theorem stands in, with its parameters,
  assumptions and parents;
- the meaning of operations such as `+` for a type of the theory, such as polynomials.

**Nothing in it helps with the proof.** Lemmas, proofs, comments, settings such as `declare`,
and all HOL Light text are left out. [statement_context.py](statement_context.py) reads only
the theory up to the theorem and the theories that it imports. These come from the dataset
or from the AFP, as in the main experiment.

| Dataset | Statements with such a context | Median length | Longest |
|---|---:|---:|---:|
| `babel-formal` | 163 of 163 | 1,016 characters | 4,419 |
| `hundred-theorems` | 238 of 325 | 632 | 2,883 |
| `most-match` | 270 of 353 | 437 | 16,253 |

- The other statements use only words of Isabelle's own libraries, such as `HOL-Analysis`,
  and stand alone in the request. The definitions of these libraries are not shown, except
  for the theories that the dataset holds.
- Isabelle's types are not worked out, so a few contexts hold a definition too many, such
  as the `+` of polynomials where a definition only adds numbers.
- The definitions of the AFP need its sources in `external/afp-2026/thys`. If a theory is
  missing there, the run prints a warning.
- `selection.jsonl` lists the definitions of every theorem. `--experiment atp
  --inspect-only` writes the full requests without sending them. `dsp` shows the same
  definitions in both of its requests.

**Results from before this change stay as they are.** The first prompts (`direct_proof_p1`,
`dsp_draft_p1` and `dsp_sketch_p1`) showed the statement alone. Their folders and reports are
named `atp` and `dsp`, such as `hundred-theorems-n325-seed-42-dsp.md`. The prompts are now
`direct_proof_p2`, `dsp_draft_p2` and `dsp_sketch_p2`, and their results have the names
`atp-p2` and `dsp-p2`. No answer to a first prompt is used again, but the context checks are.
With the same seed, both cover the same theorems, so the difference shows what the
definitions contribute.

`atp` sends the definitions and the statement with this short prompt:

> Prove this theorem in Isabelle/HOL. Return only the complete proof that follows the
> statement, with no explanation. Do not use sorry or sledgehammer.

Isabelle then runs the answer as it stands. Nothing searches for a proof or repairs
one, so an answer with `sledgehammer` is refused like one with `sorry`. A single
command may take a quarter of `target_timeout_s`, which is 5 minutes, or 7.5 minutes for
most-match. ITPEval's own limit is 2 minutes for a whole theory.

`dsp` is the original [Draft, Sketch, and Prove](https://arxiv.org/abs/2210.12283).
The model writes an informal solution and then a Sketch of it with `sledgehammer` at
the gaps, and the search of this pipeline closes them. Both requests are built as in
the [DSP repository](https://github.com/albertqjiang/draft_sketch_prove): three of its
20 examples, then the theorem in the same format. [dsp_examples.json](dsp_examples.json)
holds the examples. Only these points differ:

- DSP starts from an informal problem text. The theorems here have none, so the
  definitions and the Isabelle statement stand in its place.
- The original model only continued a text. A chat model needs an instruction, so the
  first lines come from the [version for chat models](https://github.com/wellecks/ntptutorial/tree/main/partII_dsp)
  by one of the DSP authors. The Sketch request ends with one added sentence that asks
  for the proof only.
- The three examples are drawn at random for each theorem, but every run draws the
  same three. DSP chooses them by subject (algebra or number theory) where the name
  of the problem gives one. These theorems have no such label.
- One example ended with an `end` too many, which is removed.
- Each theorem gets one Draft and one Sketch, as in the other experiments. The DSP
  paper reports 100 attempts per problem.

### ITPEval's direct translation

This is the one-step baseline of [ITPEval](https://github.com/lean-dojo/ITPEval).
Its proof prompt is used unchanged, once per theorem, and Isabelle builds the
returned theory. The request holds no Isabelle text, and nothing searches for a
proof or repairs one. As in ITPEval, `sorry`, `oops`, axioms and ML code are
refused, and only the libraries of the Isabelle distribution are available.

ITPEval translates whole files. The unit here is one theorem, so the model gets
the part of the file that the theorem uses, in file order:

- the theorem with its proof;
- every lemma and tactic that the proof names, with its complete proof;
- every definition whose constant or name appears, and its notation;
- everything that these declarations use in turn, and lemmas that a setup command
  registers for one of the tactics;
- setup commands such as `needs "..."` and `prioritize_real()`.

Everything else in the file is left out. As in ITPEval, a lemma from another
file, such as `Library/prime.ml`, appears only by name. `--inspect-only` writes
all requests to `itpeval/inspection.jsonl`.

There is no size limit. The files of most-match are parts of HOL Light's large libraries,
so some of its requests are very long:

| Dataset | Median request | Longest request | All requests |
|---|---:|---:|---:|
| `babel-formal` | 1,600 characters | 22,000 | 0.4 million |
| `hundred-theorems` | 5,300 | 210,000 | 5.8 million |
| `most-match` | 7,100 | 520,000 | 22 million, about 8 million tokens |

`Great_Picard` and `Conformal_Mappings` hold 32 of the 353 most-match theorems and more than
half of these 22 million characters. `itpeval-statement` sends the same sources again.

All experiments use the same Isabelle, so this check allows more than ITPEval's own:

- Isabelle2026 instead of Isabelle2024, and `target_timeout_s` (20 minutes, or 30 for
  most-match) instead of 2 minutes per theory.
- Large libraries such as `HOL-Analysis` are loaded from a heap. The first run
  that needs one builds it, which can take several minutes.
- A Markdown fence around the theory is removed, and Unicode symbols are
  converted to Isabelle's own.

The report counts the passes that used more than 2 minutes, such a heap, a fence
or Unicode symbols. A theory without any theorem fails.

**A pass doesn't show that the theorem is the right one**, because ITPEval has no
such check. `itpeval/verified.jsonl` holds each `isabelle_translation` beside the
reference `isabelle_statement`, so that you can compare the two. The export below
keeps both.

**On most-match, a pass can also mean that the model only cited the theorem.** 311 of its 353
theorems come from the libraries of the Isabelle distribution, such as `HOL-Analysis`, and
ITPEval lets the model import them. All other experiments run in the original context, which
doesn't contain the theorem.

### ITPEval with the given statement

`itpeval-statement` closes this gap. Its request is that of `itpeval` with two more
sections: the Isabelle context and the statement, with the same text as in the main
experiment. The system prompt asks for the proof body after the given statement
instead of the whole file. Everything else stays as in ITPEval: the HOL Light source,
one request per theorem, and no search or repair.

Isabelle runs the proof in the original context of the theorem, so the proof can use
all libraries that the original theory imports, including the AFP. The limit for a
single command and the refusal of `sledgehammer` are those of `atp`.

## Export a run

`eval/results/` is not in git. This writes the useful part of a run to a small
file under `eval-res/failure/`, which is:

~~~bash
python -m eval.sampled_evaluation.export_diagnostics hundred-theorems-n325-seed-42-expand
~~~

The name is that of the run's report in `eval-res/`, for any experiment, model or
run with `--proof-completion`. `--count 325 --seed 42` names the same run, with
`--dataset`, `--experiment` and `--model` if they differ from the defaults
(`hundred-theorems`, `sketch`, `gpt-6.1-terra`). For `atp` and `dsp`, `--experiment` means
the new results, and the name of the report also finds the earlier ones. `--verified FILE`
takes any other file. A warning says when the run has not finished. `--failed-only` leaves out the passes.
The proofs of `atp` and `itpeval-statement` are in the field `isabelle_sketch`, like
the Sketches of the other experiments.

After `--count 100`, a run with `--count 180` and the same seed holds all 180
results, so export only that one. Targets that were already in a smaller sample
name it in `earlier_samples`, and the others are new.

## Schedule and reports

After the shared context checks, Isabelle can start each proof as soon as
its sketch is saved. Work still in progress holds one slot per theorem,
so the combined number of requests and proof jobs stays within `--workers`
(55 by default). Isabelle's own CPU and memory limits still apply. API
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

If the shared Isabelle setup fails, the run stops before the first model
request. The failure report then gives the cause and the build log, and the
command exits with status 1.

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

The report also gives a file-level pass rate. A file is one topic of the dataset,
and it passes only if all theorems sampled from it pass. A larger sample takes more
theorems from each file, so compare this rate only between runs with the same
sample id.

The main summary links to `eval-res/failure/most-match-n50-seed-42-expand.md`.
The failure report gives the recorded reason, affected targets, and any
known Isabelle sketch line. The runner refreshes both reports when resuming
the same sample. Offline inspections report problems with context preparation.

## LLM proof completion

The three datasets share this workflow. The Sketch profile still defaults to
the API. The `--proof-completion` flag routes Local, Feedback Repair and Full
to local Muse Glimmer 1.5 30B with `xhigh` reasoning on port 30004.
[Start and check its server](../../vllm/README.md#local-muse-glimmer-proof-completion)
in the Python 3.12 environment before using the local profile. A missing
manifest stops the run. A local inference failure never sends the prompt
to a paid API.

Use these commands in the main ITPEval environment. If a compatible
baseline already exists, start at the second command.

~~~bash
cd /data/not_backed_up/yxu209/itpeval-modify
conda activate itpeval
COMMON=(--dataset hundred-theorems --seed 42 --workers 55 --sketch-concurrency 24)
python -m eval.sampled_evaluation.run "${COMMON[@]}" --count 2
python -m eval.sampled_evaluation.run "${COMMON[@]}" --count 2 --proof-completion
python -m eval.sampled_evaluation.run "${COMMON[@]}" --count 50
python -m eval.sampled_evaluation.run "${COMMON[@]}" --count 50 --proof-completion
~~~

- `--model` and `--llm-config PATH` select Sketch inference only.
- `--completion-llm-config sketch` explicitly uses the Sketch model for all
  completion attempts. A JSON profile path selects another model, for example
  `eval/configs/inference/qwen4_completion.example.json` for the
  [local Qwen4 server](../../vllm/README.md#local-qwen4-proof-completion).
- `--completion-concurrency N` sets the completion limit independently of
  Sketch generation. Local inference defaults to the server's `max_num_seqs`
  (16 for Muse Glimmer), capped by `--workers`. API completion defaults to
  the Sketch concurrency. One theorem holds one worker throughout.
- Both overlap and `--staged` work with API Sketch and local completion.
  A local **Sketch** profile needs `--sketch-concurrency 1` and uses staged
  scheduling.

The prover starts after a timeout, when Isabelle rejects a step of the Sketch, and
when Sledgehammer breaks off at a gap that nothing else closes. The run summary
reports the three separately: how many Sketches of each kind the prover
completed, and what its attempts achieved.

Each timed-out block or rejected step gets a local attempt. A rejection by Isabelle or the
safety guard allows one Feedback Repair with the rejected code and diagnostic. Checked
local progress is preserved across subsequent gaps. A full proof attempt
remains available. All attempts and checks on a theorem share
`proof_completion_timeout_s` (900 seconds by default). The wait for a free
request does not count, so a busy GPU makes the run longer without taking
time from a theorem. Set `feedback_repair_enabled` to `false`
to skip feedback. See [native settings](../pipeline/hol_light_to_isabelle/babel_formal_pipeline/v2_dsp/README.md#proof-completion-and-time-budgets).

## Resuming and comparing runs

Samples with the same dataset and seed now use prefixes of a fixed
permutation. A larger run starts with the largest compatible saved cohort,
including a legacy `sample.json`. A cohort drawn from a different number of
targets does not count as compatible. A saved sample keeps its targets, and
their records follow the current extraction. The run stops with a message if
a saved target is no longer extracted.
Different counts, seeds and datasets have separate directories. Keep the
lab's original `eval/results/` files. Markdown reports alone cannot restore
Sketches or checked proofs.

- The runner first looks for the matching baseline Sketch. It checks the
  input, theorem, prompt version and contents, model profile, sample index
  and guard version. An answer that the guard refused counts as a completed
  generation. A request without a visible answer can be retried.
- A first comparison checks the same Sketches with completion enabled so
  Isabelle can capture the failed proof state. Native-only verdicts cannot
  satisfy the completion cache. Within a mode the runner also reuses
  compatible completed checks, including genuine proof failures. The check
  identity covers the actual generated Sketch, native adapter, Isabelle
  settings, environment, checker and completion profile. A change to any
  of these may require new verification even when the Sketch is reusable.
  Context preparation still validates current sources and prepares shared
  Isabelle dependencies. Compatible per-target context checks can be reused.
- With two compatible results already saved in the same mode, increasing
  the count to 50 needs 48 new Sketches and proof checks. Use `--no-resume`
  to regenerate the selected mode on the frozen sample.
- Baseline files remain in `expand/`. Local Muse Glimmer uses
  `expand/proof-completion-muse-glimmer-xhigh/` with separate Sketch history,
  verified proofs, outcomes, and logs. Local Qwen4 keeps
  `expand/proof-completion-qwen4-xhigh/`. The shared Sketch model uses
  `expand/proof-completion/`. Other completion profiles have a profile
  digest suffix. `--export-theories` uses the selected mode.
- The summary and failure report live under `eval-res/` and `eval-res/failure/`
  with the same suffix. The paired result uses only identical Sketches with
  matching native settings from the same count and seed. Native passes
  within the completion run are counted separately. The usage table covers
  the new requests only. Its cache column counts the input tokens that the
  provider read from its prompt cache. The failure report distinguishes the unresolved command,
  original timeout and each repair attempt. Only full theorem closure
  contributes to the verification rate.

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

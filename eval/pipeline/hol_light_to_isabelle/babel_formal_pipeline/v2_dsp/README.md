# Isabelle2026 native DSP backend (default)

Native defaults and supplied configs use `hammer_timeout_s=60`,
`preplay_timeout_s=20`, `step_timeout_s=20`, and `reconstruction_timeout_s=60`. The optional heuristic allowance
is therefore 40 seconds per gap. Explicit settings in a lab `.local.json` take
precedence over runtime defaults.

`hammer_timeout_s` is the search time that Sledgehammer gets. After the search
it replays the found proofs in up to three groups, each limited by
`preplay_timeout_s`. The checker therefore stops a Sledgehammer call after
`hammer_timeout_s + 3 * preplay_timeout_s`, which is 120 seconds by default.
An earlier stop would discard proofs that were already found. Heuristics leave
this much time for the call within `target_timeout_s`.

Checker p15 caps optional heuristics at twice the step timeout per gap, reserving
the remaining search for native Sledgehammer. Reports distinguish its actual
first subgoal from discarded heuristic states. Most-match now retrieves bounded
masked imported signatures; see its [focused compactness retry](../../most_match_pipeline/README.md#review-of-commit-4d53634-compactness-premise-and-imported-references).

Native checker p14 extends terminal-method recovery to local `by` timeouts.
It discards the timed-out attempt, skips optional heuristics for that repair,
and runs bounded Sledgehammer from the original proof state. Structural-command
and whole-target timeouts still fail, and external interrupts propagate.
The original sketch is retained; only successfully executed replacements enter
the completed proof. `terminal_method_timeouts` and `repair_reason` distinguish
these events from candidate timeouts and ordinary method failures.
See the [focused compact_canon_qfree retry](../../most_match_pipeline/README.md#review-of-commit-ea7bb55-compact_canon_qfree).

`v2_dsp/` is the default for Babel Formal, Hundred Theorems and most-match. The original
DSP/PISA/Isabelle2021 implementation is preserved separately in
[`v2_dsp_pisa/`](../v2_dsp_pisa/README.md), including its copied upstream checker
and recent runtime fixes. `v2_itpeval/` still uses Isabelle2024.

The native command-line tools default to HOL Light proof directly to Sketch.
Use `--records` with the runner. Saved mathematical Draft to Sketch remains
available with `--drafts` (which selects Draft mode) or `--sketch-source draft`.
API and Qwen/vLLM inference are unchanged. Generic `--input` paths default to
direct; old saved Draft artifacts need the explicit Draft mode. Low-level Python
API defaults remain compatible with existing callers.

## Sketch rules

The Sketch prompt describes kinds of mistakes, not single proofs. Its rules come
from the 60-target Hundred Theorems run with seed 42, where 34 targets were
verified. The 26 failures form three groups:

| What went wrong | Targets | Section of the prompt |
|---|---|---|
| The proof stops where search never helps: a tactic of another prover, a guessed fact, a malformed local statement, a keyword as label, a wrong instantiation, or a case premise assumed again | 10 | How the proof is checked; Context, methods and facts |
| The claim says something else than intended, because its type stays open or a bound variable hides an outer one | 8 | Statements and types |
| The gap needs more than one small step: equality of sets or functions, sums, derivatives, limits, or a recursive function | 8 | What to leave to search |

Length makes all three more likely. The failed Sketches have a median of 119
lines, and the original Isabelle proofs of the same targets have 22. The earlier
prompt asked for one claim per source step and a local proof of each helper. The
Sketch now uses an Isabelle fact where one gives the step, and leaves a gap for a
helper that the theory probably contains. Search sees the whole preceding theory,
including lemmas that the prompt does not show.

When you add a rule, name the kind of mistake and not the theorem. A unit test
checks that no rule names a target and that the rules stay short.

The Sketch prompt for a saved Draft uses the same rules. Only the section about
the HOL Light source differs, because a Draft takes its place. The
[Draft experiment](../../../../sampled_evaluation/README.md#comparison-experiments)
compares the two.

## Verification

There is **no separate replay verification** in either DSP backend. Native
Isabelle2026 executes the selected Sketch, tries DSP-style heuristics at gaps,
then calls Sledgehammer and executes its reconstructed commands. Success requires
complete target closure, an admissible completed proof, the matching request
identity, and a successful native process exit. Sledgehammer's internal preplay
is still part of proof search; it is not a second whole-proof verification stage.

Since p13, the checker also tries bounded local search when a terminal `by` command fails
with an ordinary method-application or incomplete-proof error. It starts from
the unchanged saved state and must close that local obligation before continuing.
Syntax/type/name errors, structural failures, rejected methods, nonterminal
source-command timeouts, whole-target deadlines and interrupts are not repaired.
Local terminal-method timeouts use the p14 recovery policy above. Original commands and checked replacements remain
traceable; `terminal_repair_attempts` / `terminal_repair_successes` distinguish
this path from explicit `sledgehammer` gaps. The completed proof contains only
the successful replacement. See the [most-match failure review and focused retry](../../most_match_pipeline/README.md#review-of-commit-852f31b-finite_subset_instance).

`verified` and `prove_success` describe this one native job;
`verification_method` is `isabelle2026_native_completion`. There are no new
`native_replay` or `replay_verified` fields. `prove.jsonl` and `verified.jsonl`
store the same completed result. `--skip-prove` and `--replay-only` are removed.
Use `--skip-sketch` to check a saved Sketch without model calls.

Isabelle judges the form of every Sketch, so a malformed one fails there with
Isabelle's own message. The Python code only runs a small safety guard first. It
refuses an empty answer, `sorry`, `oops`, new axioms or declarations, and embedded
ML code, because those could make a proof pass without proving anything.

Earlier masked helpers are admitted background. The selected theorem and its
new intermediate claims must be proved with `quick_and_dirty` and `smt_oracle`
disabled. Context guards reject direct self-import, inherited target theories,
and previously available target/later facts. Removing replay does not remove
these checks or the checked reconstruction of each Sledgehammer result.

## Proof completion and time budgets

The native checker gives each reconstruction candidate 60 seconds by default.
Set `reconstruction_timeout_s` to a positive number for a different limit, or to
JSON `null` to let it use the remaining `target_timeout_s` budget. The Hammer,
preplay, and ordinary Isar step budgets are configured separately.

Proof completion is off by default. Add `--proof-completion` to the DSP
runner, context workflow, sampled evaluator or standalone Prove to use
[local Qwen4 xhigh](../../../../../vllm/README.md#local-qwen4-proof-completion).
Set `--completion-llm-config PATH` to select a different profile, or
`--completion-llm-config sketch` to share the Sketch model in a joint run.
Standalone Prove accepts `--llm-config PATH` as an alias. The
`--completion-concurrency` option sets a separate request limit.

After a recorded Hammer or reconstruction timeout, Isabelle reports the exact
source command, checked prefix, subgoals, and local facts when available.
The model gets one local attempt for each distinct timed-out obligation.
If Isabelle rejects that fragment, Feedback Repair sends the rejected code,
the diagnostic, and any available command, goals, assumptions and chained
facts to the same model once. A fragment that the safety guard refuses
gets the guard's error instead. The retry replaces the entire fragment
at the original boundary. The inner failure state is diagnostic only.
API failures, worker failures and errors outside the patch skip this retry.

When a patch closes its obligation, Isabelle continues through the remaining
Sketch. A later timeout starts a new local attempt using the checked prefix,
including previous successful repairs. If local completion fails or there
is no usable site, the model can still attempt one full proof. Set
`feedback_repair_enabled` to `false` in the native JSON config to run
the previous local and full completion policy. Its default is `true` and
it takes effect only with `--proof-completion`.

In `proof_completion.attempts` the scopes are `local`, `feedback_repair` and
`full`. A `local_closed` result means the worker reached another gap.
Only closure of the entire theorem and its scopes earns `verified`.
The initial failure and last unresolved native obligation are recorded
separately. A feedback command line is relative to the rejected fragment,
while `sketch_line` refers to the original Sketch.

`proof_completion_timeout_s` defaults to 300 seconds per Sketch for all
fallback model calls and Isabelle checks combined. Each initial local
attempt can use up to half the original budget. A feedback retry can use
up to half the remaining time. Full completion can use the rest.
Advancing to a later obligation does not reset the timer.

## Lab setup

Use the main Python 3.10 environment on Linux. Install the released Isabelle2026
at `itpeval/_toolchains/Isabelle2026/` under the repository. This backend does not
require PISA, sbt or a separate Java server. Its source checks remain pinned to
Isabelle2026, and its settings, heaps and temporary files stay under
`itpeval/.runs/isabelle2026-native/`.

```bash
cd /data/not_backed_up/yxu209/itpeval-modify
python -m pip install -r requirements.txt
```

`eval/configs/hol_light_to_isabelle/v2_dsp.example.json` and
`v2_dsp_2026.example.json` select native Isabelle2026. The existing
`v2_dsp_2026.local.json` is also supported. Old configurations automatically gain
the verified missing import qualifications. A legacy `replay_timeout_s` field is
ignored for compatibility; it does not enable replay.

Keep `base_session` as `HOL`. Do not use `HOL-Analysis` or a complete AFP target
session as the parent to work around missing imports: that may import the proof
being evaluated. The configuration qualifies only original theory basenames:

| Original import | Owning session and theory |
| --- | --- |
| Lebesgue_Measure | HOL-Analysis.Lebesgue_Measure |
| Tagged_Division | HOL-Analysis.Tagged_Division |
| Euclidean_Algorithm | HOL-Computational_Algebra.Euclidean_Algorithm |
| Primes | HOL-Computational_Algebra.Primes |
| Lattices | HOL.Lattices |
| Boolean_Algebras | HOL.Boolean_Algebras |
| Angles | Triangle.Angles |
| Square_Matrix | Cayley_Hamilton.Square_Matrix |
| Old_Datatype | HOL-Library.Old_Datatype |
| Nat_Bijection | HOL-Library.Nat_Bijection |
| Gauss | HOL-Number_Theory.Gauss |
| Complex_Transcendental | HOL-Analysis.Complex_Transcendental |
| Summation_Tests | HOL-Analysis.Summation_Tests |
| Liouville_Numbers_Misc | Liouville_Numbers.Liouville_Numbers_Misc |
| Sigma | Perfect-Number-Thm.Sigma |
| MoreGraph | Koenigsberg_Friendship.MoreGraph |
| Gamma_Function, Lebesgue_Integral_Substitution, Homeomorphism, Derivative, Linear_Algebra | HOL-Analysis |
| Newman_Ingham_Tauberian, Prime_Counting_Functions | Prime_Number_Theorem |
| Algebraic_Integer_Divisibility, Complex_Lexorder, Misc_HLW, More_Min_Int_Poly, More_Polynomial_HLW, More_Multivariate_Polynomial_HLW, More_Algebraic_Numbers_HLW | Hermite_Lindemann |
| Periodic, Square_Integrable, Confine, Fourier_Aux2 | Fourier |
| Prime_Harmonic_Misc, Squarefree_Nat | Prime_Harmonic_Series |
| Complex_Axial_Symmetry | Morley_Theorem |
| Polygon_Splitting, Elementary_Triangle_Area | Picks_Theorem |
| Miscellany, Metric | Tarskis_Geometry |
| Paths, Derivs, Integrals, General_Utils | Green |
| Dirichlet_Product, Multiplicative_Function | Dirichlet_Series |

The last rows name only the session, because the theory keeps its name. No
target needs `Linear_Algebra` or the last three sessions yet, because their
topics have no pair.

128 Hundred Theorems contexts need AFP theories, from the sessions
`Algebraic_Numbers`, `Cayley_Hamilton`, `E_Transcendental`, `Fourier`,
`Hermite_Lindemann`, `Koenigsberg_Friendship`, `Liouville_Numbers`,
`Morley_Theorem`, `Perfect-Number-Thm`, `Pi_Transcendental`, `Picks_Theorem`,
`Polynomial_Interpolation`, `Pratt_Certificate`, `Prime_Harmonic_Series`,
`Prime_Number_Theorem`, `Symmetric_Polynomials` and `Triangle`. Install the **full AFP
source archive for Isabelle2026** using the supplied Python 3.10 script:

```bash
python -m eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.prepare_afp \
  --expected-root "$PWD" \
  --config eval/configs/hol_light_to_isabelle/v2_dsp_2026.local.json
```

The installer downloads the [official dated release](https://isa-afp.org/release/afp-2026-10-26.tar.gz),
pinned to SHA-256 `7f48e3fc3dc823a30149a90fa4a614ed53be175273971f4923debb9457fa60e4`.
It verifies the archive checksum and `AFP_VERSION=2026`, extracts all sources to
`external/afp-2026/`, then adds `external/afp-2026/thys` to `session_roots` in the
requested config. Other settings and roots are preserved. The tracked local
config already contains that portable path; run the installer on the lab before
preflight. It does not install Isabelle or build AFP sessions.

The cache is `itpeval/.downloads/afp-2026-10-26.tar.gz`; `--archive` can supply an
already downloaded copy with the same checksum. Reruns reuse a validated install
without duplicating roots. Existing unmanaged directories are never replaced;
choose another `--destination` if necessary. Sources, archive and installation
manifest remain repository-local and Git-ignored. No global Isabelle settings
are changed. The dated release avoids silently switching to a future AFP version.

The 24 `Set` contexts and the `Ramsey` context receive status
`unavailable_context` (displayed as **unavailable context**). Isabelle already
loads both theories with their proofs, `Set` through Main and `Ramsey` through
the target's own import of `HOL-Library.Ramsey`.
Preflight lists them separately and does not launch a native job for them.
They remain in the 516-candidate denominator and are never counted as passes.
The 128 AFP-dependent contexts receive normal native checks after installation;
missing AFP is still a dependency error, not an unavailability marker.

## One consolidated preflight: all 516 contexts

After activating the main environment and preparing Isabelle/AFP:

```bash
cd /data/not_backed_up/yxu209/itpeval-modify
PIPE=eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp
CFG=eval/configs/hol_light_to_isabelle/v2_dsp_2026.local.json

python -m "${PIPE}.lab_preflight" \
  --expected-root "$PWD" \
  --config "$CFG" \
  --dataset both \
  --all-targets \
  --expected-contexts 516
```

Use the actual repository-local AFP root. Omit `--afp-root` if it is already in
`session_roots`. Without AFP, you can still run the command without that option;
its 128 dependent contexts will report missing dependencies. A supplied nonexistent
root is a setup error and blocks native execution.

The full run has **547 checks**: selection, metadata, infrastructure, import heaps, the
repaired ML fixture, 23 proof/search controls, three fixed real-theorem proofs, and all
**163 Babel + 353 Hundred contexts**. No LLM calls are made. These checks establish
context and backend readiness, not successful proofs of every dataset theorem.

`--expected-contexts 516` detects accidentally restricted or changed input scope.
Add `--plan-only` to inspect the full selection without Isabelle or output writes.
Omitting `--all-targets` selects 58 representative contexts across 55 topics.

The import heaps share one time limit, `dependency_timeout_s` (two hours by
default). Finished heaps are kept, so a second run continues where the first
one stopped.

Each invocation writes a new directory under
`eval/preflight_results/isabelle2026/<UTC-timestamp>-<run-id>/`, including:

- `report.json` and `summary.md` with all check outcomes;
- `checks.jsonl` with one bounded payload per check;
- `metadata.json`, `logs.jsonl` and `unavailable_contexts.json`.

There are at most six tracked files, each capped at 32 MiB. Full inputs, results,
and runtime logs stay in ignored `itpeval/.runs/preflight/`; no ZIP is generated.
See [report storage and rejected-push recovery](../../../../preflight_results/README.md)
for bounds and the command to compact existing runs safely.
Independent failures do not stop the
remaining checks; an infrastructure failure blocks dependent checks explicitly.
Exit status is 0 when backend controls and available dataset checks pass, 1 for
failures or an entirely unavailable selection, or 130 for interruption.
`contexts_ok` covers available dataset checks. `full_context_coverage` stays false
when any context is unavailable/blocked or unreported; a green readiness result
never means all 516 contexts passed. `context_counts` reports selected, reported,
passed, failed, blocked and unavailable counts separately. The full run retains
547 report entries, with 25 marked unavailable and 491 normal context checks.

```bash
git add eval/preflight_results/isabelle2026/<run-id>
# Commit and push using your normal workflow.
```

## Context repairs after the November 2 preflight

The report committed in `fabeacf1` had 41 context failures in three topics; all
backend controls passed. See [the diagnosis and fixes](PROVER_REVIEW.md).
The native checker now stages the pinned AFP `bertrand.ML` companion in each job,
uses that job's master directory, and allows legitimate earlier scoped helpers
whose basenames recur later. The selected target and inherited-theory guards remain.

`context_step_timeout_s` defaults to 120 seconds for trusted context initialization,
including the Bertrand ML calculation. Generated proof steps retain the separate
10-second `step_timeout_s`. Both are bounded by `target_timeout_s`.

Hundred extraction now uses `hundred_theorems_repair_p3`, preserving `setup_lifting`
after masked typedef proofs. Run the full preflight command above **without
`--input`** to use freshly extracted contexts. For experiments reading old Polynomial
JSONL, re-extract those records and regenerate their dependent Draft/Sketch files;
old contexts receive an explicit re-extraction error. Other unchanged contexts
can retain their saved artifacts. No old preflight outcome has been relabeled.

## Running experiments

Use each dataset's `v2_dsp.run` / `run_babel` / `run_hundred` entry point and the
2026 config. `--sketch-source draft --drafts <drafts.jsonl>` consumes saved Drafts;
`--records <records.jsonl>` uses the default direct mode. The explicit
`--sketch-source hol-light-proof` flag is optional.
Normal runs check native capabilities and each context before making model calls.
`--dry-run` previews the chosen prompt without inference or native execution.

Native output paths remain `v2-dsp-isabelle2026/{draft,direct}/<profile>/` under
the dataset's result root. PISA uses `v2-dsp-pisa-isabelle2021/` and a distinct
artifact schema. Saved 2026 Sketches can be rechecked without regenerating Drafts.
Checker `dsp_isabelle2026_native_p7` invalidates old verification caches; historical
reports and model outputs are not rewritten.

See [review and fixes](PROVER_REVIEW.md). Offline tests use explicit fake
transports; the updated ML fixture and real dataset dependencies still require
execution on the Linux lab installation.


## Parallel builds and the most-match dataset

The native runner, standalone Prove stage and lab preflight accept `--workers`
(1–60), `--threads-per-worker` (defaults to 1 with parallel workers) and
`--memory-per-worker-gb` (default 4). CPU affinity and available memory cap the
effective worker count. The native adapter is compiled first, and then one heap for
each set of original imports. Up to eight heaps build at the same time, with eight
threads each (`--dependency-jobs`, `--dependency-threads`). Complete library sessions
such as HOL-Analysis are not built, because no worker loads them. Every
target/sample gets its own directory, session and process
group. Shared reports/results are written by the coordinator only.

All heap jobs of one build share one Java process. It gets 4 GB for each job,
because Isabelle's own limit of 4 GB in total is too small for eight sessions based
on HOL-Analysis. The heaps are built with `pide_reports = false`: this markup is only
for the Isabelle editor, and it filled that memory. If Java still runs out of memory,
the build stops at once. Finished heaps are kept, so run the same command again with
fewer `--dependency-jobs`.

`--dataset most-match` selects the separate new dataset in the shared lab
preflight. It routes to its own import config, bounded references and report
folder; `--dataset both` continues to select only Babel/Hundred. See the
[most-match instructions](../../most_match_pipeline/README.md) for commands,
coverage and resource requirements. Existing serial commands remain valid.

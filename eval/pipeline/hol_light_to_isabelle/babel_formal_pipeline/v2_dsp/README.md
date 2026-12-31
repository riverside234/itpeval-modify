# Isabelle2026 native DSP backend (default)

## Search at a gap

At each `sledgehammer`, and at each `by` that does not close its goal, the worker
tries these steps in order. The first one that works ends the search.

1. **Fixed proof methods** such as `auto` and `linarith`. They run at the same time on
   the threads of the job, 1 second each.
2. **Facts that fit the goal** ([dsp_rules.ML](native/dsp_rules.ML)). Sledgehammer
   picks facts by the constants that they share with the goal, and often misses the
   one that applies. The worker looks at the form of the goal instead:
   - *A chain of rules*, 4 seconds. It takes the rules whose conclusion fits the
     goal, proves their premises with simple methods, and goes on with the premises
     that stay open, up to three rules deep. It always continues where the rule is
     closest and the open premises are smallest. Rules that only take an expression
     apart do not count, so one chain can prove that a long expression is
     continuous. An equivalence is a rule in both directions.
   - *`auto` and `fastforce` on other forms of the goal*, 3 seconds. One form has all
     that the proof has established so far, because a Sketch often forgets to pass one
     of its own claims.
   - *One equation*, 7 seconds. It must fit a part of the goal, and `auto` gets it as
     an extra rewrite rule. An example is `card_image`. Definitions come first, then
     the equations about rare constants.
3. **The slow fixed methods**: those that ran out of time in step 1 get 4 seconds.
4. **Sledgehammer**, 120 seconds. It also gets the rules that fit the goal. With two or
   more threads it stops at the first proof that Isabelle has replayed. The option
   `minimize` is off, because it runs the provers and the replay again for each fact of a
   proof. It is on only in a second call, for proofs that Isabelle could not replay.
5. **Step 2 again**, if Sledgehammer finds nothing. The chain goes on for 12 seconds
   from where it stopped, and the equations go on for 6 seconds.
6. **A second round.** `auto` simplifies the goal with the definitions of its
   constants, and steps 1 to 5 run on the goals that are left.

Steps 2 and 5 look at several forms of the goal: as it is, with all assumptions of the
enclosing blocks, with the definitions unfolded, also those inside other definitions,
and as `simp` leaves it. A Sketch often forgets to pass an assumption or to unfold a
constant. A rule also fits when one value differs, such as the value of an integral.
The equation of the two values then becomes a premise of its own.

Measured on 88 gaps of the n180 run that no fixed method closes, with four threads:
step 2 proves 62 of them, half of these within 0.4 seconds, and step 5 proves 5 more.
On 159 other gaps, which were not used for tuning, the chain alone proves 97.
On 19 gaps that need Sledgehammer, it found the same 17 proofs without `minimize`, in
271 seconds instead of 400.

The exported diagnostics contain the goal of a failed gap. A line
`open type: 'a` below it means that the claim left its type open, so it says more
than intended and often has no proof. `search_summary` contains the seconds of each
step, and `hammer_success_seconds` how long each successful Sledgehammer call took.

### Repairs

A `by` that leaves goals is not wasted. Its methods run again as `apply`
commands, and steps 1 to 5 continue from the goals that they left. If that
fails, all steps start again from the original goal. A `by` that runs out of
time, or that names an unknown fact, counts as a gap as well. The facts that it names
become premises for the search.

Five other mistakes of a Sketch do not end the proof. Isabelle checks the changed
command like any other, and the completed proof contains it:

| Mistake | Repair |
|---|---|
| `using`, `from`, `with` or `unfolding` names a fact that does not exist, or its `OF` does not fit | Drop the fact, or use the facts that it names without the attribute |
| One of these four commands breaks off, for example because `unfolding` with an equation such as `x = f x` never ends | Drop its facts. The search can still find them |
| Inside an `obtain`, `that` is the rule of the `obtain`, but the Sketch means the assumption of the `if` around it | Add this assumption as a literal fact |
| `define g where "g x = ..."` without `for x` holds for one `x` only | Add `for x` |
| A `have`, `show` or `obtain` leaves a type of numbers open, as in `0 \<le> mangoldt d`, and has no general proof. Sledgehammer gets a quarter of its time to look for one | Start again from the claim with a number type of the target, as in `(0 :: real) \<le> mangoldt d` |

### When Isabelle breaks off

Isabelle reports `Interrupt_Breakdown` for an interrupt that is neither a stop nor a
timeout, for example if a step has used up the memory or the stack. In the n325 run it
ended Sledgehammer twice, after 187 and 191 seconds, so shortly after its limit of 180
seconds. The search treats it like a method that fails. After a breakdown of Sledgehammer
the other methods of the list above follow, as after its timeout. A `by` that breaks off
is a gap.

The third breakdown in a theorem ends its search, because the memory is then a real
problem. Methods that run at the same time count once. Any other command of the Sketch
that breaks off ends the proof at once. Stops and time limits work as before.

A theorem that fails this way has the failure category `interrupt_breakdown`, also in
the experiments without search. `breakdowns` in `search_summary` counts the steps that
broke off, also for theorems that passed. The [prover](#proof-completion-and-time-budgets)
starts only if Sledgehammer broke off and its gap stayed open.

### Time limits

| Setting | Default | Limits |
|---|---:|---|
| `step_timeout_s` | 20 | one command of the Sketch. The limits of the fixed methods follow from it. |
| `hammer_timeout_s` | 120 | the search of the external provers |
| `preplay_timeout_s` | 10 | each method that replays a found proof |
| `reconstruction_timeout_s` | 60 | the final run of the proof that was found |
| `target_timeout_s` | 1200 | the whole theorem |

Sledgehammer divides its time into slices, one prover setting per slice. Isabelle
fixes their number for the threads of the computer that compiled HOL, which gave
each prover 0.3 seconds in a job with one thread. The worker sets the number itself,
so that a slice lasts 2.5 seconds. Each thread runs its own slices, so four threads
try four times as many prover settings as one. In 120 seconds they try nearly all that
Isabelle has, so a longer `hammer_timeout_s` would add little. In replays of 60 Sketches
of the n180 run, 33 of the 34 calls that found a proof ended within 63 seconds, and the
longest took 107.

Replays can continue after the search time. A call is stopped after
`hammer_timeout_s + 6 * preplay_timeout_s`. The earlier steps leave Sledgehammer its
search time and one reconstruction within `target_timeout_s`.

The worker is the ML code in `native/`. Each job loads it itself, so a change to it
does not rebuild any heap. Only a change to `native/DSP_Native.thy` does.

## Earlier changes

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
from three Hundred Theorems runs with seed 42. The first, with 60 targets, showed two
kinds of mistakes that search cannot repair:

- a tactic of another prover, a guessed fact, a malformed local statement, a keyword
  as label, a wrong instantiation, or a case premise assumed again;
- a claim that says something else than intended, because its type stays open or a
  bound variable hides an outer one.

The second, with 100 targets, verified 61. The first step that fails ends a proof,
so each of the 39 failures has one cause:

| What went wrong | Targets | What changed |
|---|---:|---|
| The gap is one or two library facts away: index sets that differ by zero terms, integrability or a limit of a compound expression | 19 | Prompt: name the rule for each step of a sum, and take compound expressions apart. Search: facts that fit the goal, and more time for each prover |
| The gap is the theorem itself, or most of its proof | 9 | Prompt: search cannot find the target, so write out its argument |
| A `by` did most of the work, and the search started again from the original goal | 6 | Search: continue from the goals that are left |
| The proof stops where search never helps | 4 | Prompt: labels end with a digit, `linarith` takes no facts, and the same name can mean another constant |
| The claim left its type open, so no known fact fits | 1 | Prompt: give a type to functions with an open result type, too. Diagnostics: name the open type |

The third, with 180 targets, verified 135. The 45 failures:

| What went wrong | Targets | What changed |
|---|---:|---|
| The gap is one to three library facts away | 18 | Search: chains of rules, single equations, other forms of the goal, and a second round |
| The gap is most of the proof | 7 | Prompt: a gap is one small step from at most three facts |
| The model gave up, or left the goal itself as the gap | 7 | Prompt: always return a whole proof. [Context](../../context_helpers/README.md): show the definitions and facts that were missing |
| A fact with an unknown name or a wrong instantiation, or broken syntax | 5 | Search: drop such a fact. Prompt: instantiate by name, and put sums and integrals in parentheses |
| `that` inside an `obtain` is not the assumption that the Sketch means | 5 | Prompt: label the premises of a local lemma. Worker: add the assumption |
| The claim left its type open | 3 | Prompt: check the type of every claim before answering. Worker: try a number type of the target |

Few and easy gaps matter most. In this run, 95 of the 103 Sketches with at most one gap
passed, but only 4 of the 23 with seven or more. The prompt therefore asks for the
shortest sound proof. It prefers a likely method over a gap, because search takes over
where the method stops. Search sees the whole preceding theory, including lemmas that
the prompt does not show.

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

Since p13, the checker also tries bounded local search when a terminal `by` command fails.
Since p17 it starts from the goals that the method left, and only then from the unchanged
saved state. Since p18 a wrong name in the method counts as a gap, too, and the
[repairs above](#repairs) cover wrong facts. The search must close the local obligation
before continuing. Wrong statements and types, structural failures, rejected methods,
nonterminal source-command timeouts, whole-target deadlines and interrupts are not repaired.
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
[local Muse Glimmer 1.5 30B](../../../../../vllm/README.md#local-muse-glimmer-proof-completion).
Set `--completion-llm-config PATH` to select a different profile, or
`--completion-llm-config sketch` to share the Sketch model in a joint run.
Standalone Prove accepts `--llm-config PATH` as an alias. The
`--completion-concurrency` option sets a separate request limit.

The prover starts in three cases. Any other failure, such as a Sketch that the
safety guard refuses, does not start it.

- **Timeout:** a Hammer or reconstruction timeout leaves a gap open, or the
  time for the whole check ends there. The trigger is `hammer_timeout`,
  `reconstruction_timeout` or `target_timeout`.
- **Rejected step:** Isabelle refuses a step of the Sketch
  (`sketch_step_failure`), and the search cannot go on without it. The trigger
  is `rejected_step`. A failed `by`, `using` or `unfolding` is not such a step,
  because the search takes over there.
- **Breakdown of Sledgehammer:** Sledgehammer [breaks off](#when-isabelle-breaks-off)
  at a gap, and no other method closes the gap. The trigger is `hammer_breakdown`.
  The third breakdown in a theorem and one in another command, such as `apply`, do
  not start the prover.

The worker reports the source command, the checked proof before it and the
rest of the Sketch. It adds the goals with their types, the variables, the facts
of the proof so far with their names, and about 40 library facts near the goal.
These are the rules and equations that match the goal and the first facts of
Isabelle's own relevance filter. The later searches at the same gap do not hide
the timeout or the breakdown. The request also shows why the step's own method
failed and which goals plain `auto` or `simp` left open. These often name the
missing case or side condition.

The prover's system prompt (`proof_completion.py`) shares the Sketch prompt's
rules on facts, types, proof states and the steps that search does not find.
It leaves out the rules about gaps and adds what is different here. Nothing
repairs the prover's text. At a gap the usual methods have already failed on
the whole step. Facts passed with `using` are premises of the first method.

Its rules on single steps come from the saved n60, n100 and n180 Sketches.
Isabelle rejected about 150 of their 3,000 explicit `by` steps, and search
repaired most of these. A prover has no such help: at this rate a proof with
14 steps passes only half the time. So the prompt asks for alternative
methods in each step. Nearly half of the rejected steps were `simp` or `auto`
calls that left a goal. In about half of these the same expression stood there
in two forms, and in a quarter a small side condition or an edge case was
missing.

The user prompt starts with the target's own material, which is the same for all
attempts, so the provider can read it from its cache. The open step and the
task come last.

What a local attempt replaces after a rejected step depends on the step:

- A step that should prove an open goal, such as `proof (rule impI)`, goes
  together with its whole subproof, up to the matching `qed`. The replacement
  must prove the goal, as at a gap.
- Any other step, such as a `have` with a type error, a `show` that fits no goal
  or a `qed` that comes too early, is a command of a block. The replacement is
  one or more commands, and the rest of the Sketch must fit them. A corrected
  claim can come without a proof. Then the Sketch's own proof of the claim runs,
  with the usual search.

Sometimes the cause is not the rejected step but a claim around it that leaves
its type open. A fact about real numbers does not fit such a claim. The search
then goes back to the claim and tries it with a number type, as it does for a
gap that stays open. This happens in every run, also without the prover.

In batch mode Isabelle notices a `show` that fits no goal only after the
proof of the claim. The worker checks it at once, as the editor does. This
saves a search that cannot help.

The model gets one local attempt for each distinct open or rejected step.
If Isabelle rejects that fragment, Feedback Repair sends the rejected code,
the error, the command that failed, and the goals and further facts at that
point to the same model once. A fragment that the safety guard refuses
gets the guard's error instead. The retry replaces the entire fragment
at the original boundary. The inner failure state is diagnostic only.
API failures, worker failures and errors outside the patch skip this retry.

When a patch closes its obligation, Isabelle continues through the remaining
Sketch. A later timeout or rejected step starts a new local attempt using the
checked prefix, including previous successful repairs. If local completion fails or there
is no usable site, the model can still attempt one full proof. It then sees
the accepted part with the proofs that search found, the rest of the Sketch,
and the last replacement with its error. Set
`feedback_repair_enabled` to `false` in the native JSON config to run
the previous local and full completion policy. Its default is `true` and
it takes effect only with `--proof-completion`.

In `proof_completion.attempts` the scopes are `local`, `feedback_repair` and
`full`. A `local_closed` result means the worker reached another gap or
rejected step. Each attempt has its own `trigger`. The `trigger` of the whole
report is what stopped the Sketch first. The run summary counts the Sketches by
it and keeps timeouts, breakdowns and rejected steps apart.
Only closure of the entire theorem and its scopes earns `verified`.
The initial failure and last unresolved native obligation are recorded
separately. A feedback command line is relative to the rejected fragment,
while `sketch_line` refers to the original Sketch.

`proof_completion_timeout_s` defaults to 900 seconds per Sketch for all
fallback model calls and Isabelle checks combined. Each initial local
attempt can use up to half the original budget. A feedback retry can use
up to half the remaining time. Full completion can use the rest.
Advancing to a later obligation does not reset the timer. The wait for a
free request does not count, and `queue_s` reports it. A local attempt needs
time for its request, for the start of Isabelle and for the search in the
rest of the Sketch. For the theorems that failed in the n180 run, a Sketch
request took 81 seconds at the median and up to 159. A check with nothing to
search took about a minute on the lab, and up to four under load. A budget of
300 seconds would leave 150 for all of this.

Every job ends by itself shortly before its deadline. It then reports the gap
that it was working on, so an accepted replacement is not lost when the time
runs out later in the Sketch. If little time is left for a gap, the fast
methods still run first, and most of the time stays for Sledgehammer.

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
(1–60), `--threads-per-worker` (defaults to `threads` in the config, which is 4) and
`--memory-per-worker-gb` (default 4). CPU affinity and available memory cap the
effective worker count. The number of threads stays the same, so that every run
searches in the same way. For example, 128 CPUs allow 32 workers with four threads
each. The native adapter is compiled first, and then one heap for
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

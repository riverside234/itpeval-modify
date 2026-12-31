"""Let a model go on where the search ran out of time or broke off, or where Isabelle rejected a step.

It has a time budget of its own.
"""

from __future__ import annotations

import asyncio
from contextlib import contextmanager
from dataclasses import replace
import re
from threading import BoundedSemaphore
import time

from eval.pipeline.inference.client import visible_text
from eval.pipeline.proof_transfer.llm import async_draft_model, call_draft_model

from ..common import prompt_hash
from ..prompt import Prompt
from ...context_helpers.prompts import BUNDLE_FIELD, SUPPORT_TITLE, render_helper
from .input_contract import HAMMER_BREAKDOWN, REJECTED_STEP, normalize_proof
from .runtime import CANCEL_EVENT
from .sketch_prompt import OWN_STEPS, STATEMENT_RULES, fact_rules, helper_rules, proof_state_rules, section

PROMPT_VERSION = "isabelle2026_proof_completion_v6"

# The prover follows the rules of the Sketch prompt, apart from those about search: its text is checked as it
# stands, and nothing fills a gap or repairs a step.
OUTPUT_RULES = (
    "OUTPUT\n"
    "- Return only Isabelle proof text: no Markdown, prose, repeated declaration, theory header, global "
    "definition, axiom, ML or setup command, sorry, oops or admit. sledgehammer is not allowed either.\n"
    "- Always return proof text, never a refusal or an explanation.\n"
    "- Unless the task asks for commands of a block, the text is proof - ... qed, or by and one complete "
    "method, such as by (simp add: facts). Either may begin with using or unfolding. by opens no block, so "
    "nest no have, show or further tactic under it.\n"
    'Example for a step under have le1: "a * c \\<le> b * c" using ab1 c1:\n'
    "proof -\n"
    '  have s1: "c * a \\<le> c * b" by (rule mult_left_mono[OF ab1 c1])\n'
    "  show ?thesis using s1 by (simp add: mult.commute)\n"
    "qed"
)

CHECKING_RULES = (
    "HOW THE PROOF IS CHECKED\n"
    "- Isabelle runs your text from top to bottom and rejects all of it at the first step that fails. "
    "Nothing repairs a step, so one fact name that does not exist, one wrong instantiation or one method "
    "that leaves a goal open loses the whole text. A step may take at most a minute.\n"
    "- Where search could not prove a step, simp, auto, blast, fastforce, force, linarith, presburger, "
    "algebra, chains of library rules and Sledgehammer have all failed on the step as a whole. The same "
    "call fails again. Supply what search lacks: the right instance of a theorem, an intermediate claim, a "
    "witness, a case split, an induction or another form of the goal.\n"
    "- First settle the shortest sound argument. Then split it until each step is one rule, one rewriting "
    "or one routine calculation, and give each step only the facts that it needs.\n"
    "- State a claim in exactly the form in which the next step uses it. Where two forms of an expression "
    "differ in the order of terms, brackets, numerals, casts or an unfolded definition, make the equation "
    "between them a step of its own, with algebra_simps or, for nonzero denominators, field_simps. simp and "
    "auto rewrite the chained facts too, which can then no longer fit the goal.\n"
    "- simp and auto often stop at a small side goal: a term is positive or nonzero, an index is in its "
    "range, a set is finite, a function is injective. Prove these first and pass them. Give 0, the empty set "
    "and other edge cases a proof of their own where the main argument does not cover them.\n"
    "- blast is for logic and sets and hardly uses equations. metis does, from facts that you name.\n"
    "- A step that looks safe can still fail. Unless it applies a single rule, give it alternatives: by "
    "((simp add: f_def; fail) | fastforce | metis a1 b1) takes the first one that succeeds. simp and auto "
    "need the ; fail, because they also succeed when they leave a goal. Put metis or smt last: metis can use "
    "up the time, and smt ends the step when it fails. A fact name that does not exist makes every "
    "alternative fail."
)

SYSTEM_PROMPT = "\n\n".join([
    "You are a proof engineer fluent in HOL Light and Isabelle/HOL. Isabelle2026 has run a sketch of an Isar "
    "proof up to a step that automatic search could not prove or that Isabelle rejected. Do the task at the "
    "end of the request: "
    "write explicit Isabelle2026/HOL proof text that Isabelle accepts as it stands. The source, a HOL Light "
    "proof or a mathematical draft of it, shows why the theorem holds.",
    OUTPUT_RULES,
    CHECKING_RULES,
    fact_rules("give it to a method that does not need its exact form, such as metis"),
    STATEMENT_RULES,
    "STEPS TO WRITE OUT\n"
    "- Automatic methods rarely find case splits, inductions or witnesses, and they are weak on sets, "
    "functions, sums, derivatives, integrals and limits. Do that part yourself:\n" + OWN_STEPS,
    proof_state_rules("source"),
    helper_rules("source"),
])

LOCAL_RULES = (
    "- Your text stands in place of the step to replace. The proof before it has run, also the have, show or "
    "obtain that the step proves with its using and unfolding: do not repeat any of it. The sketch after "
    "the step goes on when your text has proved the goals of the step.\n"
    "- Prove the goals as they are displayed, and close the blocks that you open and no others.\n"
    "- The first method of your text receives the chained facts. The rule method must use up all of them, in "
    "their order, as its first premises, so by (rule r[OF a1 b1]) fails when a1 and b1 are chained. Write by "
    "- (rule r[OF a1 b1]) or begin with proof -: both set the chained facts aside.\n"
    "- The goal of an obtain is (\\<And>x. P x \\<Longrightarrow> thesis) \\<Longrightarrow> thesis. Begin "
    "with proof -, prove P for a witness, and end with show ?thesis by (rule that[OF ...]).\n"
    "- The facts in scope are those of the proof itself. The library facts are chosen by their form, so not "
    "all of them help, and others can be better."
)

LOCAL_TASK = (
    "TASK: REPLACE THE STEP\n" + LOCAL_RULES + "\n"
    "Return only the text that replaces the step."
)

# A rejected step that is not the proof of a goal: a claim, a case, an assumption, the end of a block.
COMMAND_RULES = (
    "- Your text stands in place of the step to replace, which is a command of a block. So the text is not a "
    "whole proof here but one or more commands, such as have s1: \"0 < f x\" by (simp add: f_def). The proof "
    "before the step has run: do not repeat any of it.\n"
    "- The sketch goes on after your text. Give it what it uses, under the same labels, and leave no block of "
    "your own open.\n"
    "- Prove each claim that you state. Only the last one can stay without a proof, where the sketch goes on "
    "with the proof of the replaced claim: search helps that proof, so do this if only the statement was "
    "wrong.\n"
    "- The goals are those of the block. A show must state one of them as it is displayed, after its variables "
    "are fixed and its premises assumed. State everything else with have.\n"
    "- Chained facts are for the first command of your text, which must then be a claim that uses them."
)

COMMAND_TASK = (
    "TASK: CORRECT THE REJECTED STEP\n"
    "- Isabelle rejected the step with the displayed error, and nothing of it was kept. Find the cause first: "
    "the syntax, the types, a name or label, the form of the goal, or the claim itself. Keep what the step "
    "is for, unless the claim is false or does not help. Leave the later steps of the sketch alone: if one "
    "of them has the same mistake, it gets a request of its own.\n"
    + COMMAND_RULES + "\n"
    "Return only the text that replaces the step."
)

FEEDBACK_RULES = (
    "TASK: CORRECT THE REJECTED REPLACEMENT\n"
    "- Your replacement of the step was rejected with the displayed error, and nothing of it was kept. "
    "Return the whole replacement again. Isabelle accepted its commands before the failed one, so keep "
    "those that still serve the proof. The commands after it have not run: look there for the same mistake.\n"
    "- Find the cause before you change the text. Do not replace a fact name that does not exist by another "
    "guess: use a displayed fact, or prove the claim in a different way. Where a method does not apply, "
    "compare the conclusion, the premises and the types of its facts with the goal and the chained facts. "
    "Where a method left goals or ran out of time, prove those goals in smaller steps. Where show does not "
    "fit, state the goal as it is displayed. If the argument itself does not work, write a different one.\n"
)
FEEDBACK_TASK, COMMAND_FEEDBACK_TASK = (
    FEEDBACK_RULES + rules + "\nReturn only the text that replaces the step."
    for rules in (LOCAL_RULES, COMMAND_RULES))

FULL_TASK = (
    "TASK: WRITE THE WHOLE PROOF\n"
    "- Write the whole proof body that continues after the proof prefix, with an explicit proof for every "
    "step, also where the sketch has sledgehammer.\n"
    "- Copy what you keep of the accepted part as it is. The rest of the sketch has not been checked and "
    "can contain further mistakes.\n"
    "- The failed step can be false, too general or out of reach of the facts before it. Then change the "
    "plan: correct the claim, add the missing premise or intermediate claim, or take another argument, and "
    "adapt the later steps. A shorter argument than that of the sketch is welcome.\n"
    "Return only the Isabelle proof body that continues after the proof prefix."
)


def completion_trigger(search, obligation, site=None):
    """Name what stopped the Sketch: a timeout or a breakdown of Sledgehammer at a gap, or a rejected step.

    For anything else return None.
    """
    category = search.get("failure_category")
    if category == "sketch_step_failure":
        return REJECTED_STEP
    if obligation.get("mode") in {"hammer", "reconstruction"}:
        if category == "timeout":
            return obligation["mode"] + "_timeout"
        if category == "missing_reconstruction" and obligation.get("timed_reconstructions"):
            return "reconstruction_timeout"
        # The worker gives no site if the theorem had too many breakdowns.
        if category == "interrupt_breakdown" and obligation["mode"] == "hammer" and site:
            return HAMMER_BREAKDOWN
    elif category == "timeout" and site and re.match(r"\s*(sledgehammer|by)\b", site["command"]):
        return "target_timeout"  # The time for the whole check was over before Sledgehammer had its turn.
    return None


def _excerpt(value, limit):
    if len(value) <= limit:
        return value
    half = (limit - 20) // 2
    first, last = value[:half], value[-half:]
    if "\n" in first:
        first = first.rsplit("\n", 1)[0]
    if "\n" in last:
        last = last.split("\n", 1)[1]
    return first + "\n[... omitted ...]\n" + last


def _beginning(value, limit):
    if len(value) <= limit:
        return value
    return value[:limit].rsplit("\n", 1)[0] + "\n[... more ...]"


def _lines(items):
    return "\n".join(" ".join(item.split()) for item in items)


class _Request:
    """The user prompt, as a list of titled sections. Empty ones are left out."""

    def __init__(self):
        self.parts = []

    def add(self, title, text, limit=None):
        if text and text.strip():
            text = text.strip("\n").rstrip()
            self.parts.append(section(title, text if limit is None else _excerpt(text, limit)))

    def goals(self, title, state, limit):
        self.add(title, "\n\n".join(state.get("goals", ())), limit)
        if state.get("open_types"):
            self.parts.append(
                f"The type {', '.join(state['open_types'])} in this goal is not a type of the target. The goal speaks "
                "about every such type, which the sketch may not have intended.")

    def facts(self, title, facts, limit):
        note = "name: statement"
        if any(fact.startswith("\\<open>") for fact in facts):
            note += "; one in \\<open>...\\<close> has no name and is cited like that"
        self.add(f"{title} ({note})", _lines(facts), limit)


def _add_source(request, record):
    """The target's own material, in the order of the Sketch prompt. It comes first and is the same in every
    attempt on a target, so that the provider can read it from its cache."""
    request.add("AVAILABLE ISABELLE CONTEXT BEFORE TARGET",
                record.get("isabelle_prompt_context") or record.get("isabelle_context_before_target"), 24000)
    request.add("EXACT ORACLE ISABELLE DECLARATION", record["isabelle_statement"])
    request.add("PROOF PREFIX ALREADY PRESENT", record.get("isabelle_proof_prefix"))
    request.add("HOL LIGHT STATEMENT", record.get("hol_light_statement"), 8000)
    request.add("COMPLETED HOL LIGHT PROOF", record.get("hol_light_proof"), 24000)
    request.add("MATHEMATICAL PROOF DRAFT", record.get("draft"), 12000)
    request.add("PROOF-MASKED HOL LIGHT REFERENCES", record.get("hol_light_reference_context"), 8000)
    helpers, budget = [], 16000
    for helper in (record.get(BUNDLE_FIELD) or {}).get("helpers", ()):
        # A helper whose proof does not fit keeps its statement.
        for evidence in (render_helper(helper), render_helper(helper, with_proof=False)):
            if len(evidence) <= budget:
                helpers.append(evidence)
                budget -= len(evidence)
                break
    request.add(SUPPORT_TITLE, "\n\n".join(helpers))


def build_prompt(record, sketch, obligation, *, scope, site=None, previous=None):
    """The request for one attempt. ``site`` is the open step with its state, ``previous`` the last attempt on it."""
    request = _Request()
    _add_source(request, record)
    state = (previous or {}).get("state", {})
    if site is None:
        request.add("SKETCH", sketch, 24000)
        request.add("LAST COMMAND THAT ISABELLE ACCEPTED", obligation.get("preceding_command"), 2000)
        request.add("GOAL OF THE FAILED STEP", obligation.get("goal_diagnostic"), 4000)
        request.add("ERROR", obligation.get("error"), 2400)
    else:
        whole, own_proof = scope == "full", site.get("own_proof", "")
        in_block = site.get("step_kind") == "command"
        following = (own_proof + site["proof_after"]).strip("\n")
        if whole:
            request.add("ACCEPTED PART: PROOF BEFORE THE FAILED STEP", site["proof_before"], 16000)
            request.add(f"FAILED STEP AND REST OF THE SKETCH (from line {site['line']} of the sketch)",
                        site["command"].strip("\n") + "\n" + following, 16000)
        else:
            request.add("PROOF BEFORE THE STEP", site["proof_before"], 12000)
            request.add(f"STEP TO REPLACE (line {site['line']} of the sketch)",
                        site["command"] or "(nothing: the sketch has no proof for the goal)", 8000)
            # The replacement of a command must fit the steps after it.
            request.add("SKETCH AFTER THE STEP" + (" (first the proof of the claim)" if own_proof.strip() else ""),
                        _beginning(following, 5000 if in_block else 1600))
        request.add("VARIABLES IN SCOPE", _lines(site.get("variables", ())), 2400)
        request.facts("FACTS IN SCOPE AT THE STEP", site.get("local_facts", ()), 8000)
        request.facts("LIBRARY FACTS NEAR THE GOAL", site.get("library_facts", ()), 9000)
        request.add("PROOFS THAT TOOK TOO LONG (external provers proved the goal, or what simplification left "
                    "of it, from the facts in them, so go from these facts to the goal in smaller steps)",
                    "\n".join(obligation.get("timed_reconstructions", ())), 3200)
        step_error, stuck = obligation.get("step_error", ""), obligation.get("stuck_goals")
        request.add("ERROR OF THE FAILED STEP" if whole else "ERROR OF THE STEP", step_error, 2400)
        if stuck and stuck["goals"] not in step_error:
            request.add(f"GOALS THAT {stuck['method']} LEFT OPEN (they can show what the step lacks)",
                        stuck["goals"], 2400)
        request.add("CHAINED FACTS", _lines(site.get("chained_facts", ())), 4000)
        request.goals("GOALS OF THE BLOCK WITH THE STEP" if in_block else
                      "GOALS OF THE FAILED STEP" if whole else "GOALS OF THE STEP", site, 8000)
    if previous is not None:
        accepted = previous.get("accepted")
        request.add("ACCEPTED REPLACEMENT OF THE FAILED STEP" if accepted else "REJECTED REPLACEMENT OF THE STEP",
                    previous["proof"], 12000)
        request.add("ERROR IN THE REST OF THE SKETCH" if accepted else "ERROR", previous["error"], 2400)
        request.add(f"FAILED COMMAND (line {state.get('line') or '?'} of the replacement)", state.get("command"), 2400)
        known = {*(site or {}).get("local_facts", ()), *(site or {}).get("library_facts", ())}
        request.facts("NEW FACTS IN SCOPE THERE", [f for f in state.get("local_facts", ()) if f not in known], 4000)
        request.facts("MORE LIBRARY FACTS NEAR THE GOAL THERE",
                      [f for f in state.get("library_facts", ()) if f not in known], 6000)
        request.add("CHAINED FACTS THERE", _lines(state.get("chained_facts", ())), 2400)
        request.goals("GOALS THERE", state, 4000)
    tasks = {"local": LOCAL_TASK, "feedback_repair": FEEDBACK_TASK, "full": FULL_TASK}
    if site is not None and in_block:
        tasks.update(local=COMMAND_TASK, feedback_repair=COMMAND_FEEDBACK_TASK)
    task = tasks[scope]
    return Prompt(SYSTEM_PROMPT, "\n\n".join([*request.parts, task]), PROMPT_VERSION)


def _check_cancelled():
    cancel = CANCEL_EVENT.get()
    if cancel is not None and cancel.is_set():
        raise InterruptedError("native batch cancelled")


def _remaining(deadline):
    _check_cancelled()
    remaining = deadline - time.monotonic()
    if remaining < 0.001:
        raise TimeoutError("proof completion time budget exhausted")
    return remaining


async def _generate_api(profile, prompt, deadline):
    async def request():
        async with async_draft_model(profile) as generate:
            return await generate(system_prompt=prompt.system_prompt, user_prompt=prompt.user_prompt)

    task = asyncio.create_task(request())
    try:
        while True:
            done, _ = await asyncio.wait({task}, timeout=min(0.25, _remaining(deadline)))
            if done:
                return task.result()
    finally:
        if not task.done():
            task.cancel()
            await asyncio.gather(task, return_exceptions=True)


class ProofCompletion:
    """Share an inference limit across a staged or overlapping verification batch."""

    def __init__(self, llm, *, concurrency=1):
        if type(concurrency) is not int or concurrency < 1:
            raise ValueError("proof completion concurrency must be a positive integer")
        self.llm = llm
        self.concurrency = concurrency
        self.slots = BoundedSemaphore(concurrency)

    def metadata(self):
        return {"model": self.llm.to_metadata(), "prompt_version": PROMPT_VERSION,
                # The prompt shares rules with the Sketch prompt, which has its own version.
                "system_prompt_sha256": prompt_hash(SYSTEM_PROMPT, ""),
                "concurrency": self.concurrency, "completion_policy": "continue_checked_suffix_v4"}

    @contextmanager
    def _slot(self):
        """Hold one of the shared requests. The value is the time that other theorems made this one wait."""
        queued = time.monotonic()
        while not self.slots.acquire(timeout=0.25):
            _check_cancelled()
        try:
            yield time.monotonic() - queued
        finally:
            self.slots.release()

    def _generate(self, prompt, deadline):
        remaining = _remaining(deadline)
        profile = replace(self.llm, timeout_s=min(self.llm.timeout_s or remaining, remaining))
        if profile.backend == "api":
            return asyncio.run(_generate_api(profile, prompt, deadline))
        return call_draft_model(system_prompt=prompt.system_prompt, user_prompt=prompt.user_prompt,
                                config=profile, deadline=deadline)

    def complete(self, record, sketch, *, native, directory, config, heuristics,
                 trigger, baseline, obligation, site, started=None, report=None):
        """Return a closed target, a later native failure site, or no progress."""
        if started is None:
            started = time.monotonic()
        if report is None:
            report = {
                **self.metadata(), "trigger": trigger, "verified": False, "attempts": [],
                "feedback_repair_enabled": config.feedback_repair_enabled,
                "initial_failure": {"category": baseline.get("failure_category"), "obligation": obligation,
                                    "sketch_line": site["line"] if site else None,
                                    "result_path": baseline.get("result_path")},
                "queue_s": 0.0,
            }
        budget = config.proof_completion_timeout_s
        end = started + budget + report["queue_s"]
        scopes = ["full"]
        if trigger and site and (site.get("goals") or site.get("step_kind") == "command"):
            scopes = ["local", "feedback_repair", "full"] if config.feedback_repair_enabled else ["local", "full"]
        completed = previous = None
        for scope in scopes:
            if scope == "feedback_repair" and not (previous and previous["repairable"]):
                continue
            patch = None if scope == "full" else site
            began = time.monotonic()
            if began >= end:
                report["budget_exhausted"] = True
                break
            prompt = build_prompt(record, sketch, obligation, scope=scope, site=site, previous=previous)
            attempt = {"scope": scope, "status": "failed", "trigger": trigger,
                       "sketch_line": site["line"] if site else None,
                       "prompt_sha256": prompt_hash(prompt.system_prompt, prompt.user_prompt)}
            job = "completion-" + scope
            if patch and report["attempts"]:
                job += f"-{len(report['attempts']) + 1}"
            stage = "generation"
            candidate = None
            try:
                with self._slot() as waited:
                    # The budget is for this theorem's own requests and checks.
                    began, end = began + waited, end + waited
                    report["queue_s"] = round(report["queue_s"] + waited, 3)
                    deadline = end
                    if scope == "local":
                        deadline = min(end, began + budget / 2)
                    elif scope == "feedback_repair":
                        # Leave at least half of the remaining budget for a full proof.
                        deadline = began + (end - began) / 2
                    response = self._generate(prompt, deadline)
                attempt["response"] = getattr(response, "metadata", {})
                candidate = visible_text(response)
                stage = "validation"
                proof = normalize_proof(candidate)
                stage = "isabelle"
                _remaining(deadline)
                checked = native.request(record, proof, directory=directory / job,
                                         action="complete", heuristics=heuristics if patch else (),
                                         deadline=deadline, completion_site=patch,
                                         capture_completion_site=patch is not None)
                attempt["native_result_path"] = checked.get("result_path")
                if checked["success"] and checked.get("target_closed"):
                    checked["isabelle_proof"] = normalize_proof(checked["isabelle_proof"])
                    completed = checked
                    attempt["status"] = "verified"
                    report["verified"] = True
                elif patch and checked.get("completion_site") and checked.get("failure_category") in {
                        "timeout", "missing_reconstruction", "sketch_step_failure", "interrupt_breakdown"}:
                    # Native search only resumes after Isabelle has accepted the
                    # patch. Require a strictly shorter original suffix, so
                    # a repeated site cannot consume another model call.
                    following = checked["completion_site"]
                    before = following["proof_before"]
                    rest, after = (s.get("own_proof", "") + s["proof_after"] for s in (patch, following))
                    if (not before.startswith(patch["proof_before"]) or before == patch["proof_before"]
                            or not rest.endswith(after) or after == rest):
                        raise ValueError("native completion did not advance to a later Sketch command")
                    attempt.update(status="local_closed", next_sketch_line=following["line"])
                    completed = checked
                else:
                    attempt.update(failure_category=checked.get("failure_category") or "incomplete_proof",
                                   error=_excerpt(checked.get("error") or "Isabelle did not close the target", 2400))
                    if patch:
                        # Only the native fragment evaluator emits this snapshot. A command
                        # of the later Sketch runs only after it has accepted the fragment.
                        # Rewriting the fragment cannot repair an error there.
                        previous = {"proof": proof, "error": attempt["error"],
                                    "state": checked.get("completion_feedback", {}),
                                    "repairable": "completion_feedback" in checked,
                                    "accepted": any(step.get("mode") == "search"
                                                    for step in checked.get("step_results", ()))}
            except InterruptedError:
                raise
            except (ImportError, OSError, ValueError, RuntimeError) as exc:
                attempt.update(error=f"{type(exc).__name__}: {exc}"[:2000])
                if patch and stage == "validation" and isinstance(exc, ValueError):
                    previous = {"proof": candidate, "error": attempt["error"], "state": {}, "repairable": True}
                if getattr(exc, "metadata", None):
                    attempt["response"] = exc.metadata
                if getattr(exc, "category", None):
                    attempt["failure_category"] = exc.category
            attempt.update(stage=stage, elapsed_s=round(time.monotonic() - began, 3))
            report["attempts"].append(attempt)
            if completed is not None:
                break
        if completed is None and time.monotonic() >= end:
            report["budget_exhausted"] = True
        report["elapsed_s"] = round(time.monotonic() - started, 3)
        return completed, report

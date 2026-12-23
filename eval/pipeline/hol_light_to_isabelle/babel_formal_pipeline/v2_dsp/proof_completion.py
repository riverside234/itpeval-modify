"""Try a bounded Isabelle proof completion after native search runs out of time."""

from __future__ import annotations

import asyncio
from dataclasses import replace
from threading import BoundedSemaphore
import time

from eval.pipeline.inference.client import visible_text
from eval.pipeline.proof_transfer.llm import async_draft_model, call_draft_model

from ..common import prompt_hash
from ..prompt import Prompt
from ...context_helpers.prompts import BUNDLE_FIELD, SUPPORT_TITLE, render_helper
from .input_contract import normalize_proof
from .runtime import CANCEL_EVENT

PROMPT_VERSION = "isabelle2026_proof_completion_v4"
SYSTEM_PROMPT = (
    "Complete the requested Isabelle2026/HOL proof. The declaration and executed proof prefix "
    "are authoritative. For a local repair, start from the reported replacement state. Use the "
    "HOL Light proof or mathematical draft to guide the argument. Use facts available in scope or "
    "its imports, and prove any additional claims locally. Keep the statement, assumptions, imports, "
    "and theory context fixed. Do not cite the target theorem itself or later declarations.\n\n"
    "1. Read the current goal before choosing a method. Introduce only premises or variables the "
    "goal actually binds. Use the available case premises and induction hypotheses with the correct "
    "names and scope. For an existential or obtains goal, supply the witness and prove every "
    "required property. Use proof - when organizing a block without applying an introduction rule.\n"
    "2. Look for a fact whose conclusion matches the goal. Match its types, quantifiers, domain, "
    "and all side conditions. Instantiate it with where or of when needed, and discharge its "
    "premises with the exact named facts, for example by (rule available_rule[OF premise]). "
    "Supply only relevant facts when adding a using command. Check each fact name against the "
    "Isabelle evidence, including names suggested by a timed-out "
    "candidate or a HOL Light helper package. For a source-only helper, establish the needed "
    "instance locally.\n"
    "3. When search times out, isolate the needed membership, equality, or implication. Prove it "
    "with a specific rule or targeted simplification. Use facts from a timed-out metis or smt "
    "candidate as leads. Establish the exact equality or inclusion needed to transfer a property "
    "between representations. Establish conditions on the "
    "exact object being used, such as a whole set rather than one finite subset. For norm, sum, "
    "or product goals, separate rewrites from inequalities, expose necessary sign conditions, "
    "and justify monotonicity or cancellation explicitly. Use linarith for linear consequences.\n"
    "4. Return only executable Isar syntax for the requested scope. Put method arguments in "
    "parentheses and put have/show inside a proof ... qed block. Close every requested obligation. "
    "Omit Markdown fences and prose. Do not use sledgehammer, nlinarith, sorry, oops, admissions, "
    "ML, or outer declarations."
)

LOCAL_TASK = (
    "Replace only the displayed command. Prove all open subgoals at the replacement boundary and "
    "return to the enclosing proof so the remaining sketch can continue. Earlier using and "
    "unfolding commands have already run. Leave the existing have, show, or obtain command and its "
    "bindings in place. Use by or a nested proof ... qed, optionally preceded inside the existing "
    "proof by using or unfolding for facts needed by the replacement. Close the blocks you open "
    "inside the replacement. The search diagnostic may show a goal after transformations. The displayed open "
    "subgoals at the replacement boundary are the ones your code must solve."
)

FEEDBACK_TASK = (
    "Repair the rejected local proof once. Return a complete replacement for the same command, "
    "starting at the original replacement boundary. Use the rejected code, diagnostic and any "
    "inner goals only to identify the error. All steps of the rejected fragment have been rolled "
    "back. Recreate any facts or bindings you need from it. Correct the failing inference, then "
    "check the rest of the fragment against the original goals. For a missing fact, use an "
    "in-scope fact or prove the needed instance. For a type mismatch, check instantiations. For "
    "remaining goals or a timeout, supply explicit premises or split the argument. Return only "
    "the corrected Isar fragment. Omit the original sketch suffix and any explanation."
)

FULL_TASK = (
    "Return the whole proof body after the fixed declaration and proof prefix. Begin with by or "
    "proof, or with the using or unfolding facts that either needs, and close the theorem and every "
    "local goal. Reuse sound parts of the sketch, and replace "
    "every gap with an explicit Isabelle justification. If a sketch claim is overgeneralized or "
    "missing a premise, prove a suitable intermediate claim and update its later uses. Facts introduced in "
    "the old sketch must be established in the new proof before they are used. Use the failure "
    "details to identify where the old argument needs repair."
)


def timeout_trigger(search, obligation):
    """Classify the final obligation, ignoring timeouts from earlier solved gaps."""
    mode = obligation.get("mode")
    category = search.get("failure_category")
    if mode == "hammer" and category == "timeout":
        return "hammer_timeout"
    if mode == "reconstruction":
        if category == "timeout":
            return "reconstruction_timeout"
        if category == "missing_reconstruction" and obligation.get("timed_reconstructions"):
            return "reconstruction_timeout"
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


def build_prompt(record, sketch, obligation, *, site, failed_site=None, local_failure=None,
                 checked_prefix=None, feedback=None):
    sections = []

    def add(label, value, limit=8000):
        if value and value.strip():
            text = value.strip() if limit is None else _excerpt(value.strip(), limit)
            sections.append(label + "\n" + text)

    add("EXACT ISABELLE DECLARATION", record["isabelle_statement"], None)
    add("ALREADY EXECUTED PROOF PREFIX FROM THE DECLARATION", record.get("isabelle_proof_prefix"), None)
    if site:
        add("OPEN ISABELLE SUBGOALS AT THE REPLACEMENT BOUNDARY", "\n\n".join(site["goals"]))
        add("LOCAL ASSUMPTIONS", "\n".join(site["assumptions"]), 3200)
        add("CHAINED FACTS", "\n".join(site["chained_facts"]), 3200)
        add("ALREADY CHECKED PROOF BODY BEFORE THIS OBLIGATION", site["proof_before"])
        add("EXACT COMMAND TO REPLACE AT SKETCH LINE " + site["line"], site["command"], 2400)
        add("ORIGINAL SKETCH AFTER THIS OBLIGATION", site["proof_after"], 4800)
        task = LOCAL_TASK
        if feedback is not None:
            task = FEEDBACK_TASK + "\n\n" + LOCAL_TASK
            add("REJECTED LOCAL PROOF", feedback["proof"])
            add(feedback["source"] + " DIAGNOSTIC FOR THE REJECTED PROOF", feedback["error"], 2400)
            state = feedback["state"]
            add("FAILED LINE IN THE REJECTED PROOF", state.get("line"))
            add("FAILED COMMAND IN THE REJECTED PROOF", state.get("command"), 2000)
            add("SUBGOALS AT FAILURE (diagnostic only)", "\n\n".join(state.get("goals", ())), 4000)
            add("ASSUMPTIONS AT FAILURE (diagnostic only)", "\n".join(state.get("assumptions", ())), 2000)
            add("CHAINED FACTS AT FAILURE (diagnostic only)", "\n".join(state.get("chained_facts", ())), 2000)
    else:
        add("ORIGINAL SKETCH", sketch)
        add("CHECKED PROOF BODY BEFORE THE LATEST FAILURE (reuse the completed steps)", checked_prefix)
        if failed_site:
            add("OPEN SUBGOALS IN THE FAILED SKETCH (diagnostic)", "\n\n".join(failed_site["goals"]))
            add("FAILED SKETCH COMMAND AT LINE " + failed_site["line"], failed_site["command"], 2400)
        else:
            add("PRECEDING CHECKED SKETCH COMMAND (diagnostic)", obligation.get("preceding_command"), 2000)
        add("LOCAL COMPLETION DIAGNOSTIC", local_failure, 1800)
        task = FULL_TASK

    add("NATIVE FAILURE PHASE", obligation.get("timeout_kind") or obligation.get("mode"))
    add("NATIVE DIAGNOSTIC", obligation.get("error"), 1400)
    add("LAST NATIVE COMMAND (diagnostic)", obligation.get("command"), 2000)
    add("RECONSTRUCTION COMMANDS THAT TIMED OUT", "\n".join(obligation.get("timed_reconstructions", ())), 4800)
    search_goal = obligation.get("goal_diagnostic")
    boundary_goals = (site or failed_site or {}).get("goals", ())
    if search_goal and search_goal.strip() not in {goal.strip() for goal in boundary_goals}:
        add("GOAL REPORTED DURING NATIVE SEARCH (diagnostic)", search_goal, 3000)

    add("HOL LIGHT STATEMENT", record.get("hol_light_statement"))
    add("HOL LIGHT PROOF", record.get("hol_light_proof"), 12000)
    add("MATHEMATICAL DRAFT", record.get("draft"))
    if not site:
        add("HOL LIGHT MASKED REFERENCE", record.get("hol_light_reference_context"), 6000)
    add("AVAILABLE ISABELLE REFERENCE",
        record.get("isabelle_prompt_context") or record.get("isabelle_context_before_target"), 16000)
    helpers, helper_budget = [], 8000
    for helper in (record.get(BUNDLE_FIELD) or {}).get("helpers", ()):
        # A helper whose proof does not fit keeps its statement.
        for evidence in (render_helper(helper), render_helper(helper, with_proof=False)):
            if len(evidence) <= helper_budget:
                helpers.append(evidence)
                helper_budget -= len(evidence)
                break
    add(SUPPORT_TITLE, "\n\n".join(helpers), None)
    return Prompt(SYSTEM_PROMPT, task + "\n\n" + "\n\n".join(sections), PROMPT_VERSION)


def _remaining(deadline):
    cancel = CANCEL_EVENT.get()
    if cancel is not None and cancel.is_set():
        raise InterruptedError("native batch cancelled")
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
                "concurrency": self.concurrency, "completion_policy": "continue_checked_suffix_v2"}

    def _generate(self, prompt, deadline):
        while not self.slots.acquire(timeout=min(0.25, _remaining(deadline))):
            pass
        try:
            remaining = _remaining(deadline)
            profile = replace(self.llm, timeout_s=min(self.llm.timeout_s or remaining, remaining))
            if profile.backend == "api":
                return asyncio.run(_generate_api(profile, prompt, deadline))
            return call_draft_model(system_prompt=prompt.system_prompt, user_prompt=prompt.user_prompt,
                                    config=profile, deadline=deadline)
        finally:
            self.slots.release()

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
            }
        budget = config.proof_completion_timeout_s
        end = started + budget
        stages = []
        if trigger and site and site.get("goals"):
            stages.append(("local", site))
            if config.feedback_repair_enabled:
                stages.append(("feedback_repair", site))
        stages.append(("full", None))
        completed = None
        checked_prefix = site["proof_before"] if site and report["attempts"] else None
        local_failure = None
        feedback = None
        for scope, patch in stages:
            if scope == "feedback_repair" and feedback is None:
                continue
            began = time.monotonic()
            if began >= end:
                report["budget_exhausted"] = True
                break
            deadline = end
            if scope == "local":
                deadline = min(end, began + budget / 2)
            elif scope == "feedback_repair":
                # Leave at least half of the remaining budget for a full proof.
                deadline = began + (end - began) / 2
            prompt = build_prompt(record, sketch, obligation, site=patch, failed_site=site,
                                  local_failure=local_failure, checked_prefix=checked_prefix,
                                  feedback=feedback if scope == "feedback_repair" else None)
            attempt = {"scope": scope, "status": "failed", "trigger": trigger,
                       "sketch_line": site["line"] if site else None,
                       "prompt_sha256": prompt_hash(prompt.system_prompt, prompt.user_prompt)}
            job = "completion-" + scope
            if patch and report["attempts"]:
                job += f"-{len(report['attempts']) + 1}"
            stage = "generation"
            candidate = None
            try:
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
                        "timeout", "missing_reconstruction"}:
                    # Native search only resumes after the patch closes its exact
                    # obligation. Require a strictly shorter original suffix, so
                    # a repeated site cannot consume another model call.
                    following = checked["completion_site"]
                    before, after = following["proof_before"], following["proof_after"]
                    if (not before.startswith(patch["proof_before"]) or before == patch["proof_before"]
                            or not patch["proof_after"].endswith(after) or after == patch["proof_after"]):
                        raise ValueError("native completion did not advance to a later Sketch command")
                    attempt.update(status="local_closed", next_sketch_line=following["line"])
                    completed = checked
                else:
                    attempt.update(failure_category=checked.get("failure_category") or "incomplete_proof",
                                   error=_excerpt(checked.get("error") or "Isabelle did not close the target", 2400))
                    # Only the native fragment evaluator emits this snapshot.
                    # Errors in the checked prefix, later Sketch or worker cannot
                    # be repaired by rewriting this command.
                    if scope == "local" and "completion_feedback" in checked:
                        feedback = {"source": "ISABELLE", "proof": proof, "error": attempt["error"],
                                    "state": checked["completion_feedback"]}
            except InterruptedError:
                raise
            except (ImportError, OSError, ValueError, RuntimeError) as exc:
                attempt.update(error=f"{type(exc).__name__}: {exc}"[:2000])
                if scope == "local" and stage == "validation" and isinstance(exc, ValueError):
                    feedback = {"source": "VALIDATOR", "proof": candidate, "error": attempt["error"], "state": {}}
                if getattr(exc, "metadata", None):
                    attempt["response"] = exc.metadata
                if getattr(exc, "category", None):
                    attempt["failure_category"] = exc.category
            attempt.update(stage=stage, elapsed_s=round(time.monotonic() - began, 3))
            report["attempts"].append(attempt)
            if completed is not None:
                break
            local_failure = attempt.get("error")
        if completed is None and time.monotonic() >= end:
            report["budget_exhausted"] = True
        report["elapsed_s"] = round(time.monotonic() - started, 3)
        return completed, report

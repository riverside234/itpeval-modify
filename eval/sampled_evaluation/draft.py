"""The Draft experiment: HOL Light proof, then mathematical Draft, then Isabelle Sketch.

Both requests come from the direct Sketch prompt, so the extra step is the only difference. The Draft request
holds the material of the direct request. The Sketch request keeps its Isabelle side and its rules, with the
Draft in place of all HOL Light text. Context selection, Isabelle search and proof checking stay the same.
"""

from __future__ import annotations

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.prompt import Prompt, normalize_visible_content
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.export_dsp import export_record
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.sketch_prompt import CLOSING
from eval.pipeline.hol_light_to_isabelle.context_helpers.contracts import MODE, SelectionFailure
from eval.pipeline.hol_light_to_isabelle.context_helpers.datasets import DRAFT_SKETCH
from eval.pipeline.hol_light_to_isabelle.context_helpers.prompts import BUNDLE_DIGEST, BUNDLE_FIELD, SUPPORT_TITLE
from eval.pipeline.hol_light_to_isabelle.context_helpers.workflow import mark_failure

from .answers import collect_answers

DRAFT_PROMPT_VERSION = "draft_request_p3"
DRAFT_CLOSING = "Return only the numbered proof steps."

# The Draft counterpart of the direct Sketch rules. Rules about Isabelle syntax and search stay in the Sketch request.
SYSTEM_PROMPT = "\n\n".join([
    "You are a mathematician fluent in HOL Light and Isabelle/HOL. Turn the selected completed HOL Light proof "
    "into a mathematical proof draft of the exact oracle declaration in its theory and locale context. A proof "
    "engineer will formalize the draft in Isabelle with the same Isabelle material, but without any HOL Light "
    "text.",
    "OUTPUT\n"
    "- Return only the proof, in steps headed ### Step 1, ### Step 2 and so on: no formal proof code, tactic "
    "names, LaTeX or remarks about the translation.\n"
    "- Always return a whole proof, never a refusal or an explanation. When a step resists, carry its argument "
    "as far as you can and claim only the smallest parts that stay open.\n"
    "- In each step write Claim: with one mathematical assertion, then Justification: with the definitions, "
    "assumptions, facts and earlier steps that give it. The last step is the conclusion of the oracle.\n"
    "- Write prose with inline formulas, in the notation and identifiers of the oracle and its context. "
    "Introduce every new variable with its type and role. Say which cases, induction hypotheses and local "
    "assumptions a claim depends on, and where they end.\n"
    "- Every claim can fail in Isabelle, so prefer the shortest sound proof and make every claim easy: one "
    "small step from at most three facts that you could name. Split a larger step, but not one that a single "
    "fact or routine calculation gives.",
    "STEPS THAT ISABELLE CAN CHECK\n"
    "- The goal itself, a more general form of it and later theorems are not available: write out the "
    "argument, unless one supplied or library fact gives it.\n"
    "- Isabelle rarely finds case splits, inductions or witnesses, and it is weak on sets, functions, sums, "
    "derivatives, integrals and limits. Do that part in the draft:\n"
    "  - Sets and functions: prove an equality or inclusion for an arbitrary element, and give every witness "
    "and every chosen function.\n"
    "  - Sums: say what justifies the step: equal terms, a termwise bound, index sets that differ by zero "
    "terms, reindexing by a named injective map, exchange of two sums, or a disjoint split.\n"
    "  - Derivatives, continuity, integrability, limits: treat a compound expression one operation at a time, "
    "and name what each part needs.\n"
    "  - Related notions, such as has_integral, integrable and the value of an integral, or continuity on a "
    "set and at a point: make a change from one to another, of the set or of the variable a step of its own.\n"
    "  - Inequalities between products: name the factor bounds and the sign of each factor.\n"
    "  - Defined constants: unfold one together with the constants in its definition, or name a fact that "
    "characterizes it. For a recursive function split every argument that its equations inspect.",
    "CONTEXT AND FACTS\n"
    "- The oracle declaration and the Isabelle context are authoritative: keep their types, quantifiers, "
    "hypotheses, locale parameters and notation. The proof prefix has already been executed. Assume only the "
    "oracle's hypotheses and those of its active locale.\n"
    "- Use the supplied Isabelle facts, whose proofs are left out, and library facts that you know. Name the "
    "fact that a step uses, with its instance and the premises to check. Never use the target itself or a "
    "later declaration. A notion that is not defined here comes from an imported theory. A HOL Light name is "
    "not an Isabelle fact, and a constant of the same name can mean something else.",
    "TRANSLATION\n"
    "- Translate the argument, not the script. First compare the goal with all supplied Isabelle facts, also "
    "those that the source does not mention. Where such a fact or a library fact gives what the source derives "
    "by hand, use it and leave out those source steps. Otherwise keep the source's cases, induction, witnesses "
    "and side conditions.\n"
    "- Match objects by meaning, not by name. Map explicit HOL Light parameters to the Isabelle locale "
    "parameters, and bridge different representations with the supplied definitions and assumptions.\n"
    "- The HOL Light references explain definitions and helper statements; they are not Isabelle facts. When no "
    "supplied fact matches a source helper, state the one instance that the proof needs, in the target's "
    "vocabulary. If it is a plain property of known constants, say so. Write out the proof of the goal itself "
    "and of any helper that is specific to this argument.",
    "HELPER PROOFS\n"
    f"- {SUPPORT_TITLE} show how the source proves facts that the selected proof uses. Consult one only for a "
    "helper that no Isabelle fact gives. Then turn its relevant steps into steps of the draft, placed before "
    "the claims that use it, and justify every premise.\n"
    "- A possible Isabelle counterpart is one of the supplied facts. Check its types, premises and conclusion.",
    "Before answering, check that each step follows from what it names, every variable is introduced, and the "
    "last step is the exact conclusion of the oracle.",
])


def build_draft_prompt(direct: Prompt) -> Prompt:
    """Ask for a Draft of the proof that a direct Sketch prompt translates."""
    material, closing, rest = direct.user_prompt.rpartition(CLOSING)
    if not closing or rest:
        raise ValueError("the direct Sketch prompt does not end with its closing line")
    return Prompt(SYSTEM_PROMPT, material + DRAFT_CLOSING, DRAFT_PROMPT_VERSION)


def without_helper_proofs(row, arm):
    """The same target for an experiment whose last request does not show the HOL Light helper proofs."""
    experiment = {**row["metadata"]["context_experiment"], "arm": arm}
    experiment.pop(BUNDLE_DIGEST, None)
    return {**{name: value for name, value in row.items() if name != BUNDLE_FIELD},
            "metadata": {**row["metadata"], "context_experiment": experiment}}


class DraftStage:
    """Run between the context check and the Sketch stage, and hand the targets on as Draft-based inputs."""

    read_draft = staticmethod(normalize_visible_content)

    def __init__(self, source, arm, *, llm, concurrency, folders, output, max_prompt_chars, batch=False):
        self.source = source  # The dataset with its direct Sketch prompt.
        self.dataset = DRAFT_SKETCH[source.source]
        self.arm = draft_arm(arm)
        self.max_prompt_chars = max_prompt_chars
        self.options = {"llm": llm, "concurrency": concurrency, "folders": folders, "output": output, "batch": batch}

    def prompt(self, row):
        record = export_record(row, expected_source=self.source.source, sketch_source=MODE)
        prompt = build_draft_prompt(self.source.prompt(record))
        if len(prompt.system_prompt) + len(prompt.user_prompt) > self.max_prompt_chars:
            raise SelectionFailure("prompt_context_overflow", "whole Draft prompt exceeds max_prompt_chars")
        return prompt

    def run(self, prepared):
        jobs = {}
        for i, (row, report, _) in enumerate(prepared):
            if report["status"] == "failed":
                continue
            try:
                jobs[i] = row, self.prompt(row)
            except ValueError as exc:
                mark_failure(report, getattr(exc, "category", "input_error"), exc)
        answers = dict(zip(jobs, collect_answers(jobs.values(), name="drafts", **self.options)))
        for i, (row, report, selection) in enumerate(prepared):
            report["arm"] = self.arm
            row = self.sketch_input(row)
            if i in answers:
                answer, prompt = answers[i], jobs[i][1]
                report["draft"] = {
                    "requested": "reused_from" not in answer, "reused_from": answer.get("reused_from"),
                    "usage": answer["response"].get("usage") or {}, "seconds": answer["duration_seconds"],
                    "prompt_version": prompt.version, "chars": len(answer["answer"]),
                    "prompt_chars": len(prompt.system_prompt) + len(prompt.user_prompt)}
                if answer["error"]:
                    mark_failure(report, answer["response"].get("failure_category", "draft_error"), answer["error"])
                    report["failed_stage"] = "draft"
                row.update(draft=self.read_draft(answer["answer"]), draft_error=answer["error"],
                           draft_model=answer["model"], draft_response=answer["response"],
                           draft_prompt_version=answer["prompt_version"], draft_prompt_sha256=answer["prompt_sha256"],
                           draft_fingerprint=answer["fingerprint"], draft_generated_at=answer["generated_at"])
            prepared[i] = row, report, selection

    def sketch_input(self, row):
        return without_helper_proofs(row, self.arm)  # Only the Draft request shows them.

    def checks(self, factory):
        """The Isabelle worker for the Sketches. This one searches as in the pipeline."""
        return factory


def draft_arm(arm):
    return arm.replace("expand", "draft", 1)

"""Translate one completed HOL Light proof directly into an Isabelle2026 sketch."""
from ..prompt import Prompt
from ...context_helpers.prompts import BUNDLE_FIELD, direct_prompt_version, expansion_rules, render_support
from ...isabelle_references import REFERENCE_NOTE, proof_context
from ...most_match_pipeline.context import has_dependency_context
from .input_contract import input_metadata, require_text
from .sketch_prompt import (
    CLOSING, ISABELLE_OUTPUT_RULES, ISABELLE_PROOF_REQUIREMENTS, helper_rules, isabelle_sections, proof_state_rules, section,
)

DIRECT_PROMPT_VERSION = "babel_formal_dsp_isabelle2026_direct_p12"

TRANSLATION_RULES = (
    "TRANSLATION\n"
    "- Translate the argument, not the script. First compare the goal with all supplied Isabelle facts, "
    "also those that the source does not mention. Where such a fact, a library fact or one method gives "
    "what the source derives by hand, use it and leave out those source steps. Otherwise keep the "
    "source's cases, induction, witnesses and side conditions.\n"
    "- Match objects by mathematical meaning, not by name. Map explicit HOL Light parameters to the "
    "Isabelle locale parameters, and bridge different representations with the supplied definitions and "
    "assumptions.\n"
    "- The HOL Light references explain definitions and helper statements; they are not Isabelle facts. "
    "When no supplied fact matches a source helper, state the one instance that the proof needs, in the "
    "target's vocabulary. If it is a plain property of known constants, the theory or the library "
    "probably contains it: leave a gap. Write out a proof only for a helper that is specific to this "
    "argument."
)

SYSTEM_PROMPT = "\n\n".join([
    "You are a proof engineer fluent in HOL Light and Isabelle/HOL. Translate the selected completed HOL "
    "Light proof into one Isabelle2026/HOL Isar proof body for the exact oracle declaration in its theory "
    "and locale context. Keep the mathematical strategy of the source, and use Isabelle facts wherever "
    "they already give a step.",
    ISABELLE_OUTPUT_RULES,
    ISABELLE_PROOF_REQUIREMENTS,
    TRANSLATION_RULES,
    proof_state_rules("source"),
    helper_rules("source"),
])


def build_direct_sketch_prompt(record: dict, *, isabelle_context: str | None = None,
                               partial_context: bool = False) -> Prompt:
    input_metadata(record, "hol-light-proof")
    system = SYSTEM_PROMPT + expansion_rules(record)
    if proof_context(record) is not None:
        system += "\n\n" + REFERENCE_NOTE
    references = ("RETRIEVED PROOF-MASKED HOL LIGHT REFERENCES" if partial_context or has_dependency_context(record)
                  else "COMPLETE PROOF-MASKED HOL LIGHT REFERENCE")
    user = "\n\n".join([
        *isabelle_sections(record, isabelle_context),
        section("SELECTED HOL LIGHT STATEMENT", require_text(record, "hol_light_statement")),
        section("SELECTED COMPLETED HOL LIGHT PROOF TO TRANSLATE", require_text(record, "hol_light_proof")),
        section(references, require_text(record, "hol_light_reference_context")),
    ])
    if BUNDLE_FIELD in record:
        user += render_support(record[BUNDLE_FIELD]["helpers"])
    return Prompt(system, user + "\n\n" + CLOSING, direct_prompt_version(record, DIRECT_PROMPT_VERSION))

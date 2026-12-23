"""Translate one completed HOL Light proof directly into an Isabelle2026 sketch."""
from ..prompt import Prompt
from ...context_helpers.prompts import BUNDLE_FIELD, direct_prompt_version, expansion_rules, render_support
from ...isabelle_references import REFERENCE_NOTE, REFERENCE_TITLE, proof_context
from ...most_match_pipeline.context import has_dependency_context
from .input_contract import input_metadata, require_text
from .sketch_prompt import CLOSING, ISABELLE_OUTPUT_RULES, ISABELLE_PROOF_REQUIREMENTS

DIRECT_PROMPT_VERSION = "babel_formal_dsp_isabelle2026_direct_p11"

TRANSLATION_RULES = (
    "TRANSLATION\n"
    "- Match objects by mathematical meaning, not by name. Map explicit HOL Light parameters to the "
    "Isabelle locale parameters, and bridge different representations with the supplied definitions and "
    "assumptions.\n"
    "- Turn introductions, conjunct selections, rewrites and helper applications into instantiated claims "
    "and subgoals. Keep the argument's cases, induction hypotheses, witnesses, substitutions and side "
    "conditions. For source automation, state the claim and its supporting facts without inventing a "
    "derivation.\n"
    "- The HOL Light references explain definitions and helper statements; they are not Isabelle facts. "
    "When no Isabelle fact matches a source helper, prove locally the one instance that the proof needs, "
    "in the target's vocabulary and without the helper's full generality."
)

DIRECT_PROOF_STATE_RULES = (
    "PROOF STATE AND INDUCTION\n"
    "- Work from the current goal. impI introduces an object implication (\\<longrightarrow>), not a "
    "meta-implication (\\<Longrightarrow>). Do not repeat introductions that induction, case or an earlier "
    "method has performed. A bare proof applies a default introduction rule and can change the goal: use "
    "proof - to keep it, and proof (rule ...) only for an intended rule. If the oracle binds variables with "
    "\\<And>, fix them and show the restated conclusion instead of ?thesis.\n"
    "- For induction, keep dependent hypotheses generalized with using or arbitrary until the rule is "
    "applied. In each case pass on its actual hypotheses and premises, such as case_name.IH and "
    "case_name.prems, and do not invent such names. ?case may no longer contain the implication written "
    "before the induction, and a premise from case must not be assumed again.\n"
    "- An existential needs a witness, not impI. Take the witness from the source argument, or obtain it "
    "from a proved existential or membership fact. In finite-set induction, track the base witness, the "
    "inserted element, the smaller set, the induction witness, and each finiteness, subset or coverage "
    "condition. For an obtains declaration, construct the witness, prove its properties, and finish with "
    "the elimination premise, usually that. Choosing a member needs a nonempty set, so treat the empty "
    "case separately.\n"
    "- When the outer connective is unclear, state a small, well-typed claim with its case facts and leave "
    "a standalone sledgehammer gap instead of chaining intro with several rules. Search cannot repair an "
    "ill-typed claim, a missing premise or a broken block."
)

DIRECT_HELPER_RULES = (
    "HELPER APPLICATIONS\n"
    "- Read a helper's Isabelle statement and match its variables, types, premises and conclusion with the "
    "step. When it proves the claim, apply it directly: for a helper mono with premises "
    "U \\<subseteq> V and P V, and facts sub and pV, by (rule mono[OF sub pV]). Do not leave a "
    "higher-order rule with large set expressions to blast.\n"
    "- For a substantial theorem, enumerate every premise of the Isabelle version, which can differ from "
    "the source, and prove each for the exact object at hand. A property of every finite subset is not one "
    "of the whole set, and closure under substitutions, images or transformations needs its own proof. Do "
    "not leave a well-formedness or quantifier-free condition implicit, and do not ask search to rediscover "
    "a compactness, completeness, induction or existence theorem.\n"
    "- Use one local abbreviation for each set, function or interpretation, and keep the helper's "
    "comprehension binder order and conjunct order; an equivalent expression in another order can block "
    "the rule.\n"
    "- When two set representations differ, first prove their equality or the needed inclusion by a "
    "membership argument, then rewrite the surrounding predicate: A = B before going from R A to R B. "
    "blast does not rewrite opaque predicates this way. Do not unfold a large predicate only to change its "
    "argument, and normalize both sets before a monotonicity rule.\n\n"
    "Before answering, check the scope of each variable and fact, the goal at each show, the witness of "
    "each existential, and the matching proof and qed."
)

SYSTEM_PROMPT = "\n\n".join([
    "You are a proof engineer fluent in HOL Light and Isabelle/HOL. Translate the selected completed HOL "
    "Light proof into one Isabelle2026/HOL Isar proof body for the exact oracle declaration in its theory "
    "and locale context. Preserve the mathematical strategy and the necessary intermediate facts, and "
    "translate the mathematical effect of each source step into an Isabelle claim with its justification.",
    ISABELLE_OUTPUT_RULES,
    ISABELLE_PROOF_REQUIREMENTS,
    TRANSLATION_RULES,
    DIRECT_PROOF_STATE_RULES,
    DIRECT_HELPER_RULES,
])


def build_direct_sketch_prompt(record: dict, *, isabelle_context: str | None = None,
                               partial_context: bool = False) -> Prompt:
    input_metadata(record, "hol-light-proof")
    if has_dependency_context(record):
        isabelle_context = record["isabelle_prompt_context"]
        partial_context = True
    system = SYSTEM_PROMPT + expansion_rules(record)
    reference = proof_context(record)
    if reference is not None:
        isabelle_context = reference
        system += "\n\n" + REFERENCE_NOTE
    title = REFERENCE_TITLE if reference is not None else "AVAILABLE ISABELLE CONTEXT BEFORE TARGET"

    def section(title, field):
        return title + "\n~~~\n" + require_text(record, field) + "\n~~~"

    user = "\n\n".join([
        "TARGET: " + record["topic"] + "/" + record["isabelle_target_name"],
        title + "\n~~~\n"
        + (isabelle_context if isabelle_context is not None else require_text(record, "isabelle_context_before_target")) + "\n~~~",
        section("EXACT ORACLE ISABELLE DECLARATION", "isabelle_statement"),
        "PROOF PREFIX ALREADY PRESENT (continue after it; do not repeat)\n~~~\n"
        + (record.get("isabelle_proof_prefix") or "(none)") + "\n~~~",
        section("SELECTED HOL LIGHT STATEMENT", "hol_light_statement"),
        section("SELECTED COMPLETED HOL LIGHT PROOF TO TRANSLATE", "hol_light_proof"),
        section("RETRIEVED PROOF-MASKED HOL LIGHT REFERENCES" if partial_context else "COMPLETE PROOF-MASKED HOL LIGHT REFERENCE", "hol_light_reference_context"),
    ])
    if BUNDLE_FIELD in record:
        user += render_support(record[BUNDLE_FIELD]["helpers"])
    return Prompt(system, user + "\n\n" + CLOSING, direct_prompt_version(record, DIRECT_PROMPT_VERSION))

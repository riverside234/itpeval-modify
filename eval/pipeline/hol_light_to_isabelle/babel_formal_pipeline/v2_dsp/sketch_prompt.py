"""The rules that both Isabelle2026 Sketch prompts share, and the prompt for a mathematical Draft."""
from __future__ import annotations

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.prompt import Prompt, _required
from ...isabelle_references import REFERENCE_NOTE, REFERENCE_TITLE, proof_context
from ...most_match_pipeline.context import has_dependency_context
from .input_contract import require_text


SKETCH_PROMPT_VERSION = "babel_formal_dsp_isabelle2026_draft_p12"

# The rules are the same for every target. They belong in the system prompt, whose
# text providers can cache, and the user prompt holds only the target's own material.
ISABELLE_OUTPUT_RULES = (
    "OUTPUT\n"
    "- Return only the Isabelle proof body that continues after the supplied proof prefix: no Markdown, "
    "prose, repeated declaration, theory header, global definition, axiom, ML or setup command, sorry, "
    "oops or admit.\n"
    "- The body is proof - ... qed, or by and one complete method, such as by (simp add: facts). Either "
    "may begin with using or unfolding. by opens no block, so nest no have, show or further tactic "
    "under it.\n"
    "- A gap is a standalone sledgehammer: the word alone on the line after the have, show or obtain "
    "that it proves, including its using or unfolding. A bare sledgehammer is not a complete proof "
    "body; put even a single gap under show ?thesis inside proof - ... qed. Never write by sledgehammer "
    "or give it parameters.\n"
    "Structure example for the goal True:\n"
    "proof -\n"
    '  have h: "True" by simp\n'
    "  show ?thesis using h\n"
    "    sledgehammer\n"
    "qed"
)

ISABELLE_PROOF_REQUIREMENTS = (
    "HOW THE PROOF IS CHECKED\n"
    "- Isabelle runs the proof from top to bottom and rejects it at the first step that fails. Search "
    "helps in two places only: at a gap, and at a by whose method does not close its goal. It uses the "
    "facts passed with using and can find any fact of the preceding theory and the library, also those "
    "not shown to you. Nothing repairs an unknown name, a type error, a wrong instantiation, a false "
    "claim or a broken block. When you are unsure, state the claim and leave a gap instead of guessing.\n"
    "- One gap that stays open loses the whole proof. Prefer the shortest sound proof with few gaps, and "
    "do not split a step that one method or one gap can do. Where a method is likely to work, write by "
    "with it instead of a gap.\n"
    "\n"
    "CONTEXT, METHODS AND FACTS\n"
    "- The oracle declaration and the Isabelle context are authoritative: keep their types, "
    "quantifiers, hypotheses, locale parameters and notation. The declaration and the proof prefix have "
    "already been executed. Assume only the oracle's hypotheses and those of its active locale.\n"
    "- Supplied Isabelle facts are available even where their proof is missing or is sorry. Cite only "
    "these, facts proved in your text, and library facts whose exact name and statement you know. Never "
    "cite the target itself or a later declaration. A HOL Light name is not an Isabelle fact, and a "
    "constant of the same name can mean something else; a comment (* HOL Light: NAME *) marks a match by "
    "name only.\n"
    "- Use only methods of Isabelle/HOL, such as simp, auto, blast, fastforce, metis, linarith, "
    "presburger, rule, intro, subst, cases and induction, with arguments in parentheses. linarith and "
    "presburger take no facts: pass them with using. Tactics of other provers, such as ring, field_simp, "
    "nlinarith and omega, do not exist: use simp add: algebra_simps, simp add: field_simps, or "
    "presburger.\n"
    "- Rewrite with definition theorems such as name_def, not with constant names. The rule method "
    "resolves every chained fact with a premise, so chain only its premises. OF needs premises of "
    "exactly the expected form. Instantiate by name, as in fact[where n=a]. In a fact that you proved, "
    "only the variables after for can be instantiated.\n"
    "\n"
    "STATEMENTS AND TYPES\n"
    "- Isabelle types each claim on its own; the same expression elsewhere does not fix its type. A "
    "claim whose type stays open says more than you mean and usually cannot be proved. Give a type to "
    "every variable that you fix, obtain or quantify, and to one term of a claim made only of numerals "
    "and of functions declared with an open result type 'a: 0 < (fact n :: nat).\n"
    "- After fix, obtain and for, a type covers all names since the last and: fix m n :: nat and f :: "
    '"nat \\<Rightarrow> real". In a formula write \\<And>(m::nat) (n::nat). A bound variable hides an '
    "outer one of the same name.\n"
    '- State a local lemma as have le1: "m \\<le> n" if "m dvd n" "0 < n" for m n :: nat, and cite its '
    "premises as that. have takes no fixes, assumes or shows.\n"
    "- End every label with a digit, as in le1. Plain words such as term, prop, value, constant and done "
    "are Isabelle keywords.\n"
    "- let is expanded in every goal. Use define for a large expression, and pass its name_def fact "
    "where its value matters.\n"
    "\n"
    "WHAT TO LEAVE TO SEARCH\n"
    "- A gap should need one small step from facts that you know to exist. Pass those that you can name. "
    "Search cannot find the target itself, so a gap for it or for a restatement of it fails, unless one "
    "known fact gives it.\n"
    "- Search rarely finds case splits, inductions or witnesses, and it is weak on sets, functions, sums, "
    "derivatives, integrals and limits. Do that part yourself:\n"
    "  - Sets and functions: prove an equality or inclusion for an arbitrary element. Unfold the "
    "membership, and give the witness, as in rule image_eqI[where x=w] or exI[where x=w].\n"
    "  - Sums: apply the rule of the step, then prove its premises: sum.cong for equal terms, sum_mono for "
    "termwise bounds, sum.mono_neutral_left or sum.mono_neutral_right for index sets that differ by zero "
    "terms, sum.reindex, sum.swap, sum.remove, sum.union_disjoint.\n"
    "  - Derivatives, continuity, integrability, limits: take a compound expression apart with one closure "
    "rule per operation, as in auto intro!: derivative_eq_intros, intro continuous_intros or intro "
    "tendsto_intros.\n"
    "  - Products of variables: linarith treats each product as one unknown. Bound it first with a rule "
    "such as mult_left_mono and its sign conditions.\n"
    "  - Recursive functions and defined constants: split every argument that the equations inspect, "
    "and pass the definition or a fact that characterizes the constant."
)


def proof_state_rules(argument):
    """The argument to formalize is the "source" proof or a "draft" of it."""
    return (
        "PROOF STATE AND INDUCTION\n"
        "- Each show must state the goal as it is now; ?thesis is the conclusion as first stated, even "
        "after unfolding, a rule or induction. A bare proof applies a default introduction rule and can "
        "change the goal: use proof - to keep it, and proof (rule ...) only for an intended rule. impI "
        "introduces \\<longrightarrow>, not the meta-implication \\<Longrightarrow>. If the oracle binds "
        "variables with \\<And>, fix them and show the restated conclusion.\n"
        "- A case has already fixed its variables and assumed its premises. Name the variables, as in case "
        "(Suc k), and never fix or assume them again: the facts are case_name.prems and case_name.IH, with "
        'quotes for a number, as in "0.prems". Keep dependent hypotheses generalized with using or '
        "arbitrary until the induction rule is applied.\n"
        f"- An existential needs a witness. Take it from the {argument} argument, or obtain it from a proved "
        "existential or membership fact, and a function from \\<forall>x. \\<exists>y by choice. For an "
        "obtains declaration, construct the witness, prove its properties, and finish with the elimination "
        "premise, usually that. Choosing a member needs a nonempty set."
    )


def helper_rules(argument):
    return (
        "HELPER APPLICATIONS\n"
        "- Read a helper's Isabelle statement and match its variables, types, premises and conclusion with "
        "the step. When it proves the claim, apply it directly: for a helper mono with premises U "
        "\\<subseteq> V and P V, and facts sub and pV, by (rule mono[OF sub pV]).\n"
        f"- An Isabelle theorem can need more than the {argument}: enumerate every premise and prove it for "
        "the exact object at hand.\n"
        "- An equivalent expression in another form can block a rule. Keep the helper's order of binders, "
        "conjuncts and summands. When two forms of a set or function differ, first prove their equality, "
        "then rewrite the surrounding claim: A = B before going from R A to R B.\n"
        "\n"
        "Before answering, check that every method, fact and label name is allowed, every variable has its "
        "type, each show states the current goal, and each proof has its qed."
    )


# The counterpart of TRANSLATION_RULES in direct_sketch_prompt.py. Keep the two in step.
DRAFT_RULES = (
    "FORMALIZATION\n"
    "- Formalize the argument, not the wording. First compare the goal with all supplied Isabelle facts, "
    "also those that the draft does not mention. Where such a fact, a library fact or one method gives "
    "what the draft derives by hand, use it and leave out those draft steps. Otherwise keep the draft's "
    "cases, induction, witnesses and side conditions.\n"
    "- Match objects by meaning, not by name. The draft is guidance, not an assumption: check each step "
    "against the exact goal, and bridge different representations with the supplied definitions and "
    "assumptions.\n"
    "- The claims and helpers of the draft are not Isabelle facts. When no supplied fact matches a helper "
    "of the draft, state the one instance that the proof needs, in the target's vocabulary. If it is a "
    "plain property of known constants, the theory or the library probably contains it: leave a gap. "
    "Write out the proof of the goal itself and of any helper that is specific to this argument."
)

SYSTEM_PROMPT = "\n\n".join([
    "You are a proof engineer fluent in mathematics and Isabelle/HOL. Formalize the supplied mathematical "
    "proof draft as one Isabelle2026/HOL Isar proof body for the exact oracle declaration in its theory "
    "and locale context.",
    ISABELLE_OUTPUT_RULES,
    ISABELLE_PROOF_REQUIREMENTS,
    DRAFT_RULES,
    proof_state_rules("draft"),
    helper_rules("draft"),
])
CLOSING = "Return only the Isabelle proof body that continues after the proof prefix."


def section(title: str, text: str) -> str:
    return title + "\n~~~\n" + text + "\n~~~"


def isabelle_sections(record: dict, isabelle_context: str | None = None) -> list[str]:
    """The Isabelle side of the request, which is the same for a source proof and for a Draft."""
    title, reference = "AVAILABLE ISABELLE CONTEXT BEFORE TARGET", proof_context(record)
    if reference is not None:
        title, isabelle_context = REFERENCE_TITLE, reference
    elif has_dependency_context(record):
        isabelle_context = record["isabelle_prompt_context"]
    elif isabelle_context is None:
        isabelle_context = require_text(record, "isabelle_context_before_target")
    return [
        "TARGET: " + record["topic"] + "/" + record["isabelle_target_name"],
        section(title, isabelle_context),
        section("EXACT ORACLE ISABELLE DECLARATION", require_text(record, "isabelle_statement")),
        section("PROOF PREFIX ALREADY PRESENT (continue after it; do not repeat)",
                record.get("isabelle_proof_prefix") or "(none)"),
    ]


def build_sketch_prompt(record: dict, *, isabelle_context: str | None = None,
                        partial_context: bool = False) -> Prompt:
    if record.get("input_error"):
        raise ValueError(record["input_error"])
    draft = _required(record, "informal_proof")
    if draft != _required(record, "draft"):
        raise ValueError("informal_proof must be the saved Draft")
    if _required(record, "formal_statement") != _required(record, "isabelle_statement"):
        raise ValueError("formal_statement must be the unchanged oracle")
    system = SYSTEM_PROMPT
    if proof_context(record) is not None:
        system += "\n\n" + REFERENCE_NOTE
    user = "\n\n".join([
        *isabelle_sections(record, isabelle_context),
        section("MATHEMATICAL PROOF DRAFT", draft),
        CLOSING,
    ])
    return Prompt(system, user, SKETCH_PROMPT_VERSION)

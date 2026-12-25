"""The rules that both Isabelle2026 Sketch prompts share, and the prompt for a mathematical Draft."""
from __future__ import annotations

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.prompt import Prompt, _required
from ...isabelle_references import REFERENCE_NOTE, REFERENCE_TITLE, proof_context
from ...most_match_pipeline.context import has_dependency_context
from .input_contract import require_text


SKETCH_PROMPT_VERSION = "babel_formal_dsp_isabelle2026_draft_p13"

# The rules are the same for every target. They belong in the system prompt, whose
# text providers can cache, and the user prompt holds only the target's own material.
# The prover of proof_completion.py gets the parts that do not depend on search.
ISABELLE_OUTPUT_RULES = (
    "OUTPUT\n"
    "- Return only the Isabelle proof body that continues after the supplied proof prefix: no Markdown, "
    "prose, repeated declaration, theory header, global definition, axiom, ML or setup command, sorry, "
    "oops or admit.\n"
    "- Always return a whole proof, never a refusal or an explanation. When a step resists, carry its "
    "argument as far as you can and leave gaps only at the smallest parts that stay open.\n"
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

CHECKING_RULES = (
    "HOW THE PROOF IS CHECKED\n"
    "- Isabelle runs the proof from top to bottom and rejects it at the first step that fails. Search "
    "helps in two places only: at a gap, and at a by whose method does not close its goal. It uses the "
    "facts passed with using and can find any fact of the preceding theory and the library, also those "
    "not shown to you. Nothing repairs a type error, a false claim or a broken block, and a fact with "
    "an unknown name or a wrong instantiation is lost. When you are unsure, state the claim and leave a "
    "gap instead of guessing.\n"
    "- One gap that stays open loses the whole proof, so prefer the shortest sound proof and make every "
    "gap easy: one small step from at most three facts that you could name. Split a larger step, but not "
    "one that a single method can do. Where a method is likely to work, write by with it instead of a "
    "gap."
)


def fact_rules(only_name):
    """``only_name`` says what to do with a fact of which the prompt has the name but not the statement."""
    return (
        "CONTEXT, METHODS AND FACTS\n"
        "- The oracle declaration and the Isabelle context are authoritative: keep their types, "
        "quantifiers, hypotheses, locale parameters and notation. The declaration and the proof prefix have "
        "already been executed. Assume only the oracle's hypotheses and those of its active locale.\n"
        "- Cite only the supplied Isabelle facts, whose proofs are left out, facts proved in your text, and "
        "library facts whose exact name and statement you know. If only the name of a fact is supplied, "
        f"{only_name}. Never cite the target itself or a later declaration. A notion that is not "
        "defined here comes from an imported theory. A HOL Light name is not an Isabelle fact, and a "
        "constant of the same name can mean something else.\n"
        "- Use only methods of Isabelle/HOL, such as simp, auto, blast, fastforce, metis, linarith, "
        "presburger, rule, intro, subst, cases and induction. linarith and presburger take no facts: pass "
        "them with using. ring, field_simp, nlinarith and omega do not exist: use simp add: algebra_simps, "
        "simp add: field_simps or presburger.\n"
        "- Rewrite with definition theorems such as name_def, not with constant names. The rule method "
        "resolves every chained fact with a premise, so chain only its premises. OF needs premises of "
        "exactly the expected form. Instantiate by name, as in fact[where n=a], not by position. In a fact "
        "that you proved, only the variables after for can be instantiated."
    )


STATEMENT_RULES = (
    "STATEMENTS AND TYPES\n"
    "- Isabelle types each claim on its own; the same expression elsewhere does not fix its type. A "
    "claim whose type stays open says more than you mean and usually cannot be proved. Give a type to "
    "every variable that you fix, obtain or quantify, and to one term of a claim made only of numerals "
    "and of functions declared with an open result type 'a: 0 < (fact n :: nat).\n"
    "- After fix, obtain and for, a type covers all names since the last and: fix m n :: nat and f :: "
    '"nat \\<Rightarrow> real". In a formula write \\<And>(m::nat) (n::nat). A bound variable hides an '
    "outer one of the same name.\n"
    '- State a local lemma as have le1: "m \\<le> n" if dvd1: "m dvd n" and pos1: "0 < n" for m n :: nat. '
    "Cite its premises by these labels, not as that: inside an obtain, that is the obtain's own rule. have "
    "takes no fixes, assumes or shows.\n"
    "- End every label with a digit, as in le1. Plain words such as term, prop, value, constant and done "
    "are Isabelle keywords.\n"
    "- let is expanded in every goal. Use define for a large expression, and pass its name_def fact "
    "where its value matters.\n"
    "- Put a sum, integral, function or if inside a larger expression in parentheses, as in "
    "LINT x|M. (\\<Sum>i<n. f i x)."
)
SEARCH_RULES = (
    "WHAT TO LEAVE TO SEARCH\n"
    "- Pass the facts that a gap needs, as far as you can name them. The target itself, a more general form "
    "of it and later theorems are not available: a gap for one of these fails, unless an earlier fact "
    "gives it.\n"
    "- Search rarely finds case splits, inductions or witnesses, and it is weak on sets, functions, sums, "
    "derivatives, integrals and limits. Do that part yourself:\n"
)
OWN_STEPS = (
    "  - Sets and functions: prove an equality or inclusion for an arbitrary element. Unfold the "
    "membership, and give the witness, as in rule image_eqI[where x=w] or exI[where x=w].\n"
    "  - Sums: apply the rule of the step, then prove its premises: sum.cong for equal terms, sum_mono for "
    "termwise bounds, sum.mono_neutral_left or sum.mono_neutral_right for index sets that differ by zero "
    "terms, sum.reindex, sum.swap, sum.remove, sum.union_disjoint.\n"
    "  - Derivatives, continuity, integrability, limits: take a compound expression apart with one closure "
    "rule per operation, as in auto intro!: derivative_eq_intros, intro continuous_intros or intro "
    "tendsto_intros.\n"
    "  - Related notions, such as has_integral, integrable and LINT, or continuous_on and isCont: make a "
    "change from one to another, of the set or of the variable a step of its own.\n"
    "  - Products of variables: linarith treats each product as one unknown. Bound it first with a rule "
    "such as mult_left_mono and its sign conditions.\n"
    "  - Defined constants: unfold one together with the constants in its definition, as in unfolding "
    "f_def g_def, or pass a fact that characterizes it. For a recursive function split every argument that "
    "its equations inspect."
)
ISABELLE_PROOF_REQUIREMENTS = "\n\n".join([
    CHECKING_RULES, fact_rules("pass it with using at a gap"), STATEMENT_RULES, SEARCH_RULES + OWN_STEPS])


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
        "conjuncts and summands. When two forms of a set or function differ, first prove A = B, then go from "
        "R A to R B.\n"
        "\n"
        "Before answering, check that every method, fact and label name is allowed, the type of every claim "
        "is fixed, each show states the current goal, and each proof has its qed."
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

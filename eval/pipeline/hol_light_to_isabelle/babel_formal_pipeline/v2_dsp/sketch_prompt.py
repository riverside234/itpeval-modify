from __future__ import annotations

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.prompt import Prompt, _required
from ...isabelle_references import REFERENCE_NOTE, REFERENCE_TITLE, proof_context


SKETCH_PROMPT_VERSION = "babel_formal_dsp_isabelle2026_draft_p9"

# The rules are the same for every target. They belong in the system prompt, whose
# text providers can cache, and the user prompt holds only the target's own material.
ISABELLE_OUTPUT_RULES = (
    "OUTPUT\n"
    "- Return only the Isabelle proof body that continues after the supplied proof prefix: no Markdown, "
    "prose, repeated declaration, theory header, global definition, axiom, ML or setup command, sorry, "
    "oops or admit. There is no length limit or required number of steps.\n"
    "- A structured proof is proof - ... qed. A one-step proof is by and one complete method, such as "
    "by (simp add: facts). Either may begin with using or unfolding, such as using assms by simp. "
    "by never opens a block, so have, show or a list of tactics cannot follow it.\n"
    "- Use a concrete method where its application is clear. Elsewhere leave a standalone sledgehammer "
    "gap, which a later prover replaces with a checked proof: write sledgehammer alone on the line after "
    "the have, show or obtain that it proves, including its using or unfolding. A bare sledgehammer is not "
    "a complete proof body; put even a single gap under show ?thesis inside proof - ... qed. Never write "
    "by sledgehammer, give it parameters, or add gaps to known proofs.\n"
    "- Put method arguments in parentheses: by (rule fact), by (simp only: name_def), "
    "by (unfold name_def, rule fact). Rewrite with definition theorems such as name_def, not with constant "
    "names. unfolding comes before by: show ?thesis unfolding name_def by (rule fact).\n"
    "- Use only methods of Isabelle/HOL and the imports, not tactics of another prover. Never use "
    "nlinarith, not even inside a compound method.\n"
    "Structure example for the goal True:\n"
    "proof -\n"
    '  have h: "True" by simp\n'
    "  show ?thesis using h\n"
    "    sledgehammer\n"
    "qed"
)

ISABELLE_PROOF_REQUIREMENTS = (
    "CONTEXT AND FACTS\n"
    "- The oracle declaration and the Isabelle context are authoritative: keep their types, quantifiers, "
    "hypotheses, locale parameters and notation. The declaration and the proof prefix have already been "
    "executed; do not repeat them or close the surrounding locale or theory.\n"
    "- Assume only the oracle's hypotheses and those of its active locale. Introduce variables and "
    "witnesses only from the goal or a proved fact.\n"
    "- The references may be excerpts. Isabelle facts may appear without their proofs, or with sorry in "
    "place of them, and are available. Isabelle checks your proof in the full preceding theory with its "
    "imports. Never cite the target itself or a later declaration, and do not guess the name or statement "
    "of a fact that is not shown. A HOL Light name is not an Isabelle fact; a comment "
    "(* HOL Light: NAME *) marks a match by name only.\n"
    "- Name intermediate claims with have, pass relevant facts with using, and close the goal with show. "
    "Keep claims, bindings and cases explicit: search fills local gaps, not missing statements or "
    "malformed syntax, so do not leave the whole theorem to one search call.\n"
    "- The rule method resolves chained facts into the rule's premises. Chain only facts that support the "
    "step; an unrelated one, such as finiteness, can make the rule fail. After using facts, give a witness "
    "with by (intro exI[where x=w]) auto. For a gap, supply the relevant helper or its proved instance, "
    "not only side conditions.\n\n"
    "INEQUALITIES AND SUMS\n"
    "- Separate rewriting from inequalities. For a scaled norm, expose the scalar times the norm, then "
    "multiply the bound using the scalar's sign. A product of two variable quantities is nonlinear, and "
    "linarith alone does not establish it: apply a multiplication order rule with its sign conditions, "
    "then arithmetic on the linear results, instead of one gap for everything.\n"
    "- For finite sums, separate the triangle inequality, the pointwise bound, sum monotonicity and "
    "factoring out constants. Apply the sum or norm lemma, with its summand and index set instantiated, "
    "before expanding scalar norms, and simplify each summand afterwards. For sums over pairs, use the "
    "helper's pair binder or a function of one pair variable. Prove only the finiteness and sign "
    "conditions that the chosen facts need."
)

DRAFT_RULES = (
    "MATHEMATICAL DRAFT\n"
    "- Formalize the argument of the draft, but check each step against the exact goal and the available "
    "facts: the draft is guidance, not an assumption. Repair notation, instantiations and missing "
    "justifications locally.\n"
    "- Claim and Justification labels and step numbers only organize the mathematics. Combine adjacent "
    "rewrites and helper applications when one reliable method expresses them, and keep separate the "
    "claims that later steps need.\n"
    "- If the draft names a source-only helper, prove the instance that is needed instead of copying the "
    "name into Isabelle."
)

SYSTEM_PROMPT = "\n\n".join([
    "You are an Isabelle/HOL proof engineer. Formalize the supplied mathematical proof draft as one "
    "Isabelle2026/HOL Isar proof body for the exact oracle declaration in its theory and locale context. "
    "Preserve the draft's strategy and necessary intermediate claims.",
    ISABELLE_OUTPUT_RULES,
    ISABELLE_PROOF_REQUIREMENTS,
    DRAFT_RULES,
])
CLOSING = "Return only the Isabelle proof body that continues after the proof prefix."


def build_sketch_prompt(record: dict, *, isabelle_context: str | None = None,
                        partial_context: bool = False) -> Prompt:
    if record.get("input_error"):
        raise ValueError(record["input_error"])
    draft = _required(record, "informal_proof")
    if draft != _required(record, "draft"):
        raise ValueError("informal_proof must be the saved Draft")
    statement = _required(record, "formal_statement")
    if statement != _required(record, "isabelle_statement"):
        raise ValueError("formal_statement must be the unchanged oracle")
    system = SYSTEM_PROMPT
    reference = proof_context(record)
    if reference is not None:
        isabelle_context = reference
        system += "\n\n" + REFERENCE_NOTE
    title = REFERENCE_TITLE if reference is not None else "AVAILABLE ISABELLE CONTEXT BEFORE TARGET"
    prefix = record.get("isabelle_proof_prefix") or "(none)"
    user = "\n\n".join([
        f"TARGET: {record['topic']}/{record['isabelle_target_name']}",
        title + "\n~~~isabelle\n"
        + (isabelle_context if isabelle_context is not None else _required(record, "isabelle_context_before_target")) + "\n~~~",
        "EXACT ORACLE DECLARATION\n~~~isabelle\n" + statement + "\n~~~",
        "PROOF PREFIX ALREADY PRESENT (continue after it; do not repeat)\n~~~isabelle\n"
        + prefix + "\n~~~",
        "MATHEMATICAL PROOF DRAFT\n~~~text\n" + draft + "\n~~~",
        CLOSING,
    ])
    return Prompt(system, user, SKETCH_PROMPT_VERSION)

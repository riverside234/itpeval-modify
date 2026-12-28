"""Experiments without Sketch or search: one request for the finished proof of the given Isabelle statement.

`atp` shows the model the statement and the definitions behind it. `itpeval-statement` is ITPEval's translation
request with the statement and its theory context added, so that only the proof is left to translate. Isabelle runs
the returned proof as it stands, in the original context and against the original statement. A pass proves the
reference theorem.
"""

from __future__ import annotations

from dataclasses import replace
import re

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import key
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.isabelle_syntax import tokens
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.prompt import Prompt
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.input_contract import normalize_proof
from eval.pipeline.hol_light_to_isabelle.context_helpers.afp_imports import AFP_THEORIES
from eval.pipeline.hol_light_to_isabelle.context_helpers.context import arm_record

from .direct_translation import translation_prompt
from .draft import without_helper_proofs
from .statement_context import statement_context

DIRECT_SYSTEM = "You are an expert in Isabelle/HOL."
DIRECT_TASK = ("Prove this theorem in Isabelle/HOL. Return only the complete proof that follows the statement, "
               "with no explanation. Do not use sorry or sledgehammer.")
DEFINITIONS = "The theorem stands in a theory with these definitions, notation and assumptions:"
# The words of ITPEval's request that ask for a whole theory file, and what replaces them.
WHOLE_FILE = "the complete Isabelle/HOL proof file contents"
PROOF_BODY = "the Isabelle/HOL proof body that continues after the given statement"
TRANSLATION = "=== Isabelle/HOL translation ==="

STATEMENTS = {"lemma", "theorem", "corollary", "proposition"}
PROOF_STARTS = {"proof", "by", "apply", "using", "unfolding", "supply", "including", "subgoal", "sledgehammer", "."}
CODE_BLOCK = re.compile(r"^```[^\n]*\n(.*?)\n```[ \t]*$", re.M | re.S)
# What the report of a request without selected references keeps: the result of the shared context check.
CONTEXT_CHECK = ("target", "status", "failure_category", "error", "native_log", "context_identity", "context_reused",
                 "context_check_s", "resolved_imports")


def given_statement(record):
    """The fixed text before the model's proof. A few theorems begin their proof in it."""
    return "\n  ".join(filter(None, (record["isabelle_statement"].strip(), record["isabelle_proof_prefix"].strip())))


def given_theorem(record):
    """The fixed text after the definitions behind it. A statement that needs none stands alone."""
    context, statement = record.get("isabelle_prompt_context"), given_statement(record)
    return f"{DEFINITIONS}\n\n{context}\n\nTheorem:\n{statement}" if context else statement


def proof_alone(answer):
    """Leave out what an answer can write around its proof: the marks of a code block, and the statement again."""
    blocks = CODE_BLOCK.findall(answer)
    if len(blocks) == 1:
        answer = blocks[0]
    try:
        items = tokens(answer)
    except ValueError:
        return answer  # An unterminated string or comment. The guard reports it.
    first = next((i for i, item in enumerate(items) if item.text in STATEMENTS | PROOF_STARTS), None)
    if first is None or items[first].text not in STATEMENTS:
        return answer
    return next((answer[item.start:] for item in items[first:] if item.text in PROOF_STARTS), answer)


def read_proof(answer):
    """The finished proof. Nothing fills gaps here, so the guard refuses sledgehammer as it refuses sorry."""
    try:
        return normalize_proof(proof_alone(answer))
    except ValueError as exc:
        exc.metadata = {"failure_category": "rejected_proof"}  # The reports tell it from a failed request.
        raise


def show_definitions(prepared, records, arm):
    """Hand each target on with the definitions behind its statement in place of all other context.

    Neither a source proof nor a selected fact reaches the request.
    """
    missing = set()
    for i, (row, report, selection) in enumerate(prepared):
        original = records[key(row)]
        context, info = statement_context(original)
        missing.update(info.get("missing_theories", ()))
        record = arm_record(original, arm, prompt_context={"version": info["policy"], "isabelle": info})
        record.pop("isabelle_prompt_context", None)  # Most-match selects its own with the help of HOL Light.
        if context:
            record["isabelle_prompt_context"] = context
        shown = {name: report[name] for name in CONTEXT_CHECK if name in report}
        prepared[i] = record, {**shown, "arm": arm, "selection": {"isabelle": info}}, selection
    if missing:
        print(f"WARNING: no source of {', '.join(sorted(missing))} under {AFP_THEORIES}, so the requests lack its "
              "definitions", flush=True)


class WithoutSearch:
    """Let the Isabelle worker run the model's proof as it stands, without search or repair."""

    def __init__(self, factory, config):
        # One command can take a quarter of the time for the theorem, 300 of the 1200 seconds. ITPEval gives a whole
        # theory 120. An endless command thus ends before it fills the memory, and in time for Isabelle to report
        # it, because opening the context took up to 390 seconds on the lab.
        limit = config.target_timeout_s / 4
        self.native = factory(replace(config, step_timeout_s=limit, reconstruction_timeout_s=limit))

    def request(self, record, proof, *, action, heuristics, **options):
        if action == "search":
            action, heuristics = "complete", ()
        return self.native.request(record, proof, action=action, heuristics=heuristics, **options)


class FinishedProof:
    """Ask for the finished proof where the pipeline asks for a Sketch. run_experiment does the rest."""

    max_prompt_chars = None  # ITPEval has no limit.

    def __init__(self, source, records):
        self.records = {key(row): row for row in records}
        self.dataset = replace(source, prompt=self.prompt, prompt_version=self.prompt_version, read_answer=read_proof)

    def checks(self, factory):
        return lambda config: WithoutSearch(factory, config)


class DirectProof(FinishedProof):
    arm, prompt_version = "atp", "direct_proof_p2"  # The first version showed the statement alone.

    def prompt(self, row):
        return Prompt(DIRECT_SYSTEM, DIRECT_TASK + "\n\n" + given_theorem(row), self.prompt_version)

    def run(self, prepared):
        show_definitions(prepared, self.records, self.arm)


class StatementTranslation(FinishedProof):
    arm, prompt_version = "itpeval-statement", "itpeval_statement_p1"

    def prompt(self, row):
        """ITPEval's own request, with the Isabelle side of the pipeline's request before the translation."""
        request = self.requests[key(row)]
        system = request.system_prompt.replace(WHOLE_FILE, PROOF_BODY)
        proof, marker, rest = request.user_prompt.rpartition(TRANSLATION)
        if PROOF_BODY not in system or not marker or rest:
            raise ValueError("ITPEval's proof prompt changed")
        user = "\n\n".join([
            proof.rstrip(),
            "=== Isabelle/HOL context before the statement, without proofs ===\n" + row["isabelle_prompt_context"].strip(),
            "=== Isabelle/HOL statement ===\n" + given_statement(row),
            marker,
        ])
        return Prompt(system, user, self.prompt_version)

    def run(self, prepared):
        # Theorems of one file share its parsed source.
        ready = sorted((key(row) for row, report, _ in prepared if report["status"] != "failed"), key=lambda k: k[2])
        self.requests = {identity: translation_prompt(self.records[identity]) for identity in ready}
        for i, (row, report, selection) in enumerate(prepared):
            shown = {name: report[name] for name in (*CONTEXT_CHECK, "target_candidates") if name in report}
            if "selection" in report:
                shown["selection"] = {"isabelle": report["selection"]["isabelle"]}
            prepared[i] = without_helper_proofs(row, self.arm), {**shown, "arm": self.arm}, selection


FINISHED_PROOFS = {stage.arm: stage for stage in (DirectProof, StatementTranslation)}

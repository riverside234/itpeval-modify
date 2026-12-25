"""Choose the Isabelle definitions and facts that a target is most likely to need."""

from collections import Counter
from dataclasses import dataclass, replace
from functools import lru_cache
import math
from pathlib import Path

from ..babel_formal_pipeline.theory_context import validate_context
from ..babel_formal_pipeline.v2_dsp.native_search import FACT_NAME, forbidden_fact_names
from ..babel_formal_pipeline.common import repo_path, sha256
from ..most_match_pipeline.common import SOURCE as MOST_MATCH_SOURCE
from ..isabelle_references import (ReferenceProofs, aligned_isabelle_proof, has_reference_proofs,
                                   proof_context, snapshot_references)
from .afp_imports import afp_references
from .datasets import aligned_topic
from ..most_match_pipeline.context import (IDENTIFIER, STOP, identifiers, imported_references, isabelle_snippets,
                                          theory_header, with_reference_proof)
from .selection import Selection
from .vocabulary import DEFINING_KINDS, Vocabulary, target_vocabulary


FACT_KINDS = {"lemma", "theorem", "corollary", "proposition", "lemmas"}
FURTHER_FACTS = "Further facts in scope, by name only"


@dataclass
class TargetCandidates:
    """Isabelle declarations in the order in which they should enter the prompt."""
    scopes: list
    vocabulary: Vocabulary
    definitions: list
    facts: dict  # requested name -> (snippet, matching HOL Light name, score)
    further_names: list  # the next facts in the ranking, for a list without statements
    fact_count: int
    imports: dict
    proof_sources: dict | None


@lru_cache(maxsize=32768)
def _names(text):
    return frozenset(word.casefold() for word in IDENTIFIER.findall(text) if len(word) > 1 and word not in STOP)


def _relevance(facts, oracle, source):
    """Score each fact by the rare names that it shares with the target, and by its distance from it.

    A name that only the HOL Light side mentions counts half.
    """
    mentioned = [_names(item.text) - {item.name.casefold()} for item in facts]
    frequency = Counter(name for names in mentioned for name in names)
    size = len(facts) + 1
    weight = {name: math.log(size / count, size) for name, count in frequency.items()}
    nearest = sorted((item.start for item in facts if not item.origin), reverse=True)
    distance = {start: place for place, start in enumerate(nearest)}
    for item, names in zip(facts, mentioned):
        shared = sum(weight[name] for name in names & oracle)
        shared += sum(weight[name] for name in (names & source) - oracle) / 2
        other = sum(weight[name] for name in names - oracle - source)
        score = shared / (1 + shared + other)
        yield score if item.origin else score + 0.5 / (1 + distance[item.start])


def candidates(record, hints, helper_statements, config, *, dataset_root):
    context = validate_context(record)
    local, scopes = isabelle_snippets(context.prefix, active_only=True)
    dataset = repo_path(dataset_root)
    snapshot = dataset.parent
    proof_sources = None
    if has_reference_proofs(record):
        proof_context(record)
        if record["source"] == MOST_MATCH_SOURCE:
            path = dataset / "stmts" / "isabelle" / (record["topic"] + ".thy")
            references = snapshot_references(path, context.prefix, target_name=record["isabelle_target_name"],
                                             target_statement=context.statement)
        else:
            full, origin = aligned_isabelle_proof(aligned_topic(record))
            references = ReferenceProofs(full, origin, masked_theory=context.theory_name,
                                         target_name=record["isabelle_target_name"], target_statement=context.statement)
        proof_sources = {"": references}
    imported, import_info = imported_references(
        context.prefix, snapshot / "afp" / "stmts" / "isabelle",
        extra_roots=(snapshot / "hol" / "stmts" / "isabelle",),
        max_files=config.max_import_files, max_chars=config.max_import_chars,
        proof_sources=proof_sources, target_name=record["isabelle_target_name"])
    missing = set(import_info["unresolved_imports"])
    exported, sources, skipped = afp_references(
        [name for name in theory_header(context.prefix)[1] if name in missing],
        max_files=config.max_import_files, max_chars=config.max_import_chars)
    imported += exported
    if sources or skipped:
        import_info["afp"] = {"sources": sources, "skipped_imports": skipped}
    # A later lemma can have the name of an earlier definition, which stays visible.
    blocked = set(forbidden_fact_names(context))
    available = [item for item in [*local, *imported] if item.kind in DEFINING_KINDS or item.name not in blocked]
    direct = identifiers(record["hol_light_proof"])
    hint_names = {}
    for hint in hints:
        hint_names.setdefault(hint.casefold(), hint)

    # The definitions behind the oracle come first, then those that the HOL Light proof names.
    vocabulary = target_vocabulary(available)
    definitions = vocabulary.needed(context.statement, depth=4)
    named_by_source = direct | hint_names.keys()
    definitions += [item for item in vocabulary.definitions
                    if item not in definitions and item.name.casefold() in named_by_source]

    facts = [item for item in available if item.kind in FACT_KINDS]
    source_text = "\n".join([record["hol_light_statement"], record["hol_light_proof"], *helper_statements])
    scores = _relevance(facts, _names(context.statement), _names(source_text) | hint_names.keys())
    ranked = []
    for item, score in zip(facts, scores):
        name = item.name.casefold()
        named = hint_names.get(name)
        tier = 2 * (name in direct) + (named is not None)
        if tier or score > 0:
            # Among the facts that the source names, prefer short statements.
            order = (-tier, len(item.text) if tier else 0, -score, item.origin, -item.start)
            ranked.append((order, item, named, round(score, 4)))
    ranked.sort(key=lambda entry: entry[0])
    # Qualified imported lookup avoids resolving a short name to an unrelated
    # local fact. Deduplicate requests, keeping the highest-ranked provenance.
    shortlist, further = {}, {}
    for _, item, named, score in ranked:
        requested = Path(item.origin).stem + "." + item.name if item.origin else item.name
        if not FACT_NAME.fullmatch(requested) or requested in shortlist:
            continue
        if len(shortlist) < config.max_fact_candidates:
            shortlist[requested] = (item, named, score)
        elif len(further) < config.max_fact_names:
            further[item.name] = None
        else:
            break
    known = {item.name for item, _, _ in shortlist.values()}
    return TargetCandidates(scopes, vocabulary, definitions, shortlist, [name for name in further if name not in known],
                            len(ranked), import_info, proof_sources)


def select_target(target, *, budget, inspection=None):
    selection = Selection(budget, target.scopes)
    for item in target.definitions:
        selection.add_optional(item)
    inspected = {fact["requested"]: fact for fact in inspection["facts"]} if inspection is not None else {}
    added_names = set()
    evidence, visible = [], []
    for requested, (item, source_name, score) in target.facts.items():
        fact = inspected.get(requested)
        status = fact["status"] if fact is not None else "snapshot_only"
        detail = {"requested": requested, "availability": status, "scope": "",
                  "source_name_match": source_name, "ranking_score": score,
                  "origin": item.origin, "span": [item.start, item.end],
                  "snapshot_sha256": sha256(item.text), "selection": "unavailable"}
        evidence.append(detail)
        if status not in {"resolved", "snapshot_only"}:
            continue
        name = fact["name"] if status == "resolved" else requested
        if name in added_names:
            detail["selection"] = "duplicate"
            continue
        if status == "resolved":
            propositions = fact["propositions"]
            signature = "\n".join(f"  ({i}) {prop}" for i, prop in enumerate(propositions, 1))
            text = f"{name}: {propositions[0]}" if len(propositions) == 1 else f"{name}:\n{signature}"
            detail.update(name=name, scope=fact["scope"], signature_sha256=sha256(signature),
                          propositions=len(propositions))
            candidate = replace(item, name=name, kind="signature", text=text)
        else:
            candidate = item
        # An imported fact cannot refer to a definition of this file.
        required = target.vocabulary.needed(candidate.text, before=0 if item.origin else item.start)
        example = with_reference_proof(item, target.proof_sources)
        if status == "resolved" and example.proof_example is not None:
            example = replace(candidate, proof_example=example.proof_example,
                              text=candidate.text + "\n(* Proof example from the Isabelle snapshot. *)\n"
                              + example.proof_example.body)
        visible.append(candidate)
        with_proof = example.proof_example is not None and (
            selection.add([*required, example]) or selection.add([example]))
        if with_proof or selection.add([*required, candidate]) or selection.add_optional(candidate):
            if with_proof:
                detail["reference_proof"] = example.proof_example.metadata
            omitted = [entry.name for entry in required if selection.span_key(entry) not in selection.items]
            if omitted:
                detail["omitted_vocabulary"] = omitted
            added_names.add(name)
            detail["selection"] = "selected"
        else:
            detail["selection"] = "over_budget"
    names = [entry["requested"].rsplit(".", 1)[-1] for entry in evidence if entry["selection"] == "over_budget"]
    names = selection.add_names(FURTHER_FACTS, list(dict.fromkeys([*names, *target.further_names])))
    context, info = selection.finish([*target.definitions, *visible])
    info["further_fact_names"] = names
    info["imported_context"] = target.imports
    info["unshortlisted_facts"] = target.fact_count - len(target.facts)
    info["fact_availability"] = "native_before_oracle" if inspection is not None else "snapshot_only"
    return context, info, evidence

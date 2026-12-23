"""Index explicit HOL Light references from pinned dataset inputs."""

from __future__ import annotations

from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass
from functools import cached_property, lru_cache
from pathlib import Path, PurePosixPath

from ..hundred_theorems_pipeline.hol_syntax import phrases, prove_call, tokens
from ..most_match_pipeline.aligned_data import TOPICS
from ..babel_formal_pipeline.common import fingerprint, repo_path, sha256
from ..most_match_pipeline.common import DATASET_ROOT, SOURCE as MOST_MATCH_SOURCE
from ..most_match_pipeline.context import Snippet
from .contracts import ContextConfig, SelectionFailure
from .datasets import aligned_topic

DEFINITION_CALLS = {"define", "define_type", "new_basic_definition", "new_definition", "new_inductive_definition",
                    "new_inductive_set", "new_nested_recursive_definition", "new_recursive_definition",
                    "new_specification", "new_type_definition"}
LOAD_CALLS = {"needs", "loadt", "loads"}
MAX_PROGRAM_CHARS = 400
QUOTE = chr(96)


@dataclass(frozen=True)
class Binding:
    name: str
    start: int
    end: int
    kind: str
    statement: str = ""
    proof: str = ""
    alias: str = ""


def composed_statement(rhs):
    """Return the proposition of a call such as (CONJ_PAIR o prove) (term, proof)."""
    for i, item in enumerate(rhs):
        if item.text == ")":
            if rhs[0].text == "(" and rhs[i - 1].text == "prove" and len(rhs) > i + 2 and rhs[i + 2].kind == "term":
                return rhs[i + 2].text[1:-1].strip()
            break
    return ""


class SourceIndex:
    def __init__(self, text: str, config: ContextConfig):
        self.text = text
        self.bindings = defaultdict(list)
        self.loads = []
        self.commands = []  # Spans of the phrases that bind no name, such as needs "..." and prioritize_real().
        self.opaque_phrases = []
        if len(text) > config.max_source_chars:
            raise SelectionFailure("source_scan_limit", "HOL Light file exceeds max_source_chars")
        for number, phrase in enumerate(phrases(tokens(text)), 1):
            if number > config.max_source_phrases:
                raise SelectionFailure("source_scan_limit", "HOL Light file exceeds max_source_phrases")
            head = phrase[0]
            if head.text in LOAD_CALLS:
                literal = phrase[1].text[1:-1] if len(phrase) == 3 and phrase[1].kind == "string" else None
                self.loads.append({"command": head.text, "path": literal, "offset": head.start,
                                   "status": "unresolved_load" if literal else "unsupported_load"})
            if head.text != "let":
                self.commands.append((head.start, phrase[-1].end))
                continue
            equal = next((i for i, item in enumerate(phrase) if item.text == "="), None)
            if equal is None:
                self.opaque_phrases.append(head.start)
                continue
            lhs = phrase[1:equal]
            rhs = phrase[equal + 1:-1]
            end = phrase[-1].end
            if len(lhs) != 1 or lhs[0].kind != "word" or not rhs:
                kind = "definition" if rhs and rhs[0].text in DEFINITION_CALLS else "opaque"
                if kind == "opaque":
                    self.opaque_phrases.append(head.start)
                # A pattern can shadow a prior binding. Bind each of its possible names
                # here instead of resolving through it to an older declaration.
                names = [item.text for item in lhs if item.kind == "word" and item.text != "rec"]
                for name in dict.fromkeys(names):
                    self.bindings[name].append(Binding(name, head.start, end, kind, composed_statement(rhs)))
                continue
            name = lhs[0].text
            kind, statement, proof, alias = "opaque", composed_statement(rhs), "", ""
            if rhs[0].text == "prove":
                try:
                    term, comma, close = prove_call(phrase, equal + 1)
                except ValueError:
                    pass
                else:
                    if close == len(phrase) - 2:
                        statement = phrase[term].text[1:-1].strip()
                        proof = text[phrase[comma].end:phrase[close].start].strip()
                        if statement and proof:
                            kind = "theorem"
            elif rhs[0].text in DEFINITION_CALLS:
                kind = "definition"
            elif len(rhs) == 1 and rhs[0].kind == "word":
                kind, alias = "alias", rhs[0].text
            self.bindings[name].append(Binding(name, head.start, end, kind, statement, proof, alias))
        self.starts = {name: [binding.start for binding in group] for name, group in self.bindings.items()}

    def preceding(self, name, before):
        starts = self.starts.get(name, ())
        at = bisect_left(starts, before)
        return self.bindings[name][at - 1] if at else None

    def reference(self, binding):
        """Return the declaration without its proof, or None for a program that is long or contains proofs."""
        text = self.text[binding.start:binding.end]
        kind = "definition" if binding.kind == "definition" else "statement" if binding.statement else "program"
        if kind == "statement":
            text = f"{text.split('=', 1)[0].rstrip()} = {QUOTE}{binding.statement}{QUOTE};;"
        elif any(item.text == "prove" for item in tokens(text)) or kind == "program" and len(text) > MAX_PROGRAM_CHARS:
            return None
        return Snippet(binding.name, kind, binding.start, binding.end, text)

    @cached_property
    def definitions(self):
        """The definitions in file order. A definition that binds several names appears once."""
        found = {}
        for group in self.bindings.values():
            for binding in group:
                if binding.kind == "definition":
                    found.setdefault(binding.start, binding)
        references = (self.reference(found[start]) for start in sorted(found))
        return [snippet for snippet in references if snippet is not None]

    def describe(self, binding):
        return {"name": binding.name, "span": [binding.start, binding.end], "kind": binding.kind,
                "declaration_sha256": sha256(self.text[binding.start:binding.end]),
                "statement_sha256": sha256(binding.statement),
                "proof_sha256": sha256(binding.proof)}


@dataclass(frozen=True)
class SourceView:
    index: SourceIndex
    root: Binding | None
    proof_path: str
    proof_sha256: str

    def identity(self, binding):
        return fingerprint([self.proof_path, self.proof_sha256, binding.start, binding.end])


def read_pinned_source(path: Path, max_chars: int, digest: str):
    if path.stat().st_size > max_chars * 4:
        raise SelectionFailure("source_scan_limit", f"source file exceeds the scan budget: {path.name}")
    text = path.read_text(encoding="utf-8")
    if len(text) > max_chars:
        raise SelectionFailure("source_scan_limit", f"source file exceeds the scan budget: {path.name}")
    if sha256(text) != digest:
        raise SelectionFailure("source_snapshot_mismatch", f"source file changed since extraction: {path.name}")
    return text


@lru_cache(maxsize=4)
def index_source(text, config):
    return SourceIndex(text, config)


def _read_most_match(record, config, dataset_root):
    metadata = record["metadata"]
    proof_path = repo_path(PurePosixPath(metadata["hol_light_proof_path"].replace("\\", "/")))
    allowed = {stem + ".ml" for stem in TOPICS.get(record["topic"], ())}
    if proof_path.name not in allowed or proof_path.parent != repo_path(dataset_root) / "proofs" / "hol-light":
        raise SelectionFailure("source_snapshot_mismatch", "record does not identify an allowed most-match file")
    digest = metadata["hol_light_proof_sha256"]
    return (read_pinned_source(proof_path, config.max_source_chars, digest),
            proof_path.relative_to(repo_path(".")).as_posix(), digest)


def _read_aligned(record, config):
    topic = aligned_topic(record)
    metadata = record["metadata"]
    hashes = {
        "hol_light_proof_sha256": topic.hol_light_proof_sha256,
        "hol_light_stmt_sha256": topic.hol_light_stmt_sha256,
        "isabelle_stmt_sha256": topic.isabelle_stmt_sha256,
    }
    if (any(metadata.get(name) != value for name, value in hashes.items())
            or record["hol_light_reference_context"] != topic.hol_light_stmt_content
            or record["isabelle_theory_template"] != topic.isabelle_stmt_content):
        raise SelectionFailure("source_snapshot_mismatch", "aligned input differs from dataset snapshot; re-extract records")
    return topic.hol_light_proof_content, topic.proof_origin("hol-light"), topic.hol_light_proof_sha256


def load_source(record, config, *, dataset_root=DATASET_ROOT):
    text, path, digest = (_read_most_match(record, config, dataset_root) if record["source"] == MOST_MATCH_SOURCE
                          else _read_aligned(record, config))
    index = index_source(text, config)
    name = record["hol_light_target_name"]
    start, end = record["metadata"]["hol_light_declaration_span"]
    binding = index.preceding(name, start + 1)
    if (binding is None or binding.kind != "theorem" or (binding.start, binding.end) != (start, end)
            or binding.statement != record["hol_light_statement"] or binding.proof != record["hol_light_proof"]):
        raise SelectionFailure("source_snapshot_mismatch", "selected proof does not match its pinned declaration")
    return SourceView(index, binding, path, digest)

"""Bounded static traversal of HOL Light proof references."""

from __future__ import annotations

from collections import deque
from dataclasses import replace

from ..hundred_theorems_pipeline.hol_syntax import tokens
from .source_loads import LoadCatalog, LoadTimeline, Location
from .vocabulary import source_vocabulary


def proof_words(proof):
    """Return the OCaml words of a proof, and those that can be local names in it."""
    items = tokens(proof)
    # Conservative for simple let/function patterns. Suppress a possible local
    # binding throughout this proof fragment rather than attributing it globally.
    local = set()
    for i, item in enumerate(items):
        if item.text not in {"let", "fun"}:
            continue
        for j in range(i + 1, len(items)):
            part = items[j]
            if part.text == "=" or (part.text == "-" and j + 1 < len(items) and items[j + 1].text == ">"):
                break
            if part.kind == "word":
                local.add(part.text)
    return list(dict.fromkeys(item.text for item in items if item.kind == "word")), local


def _resolve(name, parent, root, *, preceding, known):
    aliases, seen = [], set()
    location = parent
    for _ in range(9):
        if name == root.binding.name:
            return None, "excluded_target", aliases
        candidate = preceding(name, location)
        if candidate is None:
            if name in seen:
                return None, "cycle_or_forward_alias", aliases
            return None, "not_yet_bound" if name in known else "unresolved_reference", aliases
        binding = candidate.binding
        if binding.kind != "alias":
            status = {"theorem": "resolved_alias" if aliases else "explicit_reference",
                      "definition": "definition_reference", "opaque": "unsupported_binding"}[binding.kind]
            return candidate, status, aliases
        if len(aliases) == 8:
            break
        aliases.append(binding.name)
        seen.add(name)
        name, location = binding.alias, candidate
    return None, "alias_limit", aliases


def walk(source, config, *, catalog=None):
    """Follow theorem names from the root proof.

    Returns the followed helpers, name hints for Isabelle facts, the graph, and
    the other earlier declarations that the visited proofs name.
    """
    timeline = LoadTimeline(source, catalog or LoadCatalog(config)) if config.cross_file else None
    root = timeline.root if timeline else Location(source, source.root)
    known = timeline.known if timeline else source.index.bindings

    def preceding(name, location):
        if timeline:
            return timeline.preceding(name, location)
        binding = source.index.preceding(name, location.binding.start)
        return Location(source, binding) if binding is not None else None

    pending = deque([(root, 0)])
    reached = {root.identity: 0}
    helpers, edges, hints = [], [], []
    references = {}
    while pending:
        parent, depth = pending.popleft()
        words, local = proof_words(parent.binding.proof)
        names = [name for name in words if name in known]
        names.extend(name for name in words if name not in known and name not in local
                     and name.isupper() and "_" in name and not name.endswith("_TAC"))
        if len(names) > config.max_edges_per_node:
            edges.append({"parent": parent.identity, "status": "edge_scan_limit",
                          "omitted": len(names) - config.max_edges_per_node})
        for name in names[:config.max_edges_per_node]:
            edge = {"parent": parent.identity, "name": name, "depth": depth + 1}
            edges.append(edge)
            if name in local:
                edge["status"] = "possible_local_binding"
                continue
            child, status, aliases = _resolve(name, parent, root, preceding=preceding, known=known)
            edge["status"] = status
            if aliases:
                edge["alias_chain"] = aliases
            if status in {"explicit_reference", "resolved_alias", "definition_reference", "unresolved_reference"}:
                hints.append(name)
            if child is None:
                if name not in known and not aliases and status == "unresolved_reference":
                    edge["status"] = "unresolved_identifier"
                continue
            binding = child.binding
            hints.append(binding.name)
            edge.update(child=child.identity, child_name=binding.name, child_span=[binding.start, binding.end])
            if timeline:
                edge.update(child_source_path=child.source.proof_path,
                            cross_file=child.source.proof_path != parent.source.proof_path)
            if binding.kind != "theorem":
                references.setdefault(child.identity, (child, edge))
                continue
            if child.identity in reached:
                edge["shared_child"] = True
                continue
            if depth >= config.dependency_depth or len(helpers) >= config.max_helpers:
                limit = "depth_limit" if depth >= config.dependency_depth else "node_limit"
                edge.update(status=limit, evidence=status)
                references.setdefault(child.identity, (child, edge))
                continue
            reached[child.identity] = depth + 1
            helpers.append(child)
            pending.append((child, depth + 1))
    nodes = []
    for location in [root, *helpers]:
        node = {**location.source.index.describe(location.binding), "id": location.identity,
                "depth": reached[location.identity]}
        if timeline:
            node.update(timeline.provenance(location))
        nodes.append(node)
    graph = {
        "source_path": source.proof_path, "source_sha256": source.proof_sha256,
        "root": root.identity, "nodes": nodes, "edges": edges,
        "loads": [item for item in source.index.loads if item["offset"] < root.binding.start],
        "opaque_prior_phrases": sum(offset < root.binding.start for offset in source.index.opaque_phrases),
        "coverage": "static_same_file_references",
    }
    if timeline:
        graph.update(loads=timeline.loads, coverage="static_ordered_load_references",
                     load_manifest_sha256=timeline.catalog.sha256,
                     loaded_files=len(timeline.units) - 1)
    return helpers, list(dict.fromkeys(hints)), graph, list(references.values())


class References:
    """Declarations without their proofs, each with the earlier definitions that it names."""

    def __init__(self, source):
        self.source = source
        self.root = source.index.reference(source.root)
        self.vocabularies = {}

    def vocabulary(self, unit):
        if unit.proof_path not in self.vocabularies:
            before = self.root.start if unit.proof_path == self.source.proof_path else len(unit.index.text)
            self.vocabularies[unit.proof_path] = source_vocabulary(
                [item for item in unit.index.definitions if item.start < before])
        return self.vocabularies[unit.proof_path]

    def find(self, location):
        """Return the declaration, or None for a long program, and the definitions behind it."""
        unit = location.source
        snippet = unit.index.reference(location.binding)
        if snippet is None:
            return None, []
        found = [snippet, *self.vocabulary(unit).needed(snippet.text, before=snippet.start)]
        if unit.proof_path != self.source.proof_path:
            found = [replace(item, origin=unit.proof_path) for item in found]
        return found[0], found[1:]

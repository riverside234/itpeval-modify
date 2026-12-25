"""Fit whole reference packages without spending mandatory scope space."""

from itertools import groupby
from pathlib import PurePosixPath
import re

from ..most_match_pipeline.common import sha256
from ..most_match_pipeline.context import snippet_proof_metadata
from .contracts import SelectionFailure


TRAILING_COMMENTS = re.compile(r"(?:\s*\(\*(?:(?!\*\)).)*\*\))*\s*\Z", re.S)
# What the masking left of a proof: sorry, after the facts of a method that is gone.
MASKED_PROOF = re.compile(r"""(?:\s*\b(?:using|unfolding)\b[^"()]*)?\s*\bsorry\Z""")


def render_declaration(snippet):
    # A comment after a declaration usually describes the next one.
    text = MASKED_PROOF.sub("", TRAILING_COMMENTS.sub("", snippet.text, count=1))
    return "\n".join(line.rstrip() for line in text.splitlines() if line.strip())


def render_snippets(snippets):
    """Show the declarations alone. Name each imported file once, and repeat the header of a closed block."""
    parts, previous = [], ""

    def place(snippet):
        # Isabelle has printed a signature with its full name and all its premises.
        return ("", "") if snippet.kind == "signature" else (snippet.origin, snippet.block)

    for (origin, block), group in groupby(snippets, key=place):
        text = "\n\n".join(map(render_declaration, group))
        if block:
            text = f"{block}\nbegin\n{text}\nend"
        if origin and origin != previous:
            text = f"(* from {PurePosixPath(origin).name} *)\n{text}"
        previous = origin
        parts.append(text)
    return parts


class Selection:
    def __init__(self, budget, required):
        self.budget = budget
        self.chars = 0
        self.items = {}
        self.omitted = {}
        self.names = ""
        if not self.add(required):
            raise SelectionFailure("mandatory_context_overflow", "active scope or masked target exceeds its reference cap")

    @staticmethod
    def span_key(snippet):
        return (snippet.origin, snippet.start, snippet.end)

    def add(self, snippets):
        new = {self.span_key(snippet): snippet for snippet in snippets
               if self.span_key(snippet) not in self.items}
        # Declarations of the same file or block can share their header, and then need less.
        cost = sum(len(render_snippets([item])[0]) + 2 for item in new.values())
        if new and not self.items:
            cost -= 2
        if self.chars + cost > self.budget:
            return False
        self.items.update(new)
        self.chars += cost
        return True

    def add_optional(self, snippet, required=()):
        anchor = self.span_key(snippet)
        if anchor in self.omitted:
            return False
        if not self.add([*required, snippet]):
            self.omitted[anchor] = "over_budget"
            return False
        return True

    def add_names(self, title, names):
        """List as many names as fit after the declarations. Return those names."""
        room = self.budget - self.chars - len(f"\n\n(* {title}:  *)")
        while names and len(", ".join(names)) > room:
            names = names[:-1]
        if names:
            self.names = f"(* {title}: {', '.join(names)} *)"
            self.chars += len(self.names) + 2
        return names

    def finish(self, candidates, *, shown=()):
        """Render the selection without the snippets that the prompt shows elsewhere."""
        repeated = {self.span_key(item) for item in shown}
        selected = [self.items[key] for key in sorted(self.items)]
        parts = render_snippets([item for item in selected if self.span_key(item) not in repeated])
        context = "\n\n".join([*parts, self.names] if self.names else parts)
        if not context:
            context = "(* No other declarations were selected. *)"
        info = {"budget_chars": self.budget, "selected_chars": len(context), "sha256": sha256(context),
                "candidate_snippets": len(candidates),
                "selected_snippets": [
                    {"name": item.name, "kind": item.kind, "span": [item.start, item.end],
                     "origin": item.origin, "sha256": sha256(item.text), **snippet_proof_metadata(item),
                     **({"shown_elsewhere": True} if self.span_key(item) in repeated else {})} for item in selected],
                "omitted_snippets": sum(self.span_key(item) not in self.items for item in candidates),
                "over_budget_snippets": len(self.omitted)}
        return context, info

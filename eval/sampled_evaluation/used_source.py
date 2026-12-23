"""Cut a HOL Light file down to what one theorem uses, with every declaration kept complete."""

from __future__ import annotations

from collections import defaultdict
import re

from eval.pipeline.hol_light_to_isabelle.context_helpers.dependencies import proof_words
from eval.pipeline.hol_light_to_isabelle.context_helpers.source_index import DEFINITION_CALLS
from eval.pipeline.hol_light_to_isabelle.context_helpers.vocabulary import HOL_EQUATION, HOL_THEOREM_SUFFIX, untyped
from eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.hol_syntax import tokens

# HOL Light reads a run of letters or a run of symbols as one name.
HOL_NAME = re.compile(r"[\w']+|[\\!@#$%^&*\-+|<=>/?~.:]+")
NOTATIONS = ("parse_as_infix", "override_interface", "overload_interface", "make_overloadable")
# The commands of the dataset that register lemmas, with the start of the names of the tactics that use them.
REGISTERS = {"add_linear_invariants": "GEOM_", "add_translation_invariants": "GEOM_", "add_to_diff_net": "DIFF_CONV"}


def constants(declaration, infixes):
    """The constants, types and constructors that a declaration introduces, or nothing for other declarations."""
    items = tokens(declaration)
    call = next((i for i, item in enumerate(items) if item.text in DEFINITION_CALLS), len(items))
    # Strings hold type declarations, such as "vote = A | B", or the names of a specification.
    declared = [name for item in items[call:] if item.kind == "string"
                for name in re.findall(r"(?:\A|[=|])\s*([^\s=|]+)", item.text[1:-1])]
    term = next((item.text[1:-1] for item in items[call:] if item.kind == "term"), "")
    if declared or not term:
        return declared
    left = HOL_NAME.findall(re.sub(r"\A\s*!.*?\.\s", "", HOL_EQUATION.split(untyped(term), maxsplit=1)[0], flags=re.S))
    # Most definitions have the name of their constant. Otherwise it is the operator, or the first word.
    bound = {HOL_THEOREM_SUFFIX.sub("", item.text).casefold() for item in items[1:call] if item.kind == "word"}
    named = [name for name in left if name.casefold() in bound]
    operators = [name for name in left if name in infixes or not re.match(r"[\w'&$]", name)]
    return named[:1] or operators or left[:1]


def used_source(index, root):
    """The theorem and everything before it in the file that it uses, directly or through something that it uses.

    A proof uses the lemmas, tactics and other declarations that it names. A term uses the definitions of its
    constants and their notation. Commands such as needs "..." and prioritize_real() always stay.
    """
    def text(span):
        return index.text[slice(*span)]

    declarations = {(item.start, item.end) for group in index.bindings.values() for item in group}
    # The file on e leaves out ;; twice, so a phrase can hold more declarations than the one that it starts with.
    joined = {found[1]: span for span in declarations
              for found in re.finditer(r"^let (\w*[A-Z]\w*)", text(span), re.MULTILINE) if found.start()}
    waiting, notations, registers = [(root.start, root.end)], [], []
    for span in index.commands:
        command = text(span)
        if command.startswith(NOTATIONS):
            notations.append((re.search(r'"([^"]*)"', command)[1], span))
        elif tactics := [tactic for register, tactic in REGISTERS.items() if register in command]:
            registers.append((tactics[0], span))
        elif span[1] <= root.start:
            waiting.append(span)
    introducing = defaultdict(list)
    for name, span in notations:
        introducing[name].append(span)
    infixes = set(introducing)
    for span in declarations:
        if any(call in text(span) for call in DEFINITION_CALLS):
            for name in constants(text(span), infixes):
                introducing[name].append(span)

    used = set()
    while waiting:
        span = waiting.pop()
        if span in used:
            continue
        used.add(span)
        words, local = proof_words(text(span))
        # The second word is the declared name. In "let A = GSYM A" the last A is an earlier declaration.
        names = [name for name in words if name not in local or name in words[:2]]
        found = [(item.start, item.end) if (item := index.preceding(name, span[0])) else joined.get(name) for name in names]
        found += [command for tactic, command in registers if any(name.startswith(tactic) for name in names)]
        for item in tokens(text(span)):
            if item.kind in {"term", "string"}:
                for name in HOL_NAME.findall(item.text):
                    found += introducing.get(name, ())
        waiting += [item for item in found if item and item[1] <= span[0]]
    return "\n\n".join(map(text, sorted(used)))

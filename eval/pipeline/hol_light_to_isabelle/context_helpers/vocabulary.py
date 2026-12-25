"""Find the earlier definitions that a statement or proof depends on."""

from collections import defaultdict
import re

from ..most_match_pipeline.context import IDENTIFIER, STOP

HOL_OPERATOR = re.compile(r"[^\w\s'\"`(){}\[\],;.:!?\\]{2,}")
HOL_LOGIC = {"->", "==>", "<=>", "<=", ">=", "--", "=="}
HOL_EQUATION = re.compile(r"<=>|(?<![<>=/\\])=(?![=>])")
HOL_THEOREM_SUFFIX = re.compile(r"_(?:RULES|INDUCT|CASES|RECURSION)\Z")
ISABELLE_ESCAPE = re.compile(r"\\<[^>]+>")
# A declaration can have a marker, a mode such as (input) or (in group), and type parameters before its name.
ISABELLE_NAME = re.compile(r"""\A\w+\s*(?:\\<\^marker>\\<open>.*?\\<close>\s*)?(?:\([^()]*\)\s*|'\w+\s+)*"?\s*"""
                           r"([A-Za-z_][\w']*)", re.S)
MIXFIX = re.compile(r'\(\s*(?:(?:infix[lr]?|binder)\s+)?(?:"([^"]+)"|\\<open>(.+?)\\<close>)\s*(?=[\[\d)])')
DEFINING_KINDS = {"definition", "abbreviation", "fun", "primrec", "datatype", "type_synonym", "inductive",
                  "inductive_set", "function", "record", "notation", "locale", "class", "coinductive",
                  "coinductive_set", "codatatype", "partial_function", "lift_definition", "typedef", "quotient_type"}
INSTANCE_TYPE = re.compile(r"\Ainstantiation\s+([A-Za-z_][\w']*)")
# In definition distance_def: "distance A B = ..." the constant is on the left of the equation. A short word
# there is an argument of an operator.
NAMED_EQUATION = re.compile(r"""\A\s*(?:\[[^\]]*\]\s*)?:\s*(?:"|\\<open>)\s*\(*([A-Za-z_][\w']{2,})""")


class Vocabulary:
    """Definitions of one source, indexed by the names and notation they introduce."""

    def __init__(self, definitions, introduced, mentioned):
        self.definitions = definitions
        self.mentioned = mentioned
        self.by_name = defaultdict(list)
        self.notation = []
        for item in definitions:
            names, symbols = introduced(item)
            for name in names:
                self.by_name[name].append(item)
            self.notation.extend((parts, item) for parts in symbols)

    def _named(self, text):
        for name in self.mentioned(text):
            yield from self.by_name.get(name, ())
        for parts, item in self.notation:
            if all(part in text for part in parts):
                yield item

    def needed(self, text, *, before=None, depth=1):
        """Return the definitions named in text, then those that they name in turn."""
        found = {}
        texts = [text]
        for _ in range(depth):
            reached = []
            for item in (item for part in texts for item in self._named(part)):
                # Later declarations of the same file are not in scope.
                if item not in found and (item.origin or before is None or item.start < before):
                    found[item] = None
                    reached.append(item.text)
            texts = reached
        return list(found)


def untyped(term):
    """Drop HOL Light type annotations, which name types and not constants."""
    kept, i = [], 0
    while i < len(term):
        if term[i] != ":" or term[i:i + 2] == "::":
            kept.append(term[i])
            i += 1
            continue
        depth, i = 0, i + 1
        while i < len(term) and (term[i].isalnum() or term[i] in "_ \n\t->^#+,()"):
            depth += (term[i] == "(") - (term[i] == ")")
            if depth < 0:
                break
            i += 1
    return "".join(kept)


def hol_mentioned(text):
    names = [word.casefold() for word in IDENTIFIER.findall(text) if len(word) > 1 and word not in STOP]
    return dict.fromkeys(names + [mark for mark in HOL_OPERATOR.findall(text) if mark not in HOL_LOGIC])


def hol_introduced(snippet):
    """The names that a HOL Light definition binds and the constants, types or constructors it introduces."""
    bound, body = snippet.text.split("=", 1)
    names = IDENTIFIER.findall(bound)[1:]  # after let
    # An inductive definition binds path_RULES, path_INDUCT and path_CASES for the constant path.
    names += [HOL_THEOREM_SUFFIX.sub("", name) for name in names]
    # Strings hold type declarations, such as "tree = Leaf | Node tree tree", or names.
    for declared in re.findall(r'"([^"]*)"', body):
        names += re.findall(r"(?:\A|[=|])\s*([A-Za-z_][\w']*)", declared)
    if chr(96) in body and "new_inductive_" not in body:
        left = HOL_EQUATION.split(untyped(body.split(chr(96))[1]), maxsplit=1)[0]
        # Words such as x, xs and G' on the left are arguments.
        names += [name for name in hol_mentioned(left) if len(name.strip("'")) > 2 or not IDENTIFIER.match(name)]
    return dict.fromkeys(name.casefold() for name in names), ()


def isabelle_mentioned(text):
    # Escapes such as \<And> are syntax, not references to a constant And.
    return dict.fromkeys(IDENTIFIER.findall(ISABELLE_ESCAPE.sub(" ", text)))


def isabelle_introduced(snippet):
    """The declared names, constructors and notation of an Isabelle definition."""
    text = snippet.text
    declared = ISABELLE_NAME.match(text)
    names = [] if snippet.kind == "notation" else [declared[1] if declared else snippet.name]
    if snippet.kind == "definition" and declared:
        names += NAMED_EQUATION.findall(text[declared.end():])
    # The operations of a type class belong to the type that the block instantiates.
    names += INSTANCE_TYPE.findall(snippet.block)
    if snippet.kind == "datatype":
        names += re.findall(r"[=|]\s*(?:\w+\s*:\s*)?([A-Za-z_][\w']*)", text)
    elif snippet.kind in {"fun", "function", "primrec", "inductive", "inductive_set"}:
        names += re.findall(r"\band\s+([A-Za-z_][\w']*)", text.split("where", 1)[0])
    symbols = []
    for quoted, cartouche in MIXFIX.findall(text):
        # An unescaped underscore marks an argument, and '_ stands for the character.
        template = (quoted or cartouche).replace("'_", "\0")
        parts = [part.replace("\0", "_") for part in re.split(r"[\s_/()]+", template)]
        parts = [part for part in parts if part.strip("',.;:|0123456789")]
        if parts:
            symbols.append(parts)
    return dict.fromkeys(names), symbols


def source_vocabulary(snippets):
    return Vocabulary([item for item in snippets if item.kind == "definition"], hol_introduced, hol_mentioned)


def target_vocabulary(snippets):
    return Vocabulary([item for item in snippets if item.kind in DEFINING_KINDS], isabelle_introduced, isabelle_mentioned)

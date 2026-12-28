"""What a reader needs to understand an Isabelle statement, and nothing that helps to prove it.

`statement_context` cuts the theory of a theorem down to the contexts that are open around it, with the assumptions of
a locale, and to the definitions and notation behind its words, together with everything that these use in turn. It
reads only Isabelle sources: the theory up to the theorem, and the imported theories that the dataset holds or that
belong to the Archive of Formal Proofs. Lemmas, proofs, comments and proof settings such as `declare` never appear.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field
from functools import cached_property, lru_cache
from pathlib import Path
import re
import string

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import repo_path, sha256
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.isabelle_syntax import OUTER_COMMANDS
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.runtime import DEFAULT_THEORY_IMPORTS
from eval.pipeline.hol_light_to_isabelle.context_helpers.afp_imports import AFP_THEORIES
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.common import DATASET_ROOT
from eval.pipeline.hol_light_to_isabelle.most_match_pipeline.context import theory_header

POLICY = "statement_definitions_v1"
SNAPSHOTS = tuple(f"{Path(DATASET_ROOT).parent.as_posix()}/{part}/stmts/isabelle" for part in ("afp", "hol"))
DISTRIBUTION = re.compile(r"(?:HOL|Pure|Main|Complex_Main|Tools|FOL|ZF)\b")

EQUATIONS = {"definition", "abbreviation", "fun", "function", "primrec", "primcorec", "corec", "partial_function"}
CONSTANTS = EQUATIONS | {"inductive", "inductive_set", "coinductive", "coinductive_set", "lift_definition",
                         "quotient_definition", "consts", "axiomatization"}
DATATYPES = {"datatype", "codatatype", "nominal_datatype"}
TYPES = {"typedef", "quotient_type", "type_synonym", "typedecl", "record"}
BUNDLES = {"bundle", "open_bundle"}
BLOCKS = BUNDLES | {"locale", "class", "context", "instantiation", "overloading"}
INTERPRETATIONS = {"interpretation", "global_interpretation"}
NOTATION = {"notation", "type_notation", "syntax"}
CANCELLED = {"no_notation", "no_type_notation", "no_syntax"}
SYNTAX_LINKS = {"syntax_consts", "syntax_types"}
DEFINING = (CONSTANTS | DATATYPES | TYPES | BLOCKS | INTERPRETATIONS | NOTATION | CANCELLED | SYNTAX_LINKS
            | {"specification", "translations", "unbundle", "theory"})
# `include` and `includes` belong to the header of a context or theorem.
COMMANDS = (OUTER_COMMANDS | SYNTAX_LINKS) - {"include", "includes"}
# Commands that the shared table lacks. Some are ordinary words, so they count only at the start of a line.
LINE_COMMANDS = set("""open_bundle nominal_datatype corec quotient_definition type_notation no_type_notation
inductive_cases inductive_simps fun_cases simps_of_case case_of_simps parse_translation print_translation
typed_print_translation parse_ast_translation print_ast_translation method alias type_alias adhoc_overloading
no_adhoc_overloading nitpick_params sledgehammer_params bnf copy_bnf free_constructors functor derive rep_datatype
old_rep_datatype""".split())
# A declaration ends at the first of these, because the rest only justifies it.
PROOFS = {"by", "proof", "apply", "sorry", "using", "unfolding", "supply", "subgoal", "parametric", "."}
NAMING = {"fixes", "for", "constrains", "obtains"}
ELEMENTS = NAMING | {"assumes", "defines", "notes", "shows", "includes", "rewrites"}
KEYWORDS = ELEMENTS | set("""and where is if in open structure infix infixl infixr binder input output morphisms monos
begin overloaded no opening CONST XCONST let then else case of""".split())
BINDERS = set(r"""\<forall> \<exists> \<nexists> \<lambda> \<And> \<Sum> \<Prod> \<Union> \<Inter> \<Squnion> \<Sqinter>
\<integral> \<Pi> \<Sigma> \<epsilon> \<iota> % SOME THE LEAST GREATEST ALL EX EX1 INF SUP LINT AE""".split())
EQUALITY = {"=", "==", r"\<equiv>", r"\<longleftrightarrow>", "<->"}
# The constants of the basic type classes, with the ways to write them and what is defined through them.
OPERATIONS = {"zero": "0", "one": "1", "plus": r"+ \<Sum> sum", "minus": "-", "uminus": "-",
              "times": r"* ^ \<Prod> prod dvd", "divide": "/ div", "modulo": "mod", "less": "< >",
              "less_eq": r"\<le> \<ge> <= >=", "abs": r"\<bar>", "inf": r"\<sqinter>", "sup": r"\<squnion>",
              "bot": r"\<bottom>", "top": r"\<top>", "Inf": r"\<Sqinter>", "Sup": r"\<Squnion>"}
COMPARISONS = {word for name in ("less", "less_eq") for word in OPERATIONS[name].split()}

GREEK = """alpha beta gamma delta epsilon zeta eta theta iota kappa mu nu xi pi rho sigma tau upsilon phi chi psi omega
Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega""".split()
LETTER = r"(?:[A-Za-z]|\\<(?:%s)>)" % "|".join([*GREEK, *(c * 2 for c in string.ascii_letters), *string.ascii_letters])
NAME = rf"_?{LETTER}(?:(?:\\<\^sub>)?(?:{LETTER}|[0-9])|[_'])*"
LONG_NAME = rf"{NAME}(?:\.{NAME})*"
IDENTIFIER = re.compile(NAME)
OUTER = re.compile(rf"""(?P<string>"(?:[^"\\]|\\.)*")|(?P<cartouche>\\<open>|\u2039)|(?P<variable>'+{NAME}|\?{NAME})"""
                   rf"|(?P<name>{LONG_NAME})|(?P<number>\d+)|(?P<symbol>\\<\^?\w+>|::|\S)", re.S)
INNER = re.compile(rf"(?P<variable>'+{NAME}|\?{NAME})|(?P<name>{LONG_NAME})|(?P<number>\d+)"
                   r"|(?P<symbol>\\<\^?\w+>|<?\.\.+<?|::|[!#$%&*+\-/<=>@^|~]+|\S)")
OPERATOR = r"!#$%&*+\-/<=>@\^|~"  # The characters of operators such as **, for a regular expression.
CARTOUCHE = re.compile(r"\\<open>|\\<close>|\u2039|\u203a")
COMMENT = re.compile(r'\\<(?:comment|\^cancel|\^marker)>\s*(?:\\<open>|\u2039)|\(\*|\*\)|\\<open>|\\<close>|\u2039|\u203a|\\"|"')


def without_comments(text):
    """Drop comments, also those inside terms, and document tags."""
    kept, start, dropping, depth, cartouches, quoted = [], 0, "", 0, 0, False
    for found in COMMENT.finditer(text):
        mark = found[0]
        opens, closes = mark.endswith((r"\<open>", "\u2039")), mark in {r"\<close>", "\u203a"}
        if dropping:
            if dropping == "(*":
                depth += (mark == "(*") - (mark == "*)")
            else:
                depth += opens - closes
            if not depth:
                start, dropping = found.end(), ""
        elif opens and mark not in {r"\<open>", "\u2039"} or mark == "(*" and not (cartouches or quoted):
            kept.append(text[start:found.start()])
            dropping, depth = mark, 1
        elif mark == '"' and not cartouches:
            quoted = not quoted
        elif not quoted:
            cartouches += opens - closes
    if not dropping:
        kept.append(text[start:])
    return "".join(kept)


@dataclass(frozen=True)
class Item:
    kind: str  # term, name, variable, number or symbol
    text: str
    start: int
    end: int


def outer_items(text):
    """The words and symbols of theory text without comments. A quoted term is one item."""
    items, position = [], 0
    while found := OUTER.search(text, position):
        kind, content, position = found.lastgroup, found[0], found.end()
        if kind == "string":
            kind, content = "term", content[1:-1]
        elif kind == "cartouche":
            depth = 1
            while depth and (mark := CARTOUCHE.search(text, position)):
                depth += 1 if mark[0] in {r"\<open>", "\u2039"} else -1
                position = mark.end()
            if depth:
                raise ValueError("unterminated Isabelle cartouche")
            kind, content = "term", text[found.end():mark.start()]
        items.append(Item(kind, content, found.start(), position))
    return items


def _outline(items):
    """Leave out attributes and type variables, and mark the names of facts and selectors as labels."""
    result, depth = [], 0
    for item in items:
        if item.kind == "symbol" and item.text in "[]":
            depth += 1 if item.text == "[" else -1
        elif not depth and item.kind != "variable":
            if item.text == ":" and result and result[-1][0] in {"name", "term"}:
                result[-1] = "label", result[-1][1]
            else:
                result.append((item.kind, item.text))
    return result


def _delimiters(template):
    """The fixed parts of a notation such as "_ acts _", without those that are a mere bracket or comma."""
    symbols, parts, index = re.findall(r"\\<\^?\w+>|.", template, re.S), [""], 0
    while index < len(symbols):
        symbol, index = symbols[index], index + 1
        if symbol == "'" and index < len(symbols):  # It quotes the next symbol.
            parts[-1] += symbols[index].strip()
            index += 1
        elif symbol in {"_", "(", ")", "/", r"\<index>"} or symbol.isspace():
            parts.append("")
            if symbol == "(":  # The indentation or the properties of a block.
                depth = 0
                while index < len(symbols) and (depth or symbols[index].isdigit() or symbols[index] == r"\<open>"):
                    depth += (symbols[index] == r"\<open>") - (symbols[index] == r"\<close>")
                    index += 1
        else:
            parts[-1] += symbol
    return tuple(part for part in parts if part and part not in ",.;:|()[]{}")


def _occurs(part, term):
    """Whether a delimiter occurs in a term as a whole word or symbol."""
    if part not in term:
        return False
    before = (r"(?<!\\<\^bold>)" if part[0] == "\\" else r"(?<![\w'.])" if part[0].isalnum()
              else f"(?<![{OPERATOR}])" if re.match(f"[{OPERATOR}]", part) else "")
    after = r"(?!\\<\^b?su[bp]>)"  # With an index it is another symbol.
    if part.endswith(r"\<rbrakk>"):
        after += r"(?!\s*\\<Longrightarrow>)"  # These brackets hold the premises of a rule.
    elif re.search(r"[\w']\Z", part):
        after += r"(?![\w'])"
    elif re.search(rf"(?<!\w)[{OPERATOR}]\Z", part):
        after += f"(?![{OPERATOR}])"
    return re.search(before + re.escape(part) + after, term) is not None


def _expression(outline):
    """The instances of a locale expression, as prefix, whether the prefix is optional, and locale."""
    instances, prefix, optional, waiting = [], "", False, True
    for index, (kind, text) in enumerate(outline):
        if kind == "name" and text in ELEMENTS - {"for"}:
            break
        if (kind, text) == ("symbol", "+"):
            prefix, optional, waiting = "", False, True
        elif waiting and kind == "label":
            prefix = text
        elif waiting and kind == "name" and text not in KEYWORDS:
            if outline[index + 1:index + 2] == [("symbol", "?")]:  # As in "s?: group".
                prefix, optional = text, True
            else:
                instances.append((prefix, optional, text))
                waiting = False
    return instances


@dataclass(eq=False)
class Declaration:
    kind: str
    text: str
    start: int
    theory: Theory
    blocks: tuple  # The enclosing blocks, from the outside in, as declarations.
    outline: list
    names: dict = field(default_factory=dict)  # name -> what it names: constant, type, locale, ...
    notation: list = field(default_factory=list)  # (name, delimiters)
    target: str = ""  # The locale of "definition (in group)".
    parents: list = field(default_factory=list)  # The locale expression of a locale, class or interpretation.
    operations: frozenset = frozenset()  # What a definition in an instantiation gives a meaning to.
    included: set = field(default_factory=set)  # The bundles of "includes" and "opening".

    @property
    def label(self):
        names = [name for name, space in self.names.items() if space == "type"] or list(self.names)
        return names[0] if names else " ".join(self.text.split())[:60]

    @property
    def locale(self):
        """The locale or class that this block opens."""
        if self.kind in {"locale", "class"}:
            return next(iter(self.names), "")
        if self.kind == "context" and self.outline and self.outline[0][0] == "name" and self.outline[0][1] not in ELEMENTS:
            return self.outline[0][1]
        return ""

    @cached_property
    def terms(self):
        return [text for kind, text in self.outline if kind == "term"]

    @cached_property
    def fixed(self):
        """The variables that the declaration itself introduces."""
        found, section, naming = set(), "", False
        for kind, text in self.outline:
            if kind == "name" and text in ELEMENTS:
                section, naming = text, text in NAMING
            elif text in {"and", "|"} and kind != "term":
                naming = section in NAMING
            elif text in {"::", "where"} or kind == "term":
                naming = False
            elif naming and kind == "name":
                found.add(text)
        return found

    @cached_property
    def mentions(self):
        """The names that refer to something outside of the declaration, and whether only a constructor is meant."""
        found = {}
        for kind, text in self.outline:
            if kind == "name" and text not in KEYWORDS:
                found.setdefault((text, False))
            elif kind == "term":
                for mention in free_names(text, equation=self.kind in EQUATIONS):
                    found.setdefault(mention)
        return [(name, pattern) for name, pattern in found if name not in self.names and name not in self.fixed]

    @cached_property
    def symbols(self):
        """Every word, number and symbol of the terms, to find the operations of type classes."""
        return {found[0] for term in self.terms for found in INNER.finditer(term)}


def free_names(term, *, equation=False):
    """The names in a term that no binder introduces. The second value marks a name that may be a new variable.

    That is a name without arguments in a pattern, such as x and Nil on the left side of an equation. It refers to
    something only if it is a constructor.
    """
    items = [(found.lastgroup, found[0]) for found in INNER.finditer(term)]
    depths, brackets, opened = [], [], []  # For each item, how many brackets enclose it, and the last of them.
    for index, (_, text) in enumerate(items):
        if text in {")", "]", "}"} and opened:
            opened.pop()
        depths.append(len(opened))
        brackets.append(opened[-1] if opened else -1)
        if text in {"(", "[", "{"}:
            opened.append(index)

    def back(index, stops):
        """The last of these items before the index on the same level, or the bracket around it."""
        first = index - 1
        while first > brackets[index] and not (depths[first] == depths[index] and items[first][1] in stops):
            first -= 1
        return first

    def scope_end(index, *stops):
        return next((i for i in range(index + 1, len(items)) if depths[i] < depths[index]
                     or depths[i] == depths[index] and items[i][1] in stops), len(items))

    def variables(first, last):
        """The bound names of a binder, without their types and sets."""
        found, typed = set(), False
        for index in range(first, last):
            kind, text = items[index]
            if text in {"(", ")", ","}:
                typed = False
            elif text == "::":
                typed = True
            elif kind == "name" and not typed:
                found.add(text)
            elif kind == "symbol" and depths[index] == depths[first] and text != "_" and not text.startswith(r"\<^"):
                break  # As in "x \<in> A". The rest is no variable.
        return found

    scopes, patterns = [], []
    for index, (kind, text) in enumerate(items):
        if text == "." and kind == "symbol":
            first = back(index, BINDERS | {".", "|", r"\<longrightarrow>", r"\<Longrightarrow>", r"\<and>", r"\<or>"})
            inside = brackets[index]
            # In "{f x | x. P x}" the binder also covers what stands before it.
            begin = inside if inside >= 0 and (first == inside or items[first][1] == "|") else max(first, 0)
            scopes.append((begin, scope_end(index), variables(first + 1, index)))
        elif text == "let" and kind == "name":
            last = scope_end(index, "in")
            for begin in [index, *(i for i in range(index, last) if items[i][1] == ";")]:
                scopes.append((begin, scope_end(index), variables(begin + 1, last)))
        elif text in {r"\<Rightarrow>", "=>"} and ("name", "case") in items[:index]:
            first = back(index, {"of", "|"})
            if first >= 0 and items[first][1] in {"of", "|"}:
                patterns.append((first, index, scope_end(index, "|")))
    if equation:
        sign = next((i for i, (_, text) in enumerate(items) if text in EQUALITY and not depths[i]), 0)
        if not any(items[i][1] == "." and not depths[i] for i in range(sign)):
            patterns.append((max((i for i in range(sign) if items[i][1] == r"\<Longrightarrow>"), default=-1), sign, len(items)))

    def applied(index, first):
        """Whether a name in a pattern has arguments, as Fun has in "Fun f ts"."""
        return (index == first + 1 or items[index - 1][1] == "(") and index + 1 < len(items) and (
            items[index + 1][0] in {"name", "number"} or items[index + 1][1] in {"(", "[", "_", "{"})

    bound = [(sign, end, {items[i][1] for i in range(first + 1, sign) if items[i][0] == "name" and not applied(i, first)})
             for first, sign, end in patterns]
    for index, (kind, text) in enumerate(items):
        if kind == "name" and text not in KEYWORDS and not any(
                begin <= index < end and text in names for begin, end, names in scopes):
            yield text, any(first < index < sign and not applied(index, first) for first, sign, _ in patterns) or any(
                sign < index < end and text in names for sign, end, names in bound)


def _head(term):
    """What an equation defines: the constant or the operator on its left side."""
    items = [(found.lastgroup, found[0]) for found in INNER.finditer(term)]
    depth, left = 0, []
    for kind, text in items:
        if text in EQUALITY and not depth:
            break
        depth += (text in "([{") - (text in ")]}")
        left.append((kind, text, depth))
    else:
        return ""
    operator = next((text for kind, text, level in left if kind == "symbol" and not level and text not in "()[]{}_"
                     and not text.startswith(r"\<^") and text != "::"), "")
    return operator or next((text for kind, text, _ in left if kind in {"name", "number"}), "")


class Theory:
    """The definitional declarations of one theory text."""

    def __init__(self, text, *, origin="", imports=(), missing=()):
        self.origin, self.imports, self.missing = origin, list(imports), list(missing)
        text = without_comments(text)
        items = outer_items(text)
        commands = [index for index, item in enumerate(items) if item.kind == "name" and (
            item.text in COMMANDS or item.text in LINE_COMMANDS and not text[text.rfind("\n", 0, item.start) + 1:item.start].strip())]
        self.name, self.declarations = "", []
        stack, pending = [], None
        for index, following in zip(commands, [*commands[1:], len(items)]):
            kind = items[index].text
            if kind == "begin":
                stack.append(pending)
            elif kind == "end":
                if stack:
                    stack.pop()
            pending = None
            if kind not in DEFINING:
                continue
            body = items[index + 1:following]
            last = next((i for i, item in enumerate(body) if item.kind in {"name", "symbol"} and item.text in PROOFS), len(body))
            body = body[:last]
            lines = text[items[index].start:(body[-1] if body else items[index]).end].splitlines()
            if kind == "theory":
                self.name = body[0].text if body else ""
                continue
            declaration = Declaration(kind, "\n".join(line.rstrip() for line in lines if line.strip()), items[index].start,
                                      self, tuple(block for block in stack if block is not None), _outline(body))
            _describe(declaration)
            self.declarations.append(declaration)
            if kind in BLOCKS:
                pending = declaration
        self.open_blocks = tuple(block for block in stack if block is not None)
        self.by_name = defaultdict(list)
        for declaration in self.declarations:
            for name in declaration.names:
                self.by_name[name].append(declaration)

    @cached_property
    def ancestors(self):
        """All imported theories, the nearest first."""
        found = list(dict.fromkeys(self.imports))
        for theory in found:  # The list grows while it is read.
            found.extend(parent for parent in dict.fromkeys(theory.imports) if parent not in found)
        return found

    def first(self, *kinds):
        return [item for item in self.declarations if item.kind in kinds]


def _included(outline):
    words = [text for kind, text in outline if kind == "name"]
    return {second for first, second in zip(words, words[1:]) if first in {"includes", "opening"}}


def _describe(item):
    """Read off which names and notation a declaration introduces."""
    kind, outline = item.kind, item.outline
    item.included = _included(outline)
    # Groups before the name hold a mode, such as (sequential), or the locale of the declaration.
    while kind not in DATATYPES | {"specification"} and len(outline) > 1 and outline[0] == ("symbol", "("):
        close = next((i for i, part in enumerate(outline) if part == ("symbol", ")")), None)
        if close is None or any(part[0] == "term" for part in outline[:close]):
            break
        if outline[1] == ("name", "in"):
            item.target = outline[2][1]
        outline = outline[close + 1:]
    words = [text for part, text in outline if part == "name"]
    before = outline[:next((i for i, part in enumerate(outline) if part == ("symbol", "=")), len(outline))]

    def name(space, *found):
        item.names.update((text, space) for text in found if text and text not in KEYWORDS)

    if kind in CONSTANTS:
        stop = {"where", "is", "for"}
        end = next((i for i, part in enumerate(outline) if part[0] == "name" and part[1] in stop), None)
        declared = outline[:end]
        typed = [first[1] for first, second in zip(outline, outline[1:]) if second == ("symbol", "::")]
        if kind == "consts":
            name("constant", *typed)
        elif kind == "quotient_definition" and declared and declared[0][0] == "term":
            name("constant", *IDENTIFIER.findall(declared[0][1])[:1])
        elif kind in {"definition", "abbreviation"} and end is None and not (declared and declared[0][0] == "name"):
            head = _head(next((text for part, text in outline if part == "term"), ""))
            name("constant", *IDENTIFIER.findall(head)[:1] if IDENTIFIER.fullmatch(head) else ())
            item.operations = frozenset({head} - {""})
        else:
            starts = [0, *(i + 1 for i, part in enumerate(declared) if part == ("name", "and"))]
            name("constant", *(declared[i][1] for i in starts if i < len(declared) and declared[i][0] in {"name", "term"}))
        block = item.blocks[-1] if item.blocks else None
        if block is not None and block.kind == "overloading":
            item.operations = frozenset(found[0] for term in block.terms if (found := IDENTIFIER.match(term)))
        elif block is not None and block.kind == "instantiation":
            names = item.operations | {text.removesuffix("_" + block.outline[0][1]) for text in item.names if block.outline}
            symbols = {symbol: written.split() for written in OPERATIONS.values() for symbol in written.split()[:1]}
            item.operations = names.union(*(OPERATIONS.get(text, "").split() for text in names),
                                          *(symbols.get(text, ()) for text in names))
        else:
            item.operations = frozenset()
    elif kind in DATATYPES:
        state, depth, last = "type", 0, ""
        for index, (part, text) in enumerate(outline):
            if part == "symbol" and text in "()":
                depth += 1 if text == "(" else -1
            elif part == "label" and (depth or state == "constructor"):
                name("constant", text)  # A selector or a discriminator.
            elif depth:
                continue
            elif text == "=" and part == "symbol":
                name("type", last)
                name("constant", *(prefix + last for prefix in ("map_", "set_", "rel_", "pred_", "case_", "rec_", "size_")))
                state = "constructor"
            elif text == "|" and part == "symbol":
                state = "constructor"
            elif part == "name" and text == "and":
                state = "type"
            elif part == "name" and text in {"for", "where"}:
                break
            elif part in {"name", "term"}:
                if state == "constructor":
                    name("constant", text, "is_" + text)
                    state = "arguments"
                last = text
    elif kind in TYPES:
        last = [text for part, text in before if part in {"name", "term"} and text not in KEYWORDS]
        type_name = last[0] if last and kind == "typedecl" else last[-1] if last else ""
        name("type", type_name)
        if kind == "record":
            name("constant", *(first[1] for first, second in zip(outline, outline[1:]) if second == ("symbol", "::")))
        elif kind in {"typedef", "quotient_type"}:
            at = outline.index(("name", "morphisms")) if ("name", "morphisms") in outline else None
            name("constant", *([text for _, text in outline[at + 1:at + 3]] if at is not None else
                               [prefix + type_name for prefix in ("Rep_", "Abs_", "rep_", "abs_")]))
    elif kind in {"locale", "class"}:
        name("locale", *words[:1])
        item.parents = _expression(outline[len(before) + 1:])
        if kind == "class":
            name("constant", *item.fixed)
    elif kind in BUNDLES:
        name("bundle", *words[:1])
    elif kind in INTERPRETATIONS:
        item.parents = _expression(outline)
        name("prefix", *(prefix for prefix, _, _ in item.parents))
    elif kind == "specification":
        close = next((i for i, part in enumerate(outline) if part == ("symbol", ")")), 0)
        name("specification", *(text for part, text in outline[:close] if part == "name"))

    if kind == "locale":
        return  # Its notation belongs to its parameters, which its header shows.
    current = ""
    for index, (part, text) in enumerate(outline):
        if part in {"name", "term"} and (text in item.names or kind in NOTATION | CANCELLED and (
                not index or outline[index - 1] == ("name", "and") or outline[index + 1:index + 2] == [("symbol", "::")])):
            current = text
        if (part, text) == ("symbol", "("):
            group = outline[index + 1:index + 6]
            if group and group[0][0] == "name" and group[0][1] in {"infix", "infixl", "infixr", "binder"}:
                group = group[1:]
            if len(group) > 1 and group[0][0] == "term" and (group[1][0] == "number" or group[1] == ("symbol", ")")):
                if delimiters := _delimiters(group[0][1]):
                    item.notation.append((current, delimiters))


@lru_cache(maxsize=512)
def _read(path):
    text = path.read_text(encoding="utf-8")
    found = [_find(name, path) for name in theory_header(text)[1]]
    return Theory(text, origin=path.relative_to(repo_path(".")).as_posix(),
                  imports=[_read(item) for item in found if isinstance(item, Path)],
                  missing=[item for item in found if isinstance(item, str)])


def _find(name, here=None):
    """The source of an imported theory, its name if the archive is not installed, or None for the distribution."""
    if "/" in name:
        path = (here.parent / (name + ".thy")).resolve() if here else None
        return path if path and path.is_file() else None
    if "." not in name:
        folders = [here.parent] if here else []
        if here is None or any(here.parent == repo_path(folder) for folder in SNAPSHOTS):
            folders += map(repo_path, SNAPSHOTS)
        path = next((folder / (name + ".thy") for folder in folders if (folder / (name + ".thy")).is_file()), None)
        if path:
            return path
    # The checker finds the session of a bare name in the same table.
    qualified = DEFAULT_THEORY_IMPORTS.get(name, name)
    session, _, theory = qualified.rpartition(".")
    if not session or DISTRIBUTION.match(session):
        return None
    folder = repo_path(AFP_THEORIES) / session
    return next(iter([folder / (theory + ".thy")] if (folder / (theory + ".thy")).is_file()
                     else sorted(folder.glob(f"**/{theory}.thy"))), qualified)


class View:
    """What is in scope at one place of a theory."""

    def __init__(self, theory, start, blocks, target=""):
        self.theory, self.start, self.blocks = theory, start, blocks
        self.theories = [theory, *theory.ancestors]
        self.locales, self.prefixes = set(), defaultdict(set)
        for name in (*(block.locale for block in blocks), target):
            self._activate(name, self.locales)
        self.fixed = set().union(*(block.fixed for block in blocks), *(
            item.fixed for name in self.locales for item in self.lookup(name, {"locale"})))
        self.bundles = {}
        self.included = set().union(*(block.included for block in blocks))

    def _activate(self, name, active):
        if not name or name in active:
            return
        active.add(name)
        for item in self.lookup(name, {"locale"}):
            for prefix, optional, parent in item.parents:
                if not prefix or optional:
                    self._activate(parent, active)
                if prefix:
                    self._activate(parent, self.prefixes[prefix])

    def visible(self, theory):
        return [item for item in theory.declarations if theory is not self.theory or item.start < self.start]

    def lookup(self, name, spaces=None, accept=lambda item: True):
        """The declarations that a name refers to. The latest one counts, separately for constants, types and so on."""
        found = {}
        for theory in self.theories:
            for item in reversed(theory.by_name.get(name, ())):
                space = item.names[name]
                if ((theory is not self.theory or item.start < self.start) and space not in found
                        and (spaces is None or space in spaces) and accept(item)):
                    found[space] = item
        return list(found.values())

    def accessible(self, item):
        """Whether a declaration can be used without a qualifier."""
        for block in item.blocks:
            if block in self.blocks:
                continue
            if block.kind in BUNDLES:
                if not self.unbundled(block):
                    return False
            elif block.locale and not self._usable(block.locale, block):
                return False
        return not item.target or self._usable(item.target, item)

    def _usable(self, locale, item):
        # A class exports its constants. An unknown name belongs to the library, and there it is mostly a class.
        return locale in self.locales or all(found.kind == "class" for found in self.lookup(locale, {"locale"}))

    def unbundled(self, bundle):
        name = next(iter(bundle.names), "")
        if name in self.included:
            return True
        if name not in self.bundles:
            self.bundles[name] = self._last_use(name)
        return self.bundles[name] is not None

    def _last_use(self, name):
        """The command that activates a bundle here, or None."""
        for theory in self.theories:
            for item in reversed(self.visible(theory)):
                if item.kind == "open_bundle" and name in item.names:
                    return item
                if item.kind == "unbundle" and name in (words := [text for _, text in item.outline]):
                    return None if words[words.index(name) - 1:][:1] == ["no"] and words.index(name) else item
        return None

    def resolve(self, mention, pattern=False):
        qualifier, _, name = mention.rpartition(".")
        # Not an interpretation with this prefix. It is a proven fact, and only a qualified name depends on it.
        spaces = {"constant"} if pattern else {"constant", "type", "locale", "specification"}
        if qualifier:
            return self._qualified(qualifier.rpartition(".")[2], name, spaces)
        if name in self.fixed:
            return []
        found = self.lookup(name, spaces, self.accessible)
        return [item for item in found if item.kind in DATATYPES] if pattern else found

    def _qualified(self, qualifier, name, spaces):
        prefixes = list(self.lookup(qualifier, {"prefix"}))
        locales = {qualifier} | self.prefixes.get(qualifier, set())
        for item in prefixes:
            for prefix, _, parent in item.parents:
                if prefix == qualifier:
                    self._activate(parent, locales)
        types = self.lookup(qualifier, {"type"})
        found = self.lookup(name, spaces, lambda item: (
            item.theory.name == qualifier or item in types or item.target in locales
            or any(block.locale in locales for block in item.blocks)))
        return found + prefixes * bool(found) + self.lookup(qualifier, {"locale"})

    @cached_property
    def notations(self):
        """The notation in force here, for each theory that introduces any, the nearest first."""
        cancelled = defaultdict(list)
        for theory in self.theories:
            for item in self.visible(theory):
                for _, delimiters in item.notation if item.kind in CANCELLED else ():
                    cancelled[delimiters].append(item)
        groups = []
        for theory in self.theories:
            group = {}
            for item in self.visible(theory):
                if item.notation and item.kind not in CANCELLED and self.accessible(item):
                    for name, delimiters in item.notation:
                        later = [other for other in cancelled[delimiters] if other.theory is not theory or other.start > item.start]
                        if not any(name in {"", *(text for text, _ in other.notation)} for other in later):
                            group.setdefault((name, delimiters), item)
            if group:
                groups.append([(delimiters, item) for (_, delimiters), item in group.items()])
        return groups


@lru_cache(maxsize=4096)
def _view(item):
    return View(item.theory, item.start, item.blocks, item.target)


class Closure:
    """Collect the declarations behind a statement until nothing new turns up."""

    def __init__(self, theory, statement):
        self.view = View(theory, statement.start, theory.open_blocks, statement.target)
        self.view.included |= statement.included
        self.needed, self.waiting, self.names, self.symbols = {}, [], set(), set()
        self.open = [block for block in theory.open_blocks if block.outline]
        # Notation that a bundle of the library switches on or off. Its source is not here to look into.
        known = {name for owner in self.view.theories for item in owner.first(*BUNDLES) for name in item.names}
        self.settings = [item for item in theory.first("unbundle") if not known & {text for _, text in item.outline}]
        self._read(statement, self.view)
        # A library type counts only where the theorem itself names it, and so does a comparison, because definitions
        # mostly compare numbers.
        self.stated = self.names | self.symbols & COMPARISONS
        for item in (*self.open, *self.settings):
            self._add(item)
        while self.waiting:
            while self.waiting:
                item = self.waiting.pop()
                self._read(item, _view(item))
            for item in [*self._translations(), *self._instances()]:
                self._add(item)

    def _add(self, item):
        if item not in self.needed:
            self.needed[item] = None
            self.waiting.append(item)
            for block in item.blocks:
                if block.outline:
                    self._add(block)

    def _read(self, item, view):
        for mention, pattern in item.mentions:
            self.names.add(mention.rpartition(".")[2])
            for found in view.resolve(mention, pattern):
                self._add(found)
        self.symbols |= item.symbols
        nearer = {part for _, parts in item.notation for part in parts}
        for group in view.notations if item.terms else ():
            used = [(parts, found) for parts, found in group
                    if any(all(_occurs(part, term) for part in parts) for term in item.terms)
                    # The same symbol from a theory further away has another meaning there.
                    and not nearer.issuperset(parts)]
            nearer.update(part for parts, _ in used for part in parts)
            for _, found in used:
                if found is not item:
                    self._add(found)
                for block in found.blocks:
                    if block.kind in BUNDLES and (activated := view.bundles.get(next(iter(block.names), ""))) is not None:
                        self._add(activated)

    def _translations(self):
        """What the notation of a syntax command stands for."""
        for syntax in [item for item in self.needed if item.kind == "syntax"]:
            names = {name for name, _ in syntax.notation if name}
            found = [item for item in syntax.theory.first("translations") if any(name in item.text for name in names) or any(
                all(_occurs(part, term) for part in parts) for _, parts in syntax.notation for term in item.terms)]
            yield from found or [item for item in syntax.theory.first(*SYNTAX_LINKS) if any(name in item.text for name in names)]

    def _instances(self):
        """The meaning of operations such as + for the types that appear."""
        types = {name for item in self.needed for name, space in item.names.items() if space == "type"} | self.stated
        used = self.symbols - COMPARISONS | self.stated & COMPARISONS
        for theory in self.view.theories:
            for item in self.view.visible(theory):
                if item.operations & used and item not in self.needed and (
                        item.blocks[-1].kind == "overloading" or item.blocks[-1].outline[0][1] in types):
                    yield item

    def render(self):
        """The declarations in the order of their theories, inside the blocks that they belong to."""
        order = {}

        def visit(theory):
            for parent in theory.imports:
                if parent not in order:
                    visit(parent)
            order.setdefault(theory, len(order))

        visit(self.view.theory)
        items = sorted(self.needed, key=lambda item: (order[item.theory], item.start))
        inner = {block for item in items for block in item.blocks} | set(self.open)
        parts, stack, theory = [], [], None

        def close(blocks):
            while stack and stack[-1] not in blocks:
                stack.pop()
                parts.append("end")

        for item in items:
            blocks = [block for block in item.blocks if block.outline]
            close(blocks)
            if item.theory is not theory:
                theory = item.theory
                if theory.origin:
                    parts.append(f"(* from {theory.name}.thy *)")
                elif parts:
                    parts.append("(* from the theory of the theorem *)")
            if item in inner:
                stack.append(item)
                parts.append(item.text + "\nbegin")
            else:
                parts.append(item.text)
        close(self.open)
        return "\n\n".join(parts), items


def _statement(text, start, theory):
    """The theorem as a declaration, without its own name."""
    items = _outline(outer_items(without_comments(text)))
    item = Declaration("theorem", text, start, theory, theory.open_blocks, items[1:])
    if [part for _, part in item.outline[:2]] == ["(", "in"]:
        item.target = item.outline[2][1]
    item.included = _included(item.outline)
    return item


def statement_context(record):
    """Return the text that a request shows before the statement, and what it holds. The text can be empty."""
    prefix = record["isabelle_context_before_target"]
    found = [_find(name) for name in theory_header(prefix)[1]]
    theory = Theory(prefix, imports=[_read(item) for item in found if isinstance(item, Path)])
    # A few theorems start their proof in the given text. It can unfold a definition.
    unfolded = re.findall(rf"({NAME})_def\b", record["isabelle_proof_prefix"])
    statement = _statement(" ".join([record["isabelle_statement"], *unfolded]), len(prefix), theory)
    closure = Closure(theory, statement)
    text, items = closure.render()
    missing = {name for owner in theory.ancestors for name in owner.missing} | {name for name in found if isinstance(name, str)}
    info = {"policy": POLICY, "selected_chars": len(text), "sha256": sha256(text),
            "selected_snippets": [{"name": item.label, "kind": item.kind, "origin": item.theory.origin} for item in items]}
    if missing:
        info["missing_theories"] = sorted(missing)
    return text, info

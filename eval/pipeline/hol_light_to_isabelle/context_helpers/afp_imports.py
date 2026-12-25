"""Read the Archive of Formal Proofs theories that a target's theory imports.

The model knows these less well than the Isabelle distribution. The source comes from the
installed archive that the checker also uses. Only statements are kept, never a proof.
"""

from dataclasses import replace
from functools import lru_cache
import re

from ..babel_formal_pipeline.common import repo_path, sha256
from ..babel_formal_pipeline.isabelle_syntax import remove_document_tags
from ..babel_formal_pipeline.v2_dsp.runtime import DEFAULT_THEORY_IMPORTS
from ..hundred_theorems_pipeline.masking import mask_isabelle_reference
from ..most_match_pipeline.context import isabelle_snippets, theory_header

AFP_THEORIES = "external/afp-2026/thys"
SIBLING = re.compile(r"[A-Za-z_][A-Za-z_0-9']*")


@lru_cache(maxsize=64)
def read_theory(path):
    """Return the declarations that a theory exports, its imports and a record of its source."""
    raw = path.read_text(encoding="utf-8")
    name, imports = theory_header(raw)
    masked = mask_isabelle_reference(remove_document_tags(raw))
    origin = f"{AFP_THEORIES}/{path.relative_to(repo_path(AFP_THEORIES)).as_posix()}"
    declarations, _ = isabelle_snippets(masked, active_only=True)
    source = {"theory": name, "path": origin, "raw_sha256": sha256(raw), "masked_sha256": sha256(masked),
              "imports": imports}
    return [replace(item, origin=origin) for item in declarations], imports, source


def afp_references(names, *, max_files, max_chars):
    """Read the named theories and those that they import from the same entry."""
    pending = []
    for name in names:
        # The checker finds the session of a bare name in the same table.
        session, _, theory = DEFAULT_THEORY_IMPORTS.get(name, name).rpartition(".")
        if session:
            pending.append(repo_path(AFP_THEORIES) / session / (theory + ".thy"))
    declarations, sources, skipped, seen = [], [], {}, set()
    while pending:
        path = pending.pop(0)
        if path in seen or not path.is_file():
            continue
        seen.add(path)
        if len(sources) >= max_files or path.stat().st_size > max_chars:
            skipped[path.stem] = "import_file_limit" if len(sources) >= max_files else "import_size_limit"
            continue
        try:
            found, imports, source = read_theory(path)
        except ValueError as exc:
            skipped[path.stem] = str(exc)
            continue
        declarations += found
        sources.append(source)
        pending += [path.parent / (name + ".thy") for name in imports if SIBLING.fullmatch(name)]
    return declarations, sources, skipped

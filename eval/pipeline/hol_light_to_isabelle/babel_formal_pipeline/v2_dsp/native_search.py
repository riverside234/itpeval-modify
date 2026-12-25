"""Full-session native jobs, strict XML protocol and checked target completion."""
from __future__ import annotations

import hashlib
import json
import re
import shutil
import time
import uuid
import xml.etree.ElementTree as ET
from pathlib import Path

from ..common import fingerprint, repo_path
from ..isabelle_syntax import inventory_isabelle_declarations, tokens
from ..preflight_storage import write_bytes
from ..theory_context import validate_context
from .input_contract import normalize_proof
from .runtime import DspConfig, NATIVE_DIR, RUNTIME_DIR, OwnedProcess, hash_file

PROTOCOL_VERSION = "dsp_native_request_v1"
RESULT_VERSION = "dsp_native_result_v1"
FACTS_VERSION = "dsp_native_fact_inspection_v1"
MAX_INSPECT_FACTS = 32
MAX_SIGNATURE_BYTES = 6000
FACT_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9'-]*(?:\.[A-Za-z_][A-Za-z_0-9'-]*)*")

# The worker's code. Every job compiles it in a few seconds. No heap contains it, so a
# change to the worker rebuilds nothing.
WORKER_FILES = ("dsp_rules.ML", "dsp_sledgehammer.ML", "dsp_native.ML")
# Heaps built before the worker moved into the jobs have this parent. Isabelle needs over an
# hour to build them all, and they still work: the older worker in the parent is never called.
EARLIER_PARENT = "f8cbfbdb3ae49f80"


class NativeFailure(RuntimeError):
    def __init__(self, category: str, message: str, *, details: dict | None = None):
        super().__init__(message)
        self.category = category
        self.details = details or {}


# Companion code from the pinned AFP-2026 release. Only the helper ML file is
# copied: importing Bertrand.thy would expose the very theorem being evaluated.
AUXILIARY_SOURCES = {
    ("Bertrand", "bertrand.ML"): (
        "Bertrands_Postulate/bertrand.ML",
        "423110be6c919dec5add93272fe461371562ea66fec40bd3832bcbb3a6627bf0"),
}

# HOL-Library.Countable names this file relative to its own folder.
DISTRIBUTION_FILES = {
    "../Tools/BNF/bnf_lfp_countable.ML": "~~/src/HOL/Tools/BNF/bnf_lfp_countable.ML",
}


# AFP entries that own theories imported by the datasets.
AFP_SESSIONS = frozenset({
    "Triangle", "Cayley_Hamilton", "Pratt_Certificate", "FOL_Compactness",
    "Liouville_Numbers", "Perfect-Number-Thm", "Koenigsberg_Friendship",
    "Algebraic_Numbers", "Dirichlet_Series", "E_Transcendental", "Fourier", "Green",
    "Hermite_Lindemann", "Morley_Theorem", "Pi_Transcendental", "Picks_Theorem",
    "Polynomial_Interpolation", "Prime_Harmonic_Series", "Prime_Number_Theorem",
    "Symmetric_Polynomials", "Tarskis_Geometry",
})

# Theory.ancestors_of Main in Isabelle2026. Every worker imports Main, so these
# theories are loaded with their proofs before a target could be opened.
MAIN_THEORIES = frozenset("""
    ATP Alethe_Arith_Rewrites Alethe_Arith_Rewrites_Lemmas Alethe_Boolean_Rewrites
    Alethe_Boolean_Rewrites_Lemmas Alethe_Builtin_Rewrites Alethe_Rare_Interface
    Alethe_Rare_Nary_Ops Alethe_UF_Rewrites Alethe_cvc5_Rewrites Argo
    BNF_Cardinal_Arithmetic BNF_Cardinal_Order_Relation BNF_Composition BNF_Def
    BNF_Fixpoint_Base BNF_Greatest_Fixpoint BNF_Least_Fixpoint
    BNF_Wellorder_Constructions BNF_Wellorder_Embedding BNF_Wellorder_Relation
    Basic_BNF_LFPs Basic_BNFs Binomial Bit_Operations Boolean_Algebras
    Code_Evaluation Code_Generator Code_Numeral Complete_Lattices
    Complete_Partial_Order Conditionally_Complete_Lattices Ctr_Sugar Enum
    Equiv_Relations Euclidean_Rings Extraction Factorial Fields Filter Finite_Set
    Fun Fun_Def Fun_Def_Base GCD Groebner_Basis Groups Groups_Big Groups_List HOL
    Hilbert_Choice Inductive Int Lattices Lattices_Big Lazy_Sequence Lifting
    Lifting_Set Limited_Sequence List Main Map Meson Metis Mirabelle Nat Nitpick
    Num Numeral_Simprocs Nunchaku Option Order_Relation Orderings Parity
    Partial_Function Power Predicate Predicate_Compile Presburger Product_Type Pure
    Quickcheck_Exhaustive Quickcheck_Narrowing Quickcheck_Random Quotient Random
    Random_Pred Random_Sequence Record Relation Rings SAT SMT SMT_CVC
    Semiring_Normalization Set Set_Interval Sledgehammer String Sum_Type Transfer
    Transitive_Closure Try0 Try0_HOL Typedef Typerep Wellfounded Wfrec Zorn
""".split())


def theory_base_name(name: str) -> str:
    leaf = name.rsplit("/", 1)[-1]
    return (leaf[:-4] if leaf.endswith(".thy") else leaf).rsplit(".", 1)[-1]


def already_loaded(theory_name: str, imports) -> bool:
    """The worker's ancestor check rejects these targets. Find them without a build.

    Main covers theories such as Set. The dataset's Ramsey theory imports
    HOL-Library.Ramsey, which has the same name and proves the same theorem.
    """
    return theory_name in MAIN_THEORIES or theory_name in map(theory_base_name, imports)


def already_loaded_message(theory_name: str) -> str:
    return (f"Isabelle's Main or the target's own imports already load a theory {theory_name} "
            "with its proofs, so the target cannot be checked in isolation")


def forbidden_fact_names(context) -> list[str]:
    """Keep target checks strict; a later basename can name a valid earlier helper.

    The executable prefix excludes every later declaration. An ancestor check also
    rejects importing the original theory. Basenames duplicated across scopes cannot
    identify a leaked *later* fact, so do not reject the earlier scoped fact for it.
    """
    prior = set(context.prior_names)
    return list(dict.fromkeys(d.name for d in inventory_isabelle_declarations(context.template)
        if d.char_start >= len(context.prefix)
        and (d.char_start == len(context.prefix) or d.name not in prior)))


def locate_distribution_files(source: str) -> str:
    """Let a theory outside the Isabelle distribution load the ML files next to the original."""
    for name, path in DISTRIBUTION_FILES.items():
        source = source.replace(name, path)
    return source


def stage_auxiliary_files(prefix: str, theory_name: str, config: DspConfig, directory: Path) -> list[dict]:
    """Resolve only audited trusted context files from configured AFP roots."""
    items = tokens(prefix)
    words = {t.text for t in items if t.kind == "word"}
    if theory_name == "Polynomial" and "lift_definition" in words and "setup_lifting" not in words:
        raise NativeFailure("input_error", "Saved Polynomial context lacks setup_lifting. "
            "Re-extract Hundred Theorems records with the current masker; "
            "old records/drafts/sketches contain a stale context and must be regenerated.")
    staged = {}
    for index, item in enumerate(items):
        if item.kind != "word" or item.text not in {"ML_file", "SML_file", "external_file"}:
            continue
        arg = items[index + 1] if index + 1 < len(items) else None
        if arg is None or arg.kind not in {"string", "cartouche"}:
            raise NativeFailure("import_error", "Unsupported auxiliary-file command: " + item.text)
        name = arg.text[1:-1] if arg.kind == "string" or arg.text.startswith(chr(0x2039)) else arg.text[7:-8]
        if name in staged or name in DISTRIBUTION_FILES.values():
            continue
        spec = AUXILIARY_SOURCES.get((theory_name, name))
        if spec is None:
            raise NativeFailure("import_error", "No audited auxiliary source for " + theory_name + "/" + name)
        relative, expected = spec
        found = None
        for configured in config.session_roots:
            root = repo_path(configured)
            source = repo_path(root / (Path(relative).name if root.name == Path(relative).parent.name else relative))
            if not source.is_relative_to(root):
                raise NativeFailure("import_error", "Auxiliary source escapes its configured session root")
            if source.is_file():
                content = source.read_bytes()
                actual = hashlib.sha256(content).hexdigest()
                if actual != expected:
                    raise NativeFailure("import_error", "Auxiliary source hash mismatch: " + str(source))
                found = (source, content, actual)
                break
        if found is None:
            raise NativeFailure("import_error", "Missing " + relative + ". Run v2_dsp.prepare_afp "
                "and include the pinned AFP-2026 thys directory in session_roots.")
        source, content, actual = found
        destination = repo_path(directory / name)
        if destination.parent != directory.resolve():
            raise NativeFailure("import_error", "Auxiliary destination must be inside the native job")
        if destination.exists() and destination.read_bytes() != content:
            raise NativeFailure("import_error", "Refusing to replace a different auxiliary file: " + str(destination))
        destination.write_bytes(content)
        staged[name] = {"file": name, "source": str(source), "sha256": actual}
    return list(staged.values())


def import_tokens(prefix: str) -> list:
    items = tokens(prefix)
    start = next((i + 1 for i, t in enumerate(items) if t.kind == "word" and t.text == "imports"), None)
    if start is None:
        raise ValueError("missing original theory imports")
    end = next((i for i in range(start, len(items)) if items[i].kind == "word"
                and items[i].text in {"keywords", "abbrevs", "begin"}), len(items))
    imports = [t.text.strip('"') for t in items[start:end]]
    if not imports or any(not re.fullmatch(r"[A-Za-z_0-9./+-]+", name) or ".." in name.split("/")
                          or name.startswith("/") for name in imports):
        raise ValueError("unsupported import; configure a compatible named session dependency")
    return items[start:end]


def imports_of(prefix: str) -> list[str]:
    return [item.text.strip('"') for item in import_tokens(prefix)]


def resolve_imports(source: str, config: DspConfig, *, theory_name: str) -> tuple[str, dict]:
    """Qualify configured imports only; never import a replacement target theory."""
    items = import_tokens(source)
    original = [item.text.strip('"') for item in items]
    resolved = [config.theory_imports.get(name, name) for name in original]
    if any(theory_base_name(name) == theory_name for name in resolved):
        raise NativeFailure("context_error", "cannot import the selected target theory into native search")
    sessions = list(config.session_dependencies)
    for name in resolved:
        # Dotted theory names identify their owning session. File paths and
        # global names such as Main do not. Isabelle resolves the transitive graph.
        if "/" not in name and "." in name and not name.endswith(".thy"):
            session = name.rsplit(".", 1)[0]
            if session != config.base_session and session not in sessions:
                sessions.append(session)
    # Token offsets preserve comments, original line numbers and all declarations.
    # Stored dataset templates, proof spans and hashes are never edited.
    for item, before, after in reversed(list(zip(items, original, resolved))):
        if before != after:
            source = source[:item.start] + quote(after) + source[item.end:]
    return locate_distribution_files(source), {"original_imports": original, "resolved_imports": resolved,
                                               "session_dependencies": sessions}


def resolve_batch(config: DspConfig, records: list[dict]) -> list[dict]:
    """Collect the import resolutions that a shared build needs.

    A record that cannot be resolved repeats its error in its own job, so it
    stops the shared build only when no record can be resolved.
    """
    resolved, rejected = [], None
    for record in records:
        try:
            context = validate_context(record)
            resolved.append(resolve_imports(context.prefix, config, theory_name=context.theory_name)[1])
        except (NativeFailure, ValueError) as exc:
            rejected = rejected or exc
    if rejected is not None and not resolved:
        raise rejected
    return resolved


def session_clause(resolution: dict) -> str:
    sessions = resolution["session_dependencies"]
    return "  sessions " + " ".join(quote(name) for name in sessions) + "\n" if sessions else ""


def build_diagnostics(directory: Path, returncode: int | None) -> dict:
    path = directory / "build.log"
    excerpt = ""
    if path.is_file():
        with path.open("rb") as stream:
            stream.seek(0, 2)
            stream.seek(max(0, stream.tell() - 16000))
            excerpt = stream.read().decode("utf-8", errors="replace").strip()
    details = {"build_log_path": str(path), "build_returncode": returncode, "build_log_excerpt": excerpt}
    metrics = path.with_suffix(".metrics.json")
    if metrics.is_file():
        try:
            details["build_metrics"] = json.loads(metrics.read_text(encoding="utf-8"))
        except (ValueError, OSError):
            pass
    if returncode in (137, -9):
        details["termination_hint"] = "SIGKILL: possible memory pressure or external termination; OOM is not proven by exit status alone."
    return details


def build_error(message: str, diagnostics: dict) -> str:
    return (message + f" (exit status {diagnostics['build_returncode']}); "
            + diagnostics["build_log_path"]
            + ("\n" + diagnostics["build_log_excerpt"] if diagnostics["build_log_excerpt"] else ""))


def quote(value: str) -> str:
    return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'


def copy_worker(directory: Path) -> str:
    """Put the worker into a theory's folder. The theory loads it with the returned commands."""
    for name in WORKER_FILES:
        shutil.copyfile(NATIVE_DIR / name, directory / name)
    return "".join(f"ML_file {quote(name)}\n" for name in WORKER_FILES)


def read_inspected_facts(node: ET.Element, names: list[str], *, success: bool) -> list[dict]:
    if node.get("schema") != FACTS_VERSION or node.get("boundary") != "before_oracle":
        raise NativeFailure("protocol_error", "invalid fact inspection version or context boundary")
    facts = []
    for item in node:
        requested, status = item.get("requested"), item.get("status")
        name, scope = item.get("name", ""), item.get("scope", "")
        props = [prop.text or "" for prop in item]
        resolved = status == "resolved"
        if (item.tag != "fact" or any(p.tag != "proposition" or len(p) for p in item)
                or status not in {"resolved", "not_resolved", "excluded", "dynamic", "signature_too_large"}
                or resolved != bool(props)
                or (resolved and (not FACT_NAME.fullmatch(name) or scope not in {"local", "global"}))
                or (not resolved and (name or scope))
                or any(not prop.strip() for prop in props)
                or sum(len(prop.encode("utf-8")) for prop in props) > MAX_SIGNATURE_BYTES):
            raise NativeFailure("protocol_error", "invalid inspected fact entry")
        facts.append({"requested": requested, "status": status, "name": name,
                      "scope": scope, "propositions": props})
    if [fact["requested"] for fact in facts] != (names if success else []):
        raise NativeFailure("protocol_error", "fact inspection entries do not match this request")
    return facts


def read_result(path: Path, request: dict, *, returncode: int) -> dict:
    if not path.is_file():
        details = build_diagnostics(path.parent, returncode)
        log = details["build_log_excerpt"]
        category = "import_error" if any(marker in log for marker in (
            "Cannot load theory", "Bad import of theory", "Bad imports session",
            "Unknown session", "Undefined session", "need to include sessions")) else "worker_failure"
        if returncode in (137, -9):
            category = "resource_error"
        elif category == "worker_failure" and "Failed to load theory" in log:
            category = "import_build_error"
        raise NativeFailure(category, build_error("native worker produced no structured result", details),
                            details=details)
    try:
        root = ET.parse(path).getroot()
    except (ET.ParseError, OSError) as exc:
        raise NativeFailure("protocol_error", "partial or malformed native result") from exc
    if (root.tag != "dsp_result" or root.get("schema") != RESULT_VERSION
            or root.get("request_id") != request["request_id"]
            or root.get("input_sha256") != request["input_sha256"]
            or root.get("action") != request["action"]):
        raise NativeFailure("protocol_error", "native result does not match this request")
    if root.get("success") not in {"true", "false"}:
        raise NativeFailure("protocol_error", "native result has no valid success flag")
    if root.get("target_closed") not in {"true", "false"}:
        raise NativeFailure("protocol_error", "invalid target completion flag")
    required = {"proof", "error", "category", "attempts", "settings"}
    if request["action"] == "inspect_facts":
        required.add("facts")
    site = root.find("completion_site")
    feedback = root.find("completion_feedback")
    local = request["action"] == "complete" and "completion_prefix" in request and "completion_suffix" in request
    if request.get("capture_completion_site") == "true":
        if site is not None and (request["action"] == "search" or local):
            required.add("completion_site")
        if feedback is not None and local and site is None:
            required.add("completion_feedback")
    if set(child.tag for child in root) != required or any(len(root.findall(name)) != 1 for name in required):
        raise NativeFailure("protocol_error", "missing, repeated or unknown result fields")
    # The worker tokenizes each remaining suffix from line one. Only its
    # source commands refer to the original Sketch, never the generated patch.
    offset = int(request.get("suffix_line_offset", "0"))

    def original_line(line):
        return str(int(line) + offset) if line.isdigit() and int(line) > 0 else line

    rows = []
    for item in root.findall("attempts/attempt"):
        if item.get("success") not in {"true", "false"}:
            raise NativeFailure("protocol_error", "invalid native attempt status")
        row = dict(item.attrib)
        row["success"] = row["success"] == "true"
        if offset and row.get("mode") in {"search", "terminal_repair"} and "line" in row:
            row["line"] = original_line(row["line"])
        row.update({child.tag: child.text or "" for child in item})
        rows.append(row)
    result = {"success": root.get("success") == "true", "target_closed": root.get("target_closed") == "true",
              "isabelle_proof": root.findtext("proof", ""), "error": root.findtext("error", ""),
              "failure_category": root.findtext("category", "worker_failure"),
              "step_results": rows,
              "prover_settings": {item.get("name"): item.text or "" for item in root.findall("settings/param")},
              "result_path": str(path), "request_id": request["request_id"]}
    if site is not None or feedback is not None:
        if result["success"] or result["target_closed"]:
            raise NativeFailure("protocol_error", "completion diagnostics require a failed proof")
        node = site if site is not None else feedback
        line = node.findtext("line", "")
        # Fragment lines refer to model code. Only suffix lines need an offset.
        snapshot = {
            "line": original_line(line) if site is not None else line,
            "command": node.findtext("command", ""),
            **{name: [item.text or "" for item in node.findall(f"{name}/item")]
               for name in ("goals", "chained_facts", "open_types", "variables", "local_facts", "library_facts")},
        }
        if site is not None:
            # A rejected step is either the whole proof of a goal or a command of a block. If the command states
            # a claim, own_proof is the proof that the Sketch has for it.
            snapshot.update({name: site.findtext(name, "")
                             for name in ("step_kind", "proof_before", "own_proof", "proof_after")})
            result["completion_site"] = snapshot
        elif returncode == 0:
            result["completion_feedback"] = snapshot
    if request["action"] == "inspect_facts":
        if result["target_closed"] or result["isabelle_proof"]:
            raise NativeFailure("protocol_error", "fact inspection must leave the target open")
        result["fact_inspection"] = {"version": FACTS_VERSION, "boundary": "before_oracle",
            "facts": read_inspected_facts(root.find("facts"), request["fact_names"], success=result["success"])}
    if returncode != 0:
        details = build_diagnostics(path.parent, returncode)
        result.update(details, success=False, failure_category="worker_failure",
                      error=build_error("native process failed; " + result["error"], details))
    if result["success"] and request["action"] in {"search", "complete"}:
        if not result["target_closed"]:
            raise NativeFailure("protocol_error", "native success did not close the selected target")
        result["isabelle_proof"] = normalize_proof(result["isabelle_proof"])
    return result


class NativeSearch:
    def __init__(self, config: DspConfig, *, process_factory=OwnedProcess):
        self.config = config
        self.process_factory = process_factory

    def build_command(self, directory: Path, session: str, *, parent_dir=None, heap=False) -> list[str]:
        command = [str(self.config.executable), "build", "-j", "1", "-o", "document=false",
                   "-o", "parallel_proofs=0", "-o", "timeout_scale=1.0", "-o", "threads=" + str(self.config.threads)]
        if heap:
            command.append("-b")
        for root in self.config.session_roots:
            command += ["-d", str(repo_path(root))]
        if parent_dir is not None:
            for root in (parent_dir if isinstance(parent_dir, (tuple, list)) else (parent_dir,)):
                command += ["-d", str(root)]
        return command + ["-d", str(directory), session]

    def run_build(self, directory: Path, session: str, *, timeout_s: float, deadline: float,
                  parent_dir=None, heap=False, ready_path: Path | None = None) -> int:
        command = self.build_command(directory, session, parent_dir=parent_dir, heap=heap)
        (directory / "command.json").write_text(json.dumps(command, indent=2) + "\n", encoding="utf-8")
        startup = ({} if ready_path is None else
                   {"ready_path": ready_path, "startup_timeout_s": self.config.startup_timeout_s})
        process = self.process_factory(command, directory=directory, env=self.config.environment(),
                                       log_path=directory / "build.log", timeout_s=timeout_s,
                                       deadline=deadline, **startup)
        try:
            return process.run()
        except (TimeoutError, OSError) as exc:
            # OwnedProcess has already cleaned up its workers. Preserve the log
            # even if the ML job never had time to produce result.xml.
            code = getattr(getattr(process, "process", None), "returncode", None)
            details = build_diagnostics(directory, code)
            details.update(build_directory=str(directory), build_session=session)
            category = "timeout" if isinstance(exc, TimeoutError) else "worker_failure"
            raise NativeFailure(category, build_error(str(exc), details), details=details) from exc

    def infrastructure(self, *, deadline: float) -> tuple[Path, str]:
        """Build the parent that all jobs and import heaps share."""
        source = NATIVE_DIR / "DSP_Native.thy"
        session = (" = " + quote(self.config.base_session) +
                   " +\n  options [document = false, threads = 1, parallel_proofs = 0, timeout_scale = 1.0]\n"
                   "  theories DSP_Native (global)\n")
        # The name follows what Isabelle compiles, because every import heap depends on it.
        identity = fingerprint({"session": session, "source": hash_file(source)})[:16]
        folder = repo_path(RUNTIME_DIR) / "infrastructure"
        earlier = folder / EARLIER_PARENT / "ROOT"
        if earlier.is_file() and earlier.read_text(encoding="utf-8") == f"session DSP_Native_{EARLIER_PARENT}{session}":
            identity = EARLIER_PARENT
        name = "DSP_Native_" + identity
        directory = folder / identity
        directory.mkdir(parents=True, exist_ok=True)
        # Another run may be reading these shared files. Leave current ones alone.
        if identity != EARLIER_PARENT:
            for path, data in ((directory / source.name, source.read_bytes()),
                               (directory / "ROOT", f"session {name}{session}".encode("utf-8"))):
                if not path.is_file() or path.read_bytes() != data:
                    write_bytes(path, data)
        # isabelle build validates heap freshness; no success marker substitutes for that check.
        self.compile(directory, name, "native infrastructure failed to compile", deadline=deadline, heap=True)
        return directory, name

    def compile(self, directory: Path, session: str, message: str, **options) -> None:
        code = self.run_build(directory, session, timeout_s=self.config.startup_timeout_s, **options)
        if code:
            details = build_diagnostics(directory, code)
            raise NativeFailure("capability_error", build_error(message, details), details=details)

    def check_worker(self, parent: tuple[Path, str], *, deadline: float) -> None:
        """Compile the worker once, so that an error in it shows before a long library build."""
        identity = fingerprint({"parent": parent[1], **{name: hash_file(NATIVE_DIR / name) for name in WORKER_FILES}})[:16]
        directory = repo_path(RUNTIME_DIR) / "worker" / identity
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "DSP_Worker.thy").write_text(
            "theory DSP_Worker imports DSP_Native\nbegin\n" + copy_worker(directory) + "end\n", encoding="utf-8")
        session = "DSP_Worker_" + identity
        (directory / "ROOT").write_text(f"session {session} = {parent[1]} +\n  options [document = false]\n"
                                        "  theories DSP_Worker\n", encoding="utf-8")
        self.compile(directory, session, "native worker failed to compile", deadline=deadline, parent_dir=parent[0])

    def job_parent(self, resolution, *, deadline):
        return self.infrastructure(deadline=deadline)

    def encode_symbols(self, text: str) -> str:
        symbols = repo_path(self.config.isabelle_home) / "etc" / "symbols"
        if not symbols.is_file():
            raise NativeFailure("toolchain_error", "missing Isabelle symbol table")
        mapping = {}
        for line in symbols.read_text(encoding="utf-8").splitlines():
            match = re.match(r"(\\<[^>]+>)\s+.*?code:\s*(0x[0-9A-Fa-f]+)", line)
            if match:
                char = chr(int(match[2], 16))
                if ord(char) > 127:
                    mapping.setdefault(char, match[1])
        return "".join(mapping.get(char, char) for char in text)

    def request(self, record: dict, sketch: str, *, directory: Path, action: str,
                heuristics: tuple[str, ...], deadline: float, fact_names: tuple[str, ...] = (),
                capture_completion_site: bool = False, completion_site: dict | None = None) -> dict:
        context = validate_context(record)
        if action not in {"context", "search", "inspect_facts", "complete"}:
            raise ValueError("unsupported native action")
        if completion_site is not None and action != "complete":
            raise ValueError("local application requires complete")
        if capture_completion_site and action != "search" and completion_site is None:
            raise ValueError("site capture requires search or a local completion")
        if action == "inspect_facts":
            if (sketch or heuristics or len(fact_names) > MAX_INSPECT_FACTS
                    or any(not isinstance(name, str) or len(name) > 240 or not FACT_NAME.fullmatch(name)
                           for name in fact_names) or len(set(fact_names)) != len(fact_names)):
                raise ValueError("fact inspection accepts only a bounded list of unique literal fact names")
        elif fact_names:
            raise ValueError("fact_names requires the inspect_facts action")
        if action in {"search", "complete"}:
            sketch = normalize_proof(sketch, allow_hammer=action == "search")
        prefix, resolution = resolve_imports(context.prefix, self.config, theory_name=context.theory_name)
        imports = resolution["resolved_imports"]
        external_sessions = sorted(AFP_SESSIONS.intersection(resolution["session_dependencies"]))
        if external_sessions and not self.config.session_roots:
            raise NativeFailure("import_error",
                "Missing AFP session roots for " + ", ".join(external_sessions) +
                ". Install the AFP release matching Isabelle2026 under this repository and "
                "add its thys directory to session_roots (or lab_preflight --afp-root). "
                "Keep base_session=HOL to avoid importing existing target proofs.",
                details={"import_resolution": resolution, "required_afp_sessions": external_sessions})
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "import_resolution.json").write_text(json.dumps(resolution, indent=2) + "\n", encoding="utf-8")
        auxiliary = stage_auxiliary_files(prefix, context.theory_name, self.config, directory)
        (directory / "auxiliary_sources.json").write_text(json.dumps(auxiliary, indent=2) + "\n", encoding="utf-8")
        parent_dir, parent_session = self.job_parent(resolution, deadline=deadline)
        forbidden = forbidden_fact_names(context)
        request = {"request_id": uuid.uuid4().hex, "action": action,
                   "prefix": prefix, "statement": context.statement,
                   "proof_prefix": context.proof_prefix, "sketch": sketch, "depth": str(context.depth),
                   "target_name": record["isabelle_target_name"], "forbidden_names": forbidden,
                   "heuristics": list(heuristics), "provers": self.config.provers,
                   "auxiliary_sources": [f"{item['file']}:{item['sha256']}" for item in auxiliary],
                   "context_step_timeout_s": str(self.config.context_step_timeout_s),
                   "step_timeout_s": str(self.config.step_timeout_s),
                   "reconstruction_timeout_s": (str(self.config.reconstruction_timeout_s)
                                                if self.config.reconstruction_timeout_s is not None else None),
                   "capture_completion_site": str(capture_completion_site).lower(),
                   "hammer_timeout_s": str(self.config.hammer_timeout_s),
                   "preplay_timeout_s": str(self.config.preplay_timeout_s),
                   "remaining_s": str(max(0.001, deadline - time.monotonic())),
                   # The worker starts later than this request. It ends by itself before the job is stopped.
                   "expires_at": str(time.time() + deadline - time.monotonic())}
        if action == "inspect_facts":
            request["fact_names"] = list(fact_names)
        if completion_site is not None:
            request["completion_prefix"] = completion_site["proof_before"]
            own_proof = completion_site.get("own_proof", "")
            request["completion_suffix"] = own_proof + completion_site["proof_after"]
            if own_proof:
                request["completion_own_proof"] = own_proof
            if capture_completion_site:
                line = int(completion_site.get("line") or 1)
                request["suffix_line_offset"] = str(line - 1 + completion_site.get("command", "").count("\n"))
        request["input_sha256"] = fingerprint(request)
        root = ET.Element("dsp_request", schema=PROTOCOL_VERSION, **{
            k: request[k] for k in ("request_id", "input_sha256", "action")})
        for name, value in request.items():
            if name in {"request_id", "input_sha256", "action"}:
                continue
            node = ET.SubElement(root, name)
            if isinstance(value, (tuple, list)):
                for item in value:
                    ET.SubElement(node, "item").text = self.encode_symbols(str(item))
            elif value is not None:
                node.text = self.encode_symbols(value)
        ET.ElementTree(root).write(directory / "request.xml", encoding="utf-8", xml_declaration=False)
        (directory / "input.json").write_text(json.dumps(request, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        session = "DSP_Job_" + request["request_id"]
        dependencies = session_clause(resolution)
        (directory / "ROOT").write_text('session ' + session + ' = ' + parent_session +
            ' +\n  options [document = false]\n' + dependencies + '  theories DSP_Driver\n', encoding="utf-8")
        # A request-specific marker separates worker/session startup from proof search.
        ready_name = "ready-" + request["request_id"]
        load_worker = copy_worker(directory)
        driver = ('theory DSP_Driver imports DSP_Native ' + " ".join(quote(x) for x in imports) +
                  '\nbegin\n' + load_worker + r'ML \<open>' + '\n' +
                  'val _ = File.write (Path.explode "' + ready_name + '") "ready";\n' +
                  r'val _ = DSP_Native.run \<^theory> "request.xml" "result.xml";' + '\n' +
                  r'\<close>' + '\nend\n')
        (directory / "DSP_Driver.thy").write_text(driver, encoding="utf-8")
        (directory / "line_mapping.json").write_text(json.dumps({
            "original_prefix_lines": context.prefix.count("\n") + 1,
            "oracle_lines": context.statement.count("\n") + 1,
            "sketch_lines": sketch.count("\n") + 1,
            "note": "native attempt line numbers are relative to the recorded source section; offsets count Isabelle symbols",
        }, indent=2) + "\n", encoding="utf-8")
        try:
            code = self.run_build(directory, session, timeout_s=max(0.001, deadline-time.monotonic()),
                                  deadline=deadline, parent_dir=parent_dir, ready_path=directory / ready_name)
            result = read_result(directory / "result.xml", request, returncode=code)
        except NativeFailure as exc:
            exc.details.update(search_directory=str(directory), import_resolution=resolution, parent_session=parent_session)
            raise
        result.update(build_diagnostics(directory, code))
        result["parent_session"] = parent_session
        result["search_directory"] = str(directory)
        result["import_resolution"] = resolution
        result["auxiliary_sources"] = auxiliary
        return result

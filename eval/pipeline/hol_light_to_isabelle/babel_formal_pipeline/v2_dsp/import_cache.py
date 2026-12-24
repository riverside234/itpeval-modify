"""Reusable heaps of exactly the original imports, never dataset declarations.

A ROOT ``sessions`` clause supplies source visibility, not a parent ML heap.
Prebuilding HOL-Analysis therefore does not prevent a HOL-based worker from
recompiling imported Analysis theories. Build one small session per import set
and use that heap as the worker's parent. Isabelle still checks heap freshness.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
import json
from pathlib import Path
import re
import tempfile
import time

from ..common import fingerprint, repo_path
from .native_search import NativeFailure, build_diagnostics, build_error, quote, resolve_batch, session_clause
from .runtime import OwnedProcess, RUNTIME_DIR

CACHE_VERSION = "original_imports_v1"


def import_key(resolution):
    # Preserve import order: syntax/merge order is part of the original context.
    return fingerprint({name: resolution[name] for name in ("resolved_imports", "session_dependencies")})


@dataclass(frozen=True)
class ImportParent:
    directory: Path
    session: str
    base_directory: Path
    imports: tuple[str, ...]
    error: str = ""  # Why Isabelle could not build this import set.

    def job_parent(self):
        if self.error:
            raise NativeFailure("import_build_error", self.error)
        return (self.base_directory, self.directory), self.session


def unfinished_sessions(log):
    """Isabelle completes every other session and then lists the ones it could not."""
    names = re.findall(r"^Unfinished session\(s\): (.+)$", log, flags=re.M)
    return {name.strip() for line in names for name in line.split(",")}


def session_error(log, session):
    """The error lines that a failed joint build printed for one session."""
    lines = log.splitlines()
    for index, line in enumerate(lines):
        if line.startswith(session + " FAILED"):
            rest = lines[index + 1:]
            end = next((i for i, text in enumerate(rest) if not text.startswith("***")), len(rest))
            return "\n".join(rest[:end])
    block = []
    for line in lines:
        if line.startswith("***"):
            block.append(line)
            if f'"{session}"' in line:
                return "\n".join(block)
            if "occurred in session" in line:
                block = []
    return ""


def prepare_import_parents(config, records, plan, parent, *, directory=None):
    """Build each unique import set once, outside individual target deadlines.

    Source freshness is checked on every invocation by normal ``isabelle build``.
    No target statement, masked prefix, later theorem or completed target theory
    is copied into these heaps. Different import sets are never merged. A set that
    cannot be built blocks its own targets only.
    """
    groups = {}
    for resolution in resolve_batch(config, records):
        groups.setdefault(import_key(resolution), resolution)
    if not groups:
        return {}, {"ok": True, "import_sets": 0, "sessions": []}
    base_dir, base_session = parent
    parents = {}
    descriptions = []
    for key, resolution in sorted(groups.items()):
        identity = fingerprint({"version": CACHE_VERSION, "base": base_session,
            "resolution": resolution, "session_roots": config.session_roots,
            "threads": plan.dependency_threads})[:20]
        session = "DSP_Imports_" + identity
        folder = repo_path(RUNTIME_DIR) / "import_heaps" / identity
        folder.mkdir(parents=True, exist_ok=True)
        # ROOT options override command-line defaults. Thus threads=1 on a
        # theorem worker cannot invalidate/rebuild this parallel library heap.
        # pide_reports is markup for the Isabelle editor. Nothing here reads it, and
        # it filled the Java memory that all parallel builds share.
        root = ("session " + session + " = " + quote(base_session) + " +\n"
                "  options [document = false, parallel_proofs = 1, threads = " + str(plan.dependency_threads) +
                ", timeout_scale = 1.0, pide_reports = false]\n" + session_clause(resolution) +
                "  theories DSP_Imports\n")
        theory = ("theory DSP_Imports imports DSP_Native " +
                  " ".join(quote(name) for name in resolution["resolved_imports"]) + "\nbegin\nend\n")
        for name, text in (("ROOT", root), ("DSP_Imports.thy", theory)):
            destination = folder / name
            if not destination.is_file() or destination.read_text(encoding="utf-8") != text:
                destination.write_text(text, encoding="utf-8")
        parents[key] = ImportParent(folder, session, base_dir, tuple(resolution["resolved_imports"]))
        descriptions.append({"session": session, "directory": str(folder), **resolution})
    if directory is None:
        root = repo_path(RUNTIME_DIR) / "import_builds"
        root.mkdir(parents=True, exist_ok=True)
        directory = Path(tempfile.mkdtemp(prefix="build-", dir=root))
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "imports.json").write_text(json.dumps(descriptions, indent=2) + "\n", encoding="utf-8")
    print(f"IMPORT HEAPS: {len(parents)} original import sets; jobs={plan.dependency_jobs}, "
          f"threads/session={plan.dependency_threads}. Log: {directory / 'build.log'}", flush=True)
    started = time.monotonic()

    def build(active, folder):
        folder.mkdir(parents=True, exist_ok=True)
        command = config.library_build_command(jobs=plan.dependency_jobs, threads=plan.dependency_threads)
        for root in dict.fromkeys([*(repo_path(p) for p in config.session_roots), base_dir,
                                  *(p.directory for p in active.values())]):
            command += ["-d", str(root)]
        command += [p.session for p in active.values()]
        (folder / "command.json").write_text(json.dumps(command, indent=2) + "\n", encoding="utf-8")
        process = OwnedProcess(command, directory=folder, env=config.environment(),
            log_path=folder / "build.log", timeout_s=config.dependency_timeout_s,
            deadline=started + config.dependency_timeout_s)
        try:
            code = process.run()
        except (TimeoutError, OSError) as exc:
            details = build_diagnostics(folder, getattr(getattr(process, "process", None), "returncode", None))
            message = str(exc)
            if isinstance(exc, TimeoutError):
                message += (". Finished heaps are kept, so the same command continues from here. "
                            "Raise dependency_timeout_s for a longer build")
            raise NativeFailure("import_build_error", build_error(message, details), details=details) from exc
        return code, build_diagnostics(folder, code)

    active, failed = dict(parents), []
    folder = directory
    while True:
        code, details = build(active, folder)
        if not code:
            break
        path = folder / "build.log"
        log = path.read_text(encoding="utf-8", errors="replace") if path.is_file() else ""
        unfinished = unfinished_sessions(log)
        broken = {key: p for key, p in active.items()
                  if p.session in unfinished or not unfinished and session_error(log, p.session)}
        if not broken or len(broken) == len(parents):
            raise NativeFailure("import_build_error", build_error("original-import heap build failed", details),
                                details=details)
        for key, p in broken.items():
            message = build_error("could not build the original imports " + ", ".join(p.imports),
                                  {**details, "build_log_excerpt": session_error(log, p.session)})
            parents[key] = replace(p, error=message)
            failed.append({"session": p.session, "imports": list(p.imports), "error": message})
            print(f"IMPORT HEAP FAILED: {', '.join(p.imports)}. Only its targets are blocked. Log: {path}", flush=True)
            del active[key]
        if unfinished or not active:
            break
        # A missing theory or session stops Isabelle before it builds anything.
        folder = directory / f"without-{len(failed)}-failed"
    return parents, {"ok": not failed, "import_sets": len(parents), "sessions": descriptions,
                    "jobs": plan.dependency_jobs, "threads_per_session": plan.dependency_threads,
                    "duration_seconds": round(time.monotonic() - started, 3), **details,
                    **({"error": f"{len(failed)} of {len(parents)} import sets could not be built",
                        "failed_import_sets": failed} if failed else {})}

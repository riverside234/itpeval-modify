"""Bounded native jobs, shared setup, cancellation and coordinator-owned outputs."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from dataclasses import asdict, dataclass, replace
import json
import math
import os
from pathlib import Path
import tempfile
from threading import Event
import time

from ..common import repo_path
from .runtime import CANCEL_EVENT, DspConfig, JAVA_GB_PER_LIBRARY_JOB, OwnedProcess, RUNTIME_DIR
from .native_search import NativeSearch, NativeFailure, build_diagnostics, build_error
from .acceptance import PreparedNative

MAX_WORKERS = 60
# Datasets whose jobs start from a heap of the target's exact original imports.
IMPORT_HEAP_SOURCES = {"hol-most-match", "hundred-theorems"}


def available_cpus():
    return len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else (os.cpu_count() or 1)


def available_memory_bytes():
    try:
        values = dict(line.split(":", 1) for line in Path("/proc/meminfo").read_text().splitlines())
        available = int(values["MemAvailable"].split()[0]) * 1024
        # Account for cgroup v2 limits on managed lab/container workers.
        maximum = Path("/sys/fs/cgroup/memory.max")
        current = Path("/sys/fs/cgroup/memory.current")
        if maximum.is_file() and maximum.read_text().strip() != "max":
            available = min(available, max(0, int(maximum.read_text()) - int(current.read_text())))
        return available
    except (OSError, ValueError, KeyError):
        return None


@dataclass(frozen=True)
class ParallelPlan:
    requested_workers: int
    workers: int
    threads_per_worker: int
    available_cpus: int
    memory_per_worker_gb: float
    available_memory_gb: float | None
    dependency_jobs: int = 1
    dependency_threads: int = 1

    def metadata(self):
        return asdict(self)


def plan_parallel(config, *, workers=1, threads_per_worker=None, memory_per_worker_gb=4.0,
                  dependency_jobs=None, dependency_threads=None):
    if isinstance(workers, bool) or not isinstance(workers, int) or not 1 <= workers <= MAX_WORKERS:
        raise ValueError("workers must be an integer between 1 and 60")
    cpus, memory = available_cpus(), available_memory_bytes()
    # Sledgehammer runs one prover per thread. CPUs and memory limit the number of workers but not the threads,
    # so that every run searches in the same way. Saved proof checks also belong to one number of threads.
    threads = threads_per_worker if threads_per_worker is not None else config.threads
    if isinstance(threads, bool) or not isinstance(threads, int) or threads < 1:
        raise ValueError("threads_per_worker must be a positive integer")
    if (isinstance(memory_per_worker_gb, bool) or not isinstance(memory_per_worker_gb, (int, float))
            or not math.isfinite(memory_per_worker_gb) or memory_per_worker_gb <= 0):
        raise ValueError("memory_per_worker_gb must be finite and positive")
    for name, value in (("dependency_jobs", dependency_jobs), ("dependency_threads", dependency_threads)):
        if value is not None and (isinstance(value, bool) or not isinstance(value, int) or value < 1):
            raise ValueError(name + " must be a positive integer")
    effective = min(workers, max(1, cpus // threads))
    if memory is not None and workers > 1:
        capacity = int(memory // (memory_per_worker_gb * 1024**3))
        if capacity < 1:
            raise ValueError("available memory is below the requested per-worker reserve")
        effective = min(effective, capacity)
    # A few large session builds need more internal parallelism than the theorem workers.
    dep_threads = min(dependency_threads or 8, cpus)
    if memory is not None:
        dep_threads = min(dep_threads, max(1, int(memory // 1024**3)))
    dep_jobs = min(dependency_jobs or 8, MAX_WORKERS, max(1, cpus // dep_threads))
    if memory is not None:
        reserve = max(float(memory_per_worker_gb), float(dep_threads)) * 1024**3
        if memory < reserve:
            raise ValueError("available memory is below the dependency build reserve")
        # Each job also adds its share to the Java process of the build.
        dep_jobs = min(dep_jobs, max(1, int(memory // (reserve + JAVA_GB_PER_LIBRARY_JOB * 1024**3))))
    return ParallelPlan(workers, effective, threads, cpus, float(memory_per_worker_gb),
                        round(memory / 1024**3, 2) if memory is not None else None, dep_jobs, dep_threads)


def add_parallel_arguments(parser, *, worker_help="Native verification workers, 1..60; effective count is CPU/memory limited"):
    parser.add_argument("--workers", type=int, default=1, help=worker_help)
    parser.add_argument("--threads-per-worker", type=int,
                        help="Provers that each worker runs at once (default: threads in the config)")
    parser.add_argument("--memory-per-worker-gb", type=float, default=4.0, help="Admission budget per native job, not a hard OS memory limit")
    parser.add_argument("--dependency-jobs", type=int, help="Concurrent library builds (default up to 8; CPU/memory limited)")
    parser.add_argument("--dependency-threads", type=int, help="Threads per library build (default up to 8; independent of theorem workers)")


def parallel_options(args):
    return {name: getattr(args, name, None) for name in (
        "workers", "threads_per_worker", "memory_per_worker_gb", "dependency_jobs", "dependency_threads")}


def run_cancellable(function, item, cancel):
    token = CANCEL_EVENT.set(cancel)
    try:
        if cancel.is_set():
            raise InterruptedError("native batch cancelled")
        return function(item)
    finally:
        CANCEL_EVENT.reset(token)


def completed_jobs(function, items, *, workers, on_wait=None):
    """At most workers submissions in flight; only the caller writes shared files.

    Threads supervise isolated external Isabelle/ATP process groups, so Python's
    GIL does not serialize theorem compilation. Ctrl-C stops owned child groups.
    """
    if workers == 1:
        for index, item in enumerate(items):
            yield index, function(item)
        return
    cancel = Event()
    pool = ThreadPoolExecutor(max_workers=workers, thread_name_prefix="isabelle")
    pending = {}
    iterator = iter(enumerate(items))
    def submit():
        try:
            index, item = next(iterator)
        except StopIteration:
            return False
        pending[pool.submit(run_cancellable, function, item, cancel)] = index
        return True
    try:
        for _ in range(workers):
            if not submit():
                break
        while pending:
            ready, _ = wait(pending, timeout=30 if on_wait else None, return_when=FIRST_COMPLETED)
            if not ready and on_wait:
                on_wait()
            for future in sorted(ready, key=lambda f: pending[f]):
                index = pending.pop(future)
                result = future.result()
                # Refill before coordinator-side checkpoint/serialization work.
                submit()
                yield index, result
    finally:
        cancel.set()
        for future in pending:
            future.cancel()
        pool.shutdown(wait=True, cancel_futures=True)


def build_sessions(config, sessions, plan, *, directory=None):
    """Build distribution sessions with the library limits."""
    if directory is None:
        base = repo_path(RUNTIME_DIR) / "dependency_builds"
        base.mkdir(parents=True, exist_ok=True)
        directory = Path(tempfile.mkdtemp(prefix="build-", dir=base))
    directory.mkdir(parents=True, exist_ok=True)
    command = config.library_build_command(jobs=plan.dependency_jobs, threads=plan.dependency_threads)
    for root in config.session_roots:
        command += ["-d", str(repo_path(root))]
    command += sorted(sessions)
    (directory / "command.json").write_text(json.dumps(command, indent=2) + "\n", encoding="utf-8")
    print(f"DEPENDENCIES: jobs={plan.dependency_jobs}, threads/session={plan.dependency_threads}; "
          "Isabelle will reuse current heaps. Log: " + str(directory / "build.log"), flush=True)
    started = time.monotonic()
    process = OwnedProcess(command, directory=directory, env=config.environment(),
        log_path=directory / "build.log", timeout_s=config.dependency_timeout_s,
        deadline=started + config.dependency_timeout_s)
    try:
        code = process.run()
    except (TimeoutError, OSError) as exc:
        diagnostics = build_diagnostics(directory, getattr(getattr(process, "process", None), "returncode", None))
        raise NativeFailure("import_error", build_error(f"dependency build stopped. {exc}", diagnostics),
                            details=diagnostics) from exc
    diagnostics = build_diagnostics(directory, code)
    if code:
        raise NativeFailure("import_error", build_error("dependency build failed", diagnostics), details=diagnostics)
    return {"ok": True, "sessions": sorted(sessions), "jobs": plan.dependency_jobs,
            "threads_per_session": plan.dependency_threads, "parallel_proofs": 1,
            "duration_seconds": round(time.monotonic() - started, 3), **diagnostics}


def prepare_adapter(config, backend, plan, *, directory=None):
    """Build the jobs' parent and compile the worker. The first run of an installation also builds HOL."""
    if not backend.get("session_heaps_sha256"):
        # HOL needs the library limits, which are longer than one target's limit.
        build_sessions(config, {config.base_session}, plan, directory=directory)
    native = NativeSearch(config)
    parent = native.infrastructure(deadline=time.monotonic() + config.target_timeout_s)
    native.check_worker(parent, deadline=time.monotonic() + config.target_timeout_s)
    return parent


def needs_import_heaps(records):
    return any(row.get("source") in IMPORT_HEAP_SOURCES for row in records)


def prepare_batch(config, records, plan):
    """Build what the jobs share. The import heaps compile the needed library
    theories from source, so no complete library session has to be built."""
    config = replace(config, threads=plan.threads_per_worker)
    backend = config.metadata()  # Validate release/settings before any build.
    # The adapter compiles in seconds. Report a broken one before a long library build.
    parent = prepare_adapter(config, backend, plan)
    imports = None
    if needs_import_heaps(records):
        from .import_cache import prepare_import_parents
        imports, _ = prepare_import_parents(config, records, plan, parent)
    return config, backend, lambda cfg: PreparedNative(cfg, parent, import_parents=imports)


def gate_records(records, *, config, plan, results_dir, sketch_source, fail_fast=False):
    from ..common import key
    from .preflight import control_record, preflight
    valid = [row for row in records if not row.get("input_error")]
    if not valid:
        return {}
    control_row = control_record("by simp", source=valid[0]["source"], sketch_source=sketch_source)
    config, backend, factory = prepare_batch(config, [*valid, control_row], plan)
    control = preflight(control_row,
        config=config, backend_metadata=backend, results_dir=results_dir, sketch_source=sketch_source,
        native_factory=factory)
    if not control["ok"]:
        raise RuntimeError("native capability controls failed: " + json.dumps(control))
    def check(row):
        return preflight(row, config=config, controls=False, backend_metadata=backend, results_dir=results_dir,
                         sketch_source=sketch_source, native_factory=factory)
    blocked = {}
    for index, result in completed_jobs(check, valid, workers=plan.workers):
        row = valid[index]
        print(f"CONTEXT {'PASS' if result['ok'] else 'FAIL'} {row['topic']}/{row['target_key']}", flush=True)
        if not result["ok"]:
            blocked[key(row)] = {"failure_category": result.get("failure_category") or "context_error",
                                  "error": result.get("error") or "context preflight failed"}
            if fail_fast:
                raise RuntimeError(blocked[key(row)]["error"])
    return blocked

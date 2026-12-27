"""ITPEval's direct translation: one request per theorem, then Isabelle builds the returned theory.

The prompt, the single request, the refusal of unfinished proofs and the session setup are those of ITPEval
(https://github.com/lean-dojo/ITPEval). The request holds no Isabelle text, and nothing searches for a proof
or repairs one. A pass means that Isabelle accepts the whole theory that the model wrote.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import replace
import re
import time
from uuid import uuid4

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import (
    append_jsonl, fingerprint, key, repo_path, write_jsonl,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.isabelle_syntax import tokens
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.preflight_storage import replace_file, write_json
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.prompt import Prompt, normalize_visible_content
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.native_search import (
    NativeFailure, NativeSearch, quote,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.parallel import (
    build_sessions, completed_jobs, plan_parallel,
)
from eval.pipeline.hol_light_to_isabelle.context_helpers.contracts import ContextConfig
from eval.pipeline.hol_light_to_isabelle.context_helpers.diagnostics import diagnostic_excerpt
from eval.pipeline.hol_light_to_isabelle.context_helpers.source_index import load_source
from eval.pipeline.translation.prompt import build_prompt

from .answers import IDENTITY, collect_answers
from .reuse import rows
from .used_source import used_source

ARM = "itpeval"
PROMPT_VERSION = "itpeval_proofs"
CHECK_VERSION = "itpeval_isabelle2026_v1"
# ITPEval refuses these words in a proof translation, because Isabelle accepts a theory with oops or an axiom.
# The last two are options that switch off a part of the proof checking.
REFUSED = frozenset("""
sorry admit admitted oops cheat axiomatization oracle ML ML_file setup local_setup quick_and_dirty smt_oracle
""".split())
THEOREMS = frozenset({"lemma", "theorem", "corollary", "proposition", "schematic_goal"})
# The first of these library sessions that a theory imports becomes the parent of its session, so that its heap
# is built once and outside the time limit. ITPEval starts from HOL and loads every library again for each theory.
PARENTS = ("HOL-Probability", "HOL-Complex_Analysis", "HOL-Homology", "HOL-Analysis", "HOL-Decision_Procs",
           "HOL-Algebra", "HOL-Number_Theory", "HOL-Computational_Algebra")
ITPEVAL_TIMEOUT_S = 120
IMPORT_ERRORS = ("Cannot load theory", "Bad import of theory", "Bad imports session")
RETRIED = {"worker_failure", "resource_error"}  # Problems of the computer, not of the translation.
CONTROL = 'theory Control imports Main begin\nlemma "rev (rev xs) = xs" by simp\nend\n'


def theorem_source(record):
    """The part of the theorem's HOL Light file that the theorem uses.

    ITPEval sends whole files, but a file of these datasets can hold thousands of theorems.
    """
    source = load_source(record, ContextConfig())
    return used_source(source.index, source.root)


def translation_prompt(record):
    system, user = build_prompt(title=record["hol_light_target_name"], src_prover="hol-light", tgt_prover="isabelle",
                                source_content=theorem_source(record), mode="proofs")
    return Prompt(system, user, PROMPT_VERSION)


def readable_theory(answer, encode):
    """Prepare the answer as the pipeline prepares a Sketch, and name what ITPEval's own build would reject."""
    theory = normalize_visible_content(answer)
    encoded = encode(theory)
    return encoded, [name for name, changed in (("Markdown fence", theory != answer.strip()),
                                                ("Unicode symbols", encoded != theory)) if changed]


def refusal(theory):
    """Why a theory does not count as a translation, before Isabelle sees it."""
    try:
        words = {token.text for token in tokens(theory) if token.kind == "word"}
    except ValueError:
        return None  # An unterminated string or comment. Isabelle reports it.
    if words & REFUSED:
        return "incomplete_translation", "The theory uses " + ", ".join(sorted(words & REFUSED))
    return None if words & THEOREMS else ("no_theorem", "The answer states no theorem")


def theory_header(theory):
    """The theory name and the library sessions of the imports, as ITPEval reads them."""
    try:
        header = [token.text for token in tokens(re.split(r"\bbegin\b", theory, maxsplit=1)[0])]
    except ValueError:
        header = []  # An unterminated string or comment. Isabelle reports it.
    name = next((name.strip('"') for before, name, after in zip(header, header[1:], header[2:])
                 if before == "theory" and after == "imports"), "")
    sessions = dict.fromkeys(found[1] for item in header if (found := re.match(r'"(HOL-[\w-]+)\.', item)))
    return name if re.fullmatch(r"[A-Za-z][A-Za-z0-9_'.-]*", name) else "Hello", list(sessions)


def parent_session(sessions):
    return next((name for name in PARENTS if name in sessions), "HOL")


def check_theory(theory, *, config, directory):
    """Build the theory as the only one of its session. Return None, or the failure category and the message."""
    directory.mkdir(parents=True, exist_ok=True)
    name, sessions = theory_header(theory)
    parent, session = parent_session(sessions), "ITPEval_" + uuid4().hex
    imported = " ".join(quote(item) for item in sessions if item != parent)
    (directory / "ROOT").write_text(
        f"session {quote(session)} = {quote(parent)} +\n  options [document = false]\n"
        + (f"  sessions {imported}\n" if imported else "") + f"  theories {quote(name)}\n", encoding="utf-8")
    (directory / f"{name}.thy").write_text(theory + "\n", encoding="utf-8")
    try:
        code = NativeSearch(config).run_build(directory, session, timeout_s=config.target_timeout_s,
                                              deadline=time.monotonic() + config.target_timeout_s)
    except NativeFailure as exc:
        if exc.category == "timeout":
            return "timeout", f"Isabelle did not finish within {config.target_timeout_s:g} s"
        return exc.category, str(exc)
    if code == 0:
        return None
    log = (directory / "build.log").read_text(encoding="utf-8", errors="replace")
    errors = "\n".join(line for line in log.splitlines() if line.startswith("***"))
    if code in (137, -9):
        return "resource_error", f"Isabelle was killed (exit status {code})"
    if not errors:
        return "worker_failure", f"Isabelle stopped without an error message (exit status {code})"
    category = "import_error" if any(marker in errors for marker in IMPORT_ERRORS) else "isabelle_error"
    return category, errors[:4000]


def prepare_isabelle(config, plan, output):
    """Fail before the first request if this Isabelle cannot check a one-line theory. Identify it for reuse."""
    backend = config.metadata()
    build_sessions(config, {"HOL"}, plan)
    problem = check_theory(CONTROL, config=config, directory=output / "control")
    if problem:
        raise NativeFailure(problem[0], "Isabelle rejects the control theory. " + problem[1],
                            details={"build_log_path": str(output / "control" / "build.log")})
    return [backend["isabelle_version_banner"], backend["distribution_sources_sha256"]]


def saved_checks(folders):
    """Finished checks by fingerprint. This run's own folder comes first in the list and wins."""
    found = {}
    for folder in reversed(folders):
        for row in rows(folder / "verified.jsonl"):
            if row.get("check_fingerprint") and row.get("failure_category") not in RETRIED:
                found[row["check_fingerprint"]] = {**row, "reused_from": folder.relative_to(repo_path(".")).as_posix()}
    return found


def check_all(records, answers, *, config, plan, isabelle, folders, output):
    """Check every answer once, saving each result as it arrives."""
    encode, saved, results, waiting = NativeSearch(config).encode_symbols, saved_checks(folders), {}, []
    for i, (record, answer) in enumerate(zip(records, answers)):
        # The reference statement is only for readers of the results.
        row = {field: record[field] for field in (*IDENTITY, "hol_light_statement", "isabelle_statement")}
        if answer["error"]:
            results[i] = {**row, "verified": False, "verify_error": answer["error"],
                          "failure_category": answer["response"].get("failure_category", "translation_error")}
            continue
        theory, converted = readable_theory(answer["answer"], encode)
        row.update(isabelle_translation=theory, converted=converted, check_fingerprint=fingerprint(
            [CHECK_VERSION, key(answer), theory, isabelle, config.target_timeout_s, config.threads]))
        if problem := refusal(theory):
            results[i] = {**row, "verified": False, "failure_category": problem[0], "verify_error": problem[1]}
        elif row["check_fingerprint"] in saved:
            results[i] = {**saved[row["check_fingerprint"]], **row}
        else:
            waiting.append((i, {**row, "parent_session": parent_session(theory_header(theory)[1])}))

    parents = {row["parent_session"] for _, row in waiting} - {"HOL"}
    if parents:
        build_sessions(config, parents, plan)

    def check(job):
        _, row = job
        started = time.monotonic()
        label = re.sub(r"[^A-Za-z0-9_]+", "-", f"{row['theorem_id']}-{row['target_key']}")[:60]
        directory = output / "theories" / f"{label}-{row['check_fingerprint'][:8]}"
        problem = check_theory(row["isabelle_translation"], config=config, directory=directory)
        return {**row, "verified": problem is None, "failure_category": problem and problem[0],
                "verify_error": problem[1] if problem else "",
                "theory_directory": directory.relative_to(repo_path(".")).as_posix(),
                "verify_duration_seconds": round(time.monotonic() - started, 3)}

    for position, result in completed_jobs(check, waiting, workers=plan.workers):
        results[waiting[position][0]] = result
        append_jsonl(output / "verified.jsonl", result)
        print(f"ISABELLE {'PASS' if result['verified'] else 'FAIL'} {result['topic']}/{result['target_key']}", flush=True)
    ordered = [results[i] for i in range(len(answers))]
    # Leave one row per theorem, in the order of the sample.
    path = output / "verified.jsonl"
    replace_file(write_jsonl(path.with_name("verified.jsonl.tmp"), [
        {name: value for name, value in row.items() if name != "reused_from"} for row in ordered]), path)
    return ordered


def allowances(result):
    """What this check permits and ITPEval's own check does not."""
    found = list(result.get("converted", ()))
    if result.get("parent_session", "HOL") != "HOL":
        found.append("library heap")
    if result.get("verify_duration_seconds", 0) > ITPEVAL_TIMEOUT_S:
        found.append(f"more than {ITPEVAL_TIMEOUT_S} s")
    return found


def outcome(answer, result):
    """The compact row that the reports read. Shared fields have the names that the Sketch experiments use."""
    usage = answer["response"].get("usage") or {}
    built = "theory_directory" in result
    row = {"target": list(key(answer)), "arm": ARM, "verified": result["verified"],
           "failure_category": result["failure_category"],
           "input_tokens": usage.get("input_tokens", usage.get("prompt_tokens")),
           "cached_tokens": usage.get("cached_tokens"),
           "output_tokens": usage.get("output_tokens", usage.get("completion_tokens")),
           "translation_s": answer["duration_seconds"], "verify_s": result.get("verify_duration_seconds"),
           "translation_requested": "reused_from" not in answer, "built": built and "reused_from" not in result,
           "allowances": allowances(result), "theory_directory": result.get("theory_directory")}
    for name, source in (("translation_reused_from", answer), ("proof_reused_from", result)):
        if "reused_from" in source:
            row[name] = source["reused_from"]
    if not result["verified"]:
        stage = "translation" if answer["error"] else "isabelle" if built else "translation_guard"
        row["failure_detail"] = {"stage": stage, "reason": diagnostic_excerpt(result["verify_error"])}
    return row


def run_direct_translation(records, *, output, folders, config=None, llm=None, parallel=None, concurrency=1,
                           inspect_only=False, batch=False):
    """Translate and check every theorem, or only write the requests for inspection. Return the run's summary."""
    # Theorems of one file share its parsed source.
    prompts = {key(record): translation_prompt(record) for record in sorted(records, key=lambda row: row["topic"])}
    jobs = [(record, prompts[key(record)]) for record in records]
    summary = {"experiment": ARM, "inspect_only": inspect_only, "targets": len(records), "blocked_targets": 0,
               "selection_failures": {}, "prompt_version": PROMPT_VERSION,
               "prompt_chars": sum(len(prompt.system_prompt) + len(prompt.user_prompt) for _, prompt in jobs)}
    write_jsonl(output / ("inspection.jsonl" if inspect_only else "prompts.jsonl"), [
        {"target": list(key(record)), "status": "selected", "system": prompt.system_prompt, "user": prompt.user_prompt}
        for record, prompt in jobs])
    if inspect_only:
        return summary
    # As in ITPEval, only the Isabelle distribution is available. An AFP entry could contain the theorem itself.
    # The threads in the config are for the provers of the other experiments. A build needs only one.
    config = replace(config, session_roots=(), threads=1)
    plan = plan_parallel(config, **(parallel or {}))
    config = replace(config, threads=plan.threads_per_worker)
    isabelle = prepare_isabelle(config, plan, output)
    answers = collect_answers(jobs, name="translations", llm=llm, concurrency=concurrency, folders=folders,
                              output=output, batch=batch)
    results = check_all(records, answers, config=config, plan=plan, isabelle=isabelle, folders=folders, output=output)
    write_jsonl(output / "outcomes.jsonl", [outcome(*pair) for pair in zip(answers, results)])
    summary.update(verified=sum(row["verified"] for row in results), proof_parallelism=plan.metadata(),
                   target_timeout_s=config.target_timeout_s, failures=dict(Counter(
                       row["failure_category"] for row in results if not row["verified"])))
    write_json(output / "run.json", summary)
    return summary

"""Capture concise failure evidence alongside each evaluation outcome."""

from pathlib import Path
import re

from ..babel_formal_pipeline.common import repo_path

DIAGNOSTIC_CHARS = 240


def diagnostic_excerpt(message):
    lines = [line.strip() for line in (message or "").splitlines() if line.strip()]
    if not lines:
        return ""
    # Isabelle builds put the actionable compiler error after the wrapper error.
    errors = [line[4:] for line in lines if line.startswith("*** ")
              and not line.startswith(("*** At command", "*** The error(s) above", "*** Unfinished session"))]
    line = errors[0] if errors else lines[0]
    if len(errors) > 1 and (line.endswith(":") or line.startswith("ML error (")):
        # The first line gives the position and the next one the error itself.
        line = line.removesuffix(":") + ". " + errors[1]
    line = re.sub(r"^(?:(?:NativeFailure|InferenceError|TimeoutError|ValueError|RuntimeError): )+", "", line)
    # Keep the file name of an absolute path.
    line = re.sub(r'(?<=")(?:[A-Za-z]:)?[\\/][^"]*[\\/](?=[^"\\/]+")', "", line)
    text = " ".join(line.split()).removesuffix(":").removesuffix("; isolated job aborted")
    return text if len(text) <= DIAGNOSTIC_CHARS else text[:DIAGNOSTIC_CHARS - 3].rstrip() + "..."


def stop_reason(exc):
    """Explain a stopped run in one line and name the Isabelle log if one exists."""
    message = str(exc)
    reason = diagnostic_excerpt(message)
    first = message.partition("\n")[0].partition(" (exit status")[0].strip()
    if "\n*** " in message and first and first != reason:
        reason = f"{first}. {reason}"
    log = getattr(exc, "details", {}).get("build_log_path")
    if log:
        root = repo_path(".")
        log = Path(log).relative_to(root).as_posix() if Path(log).is_relative_to(root) else log
        reason = f"{reason.rstrip('.')}. Build log {log}"
    return f"{type(exc).__name__}. {reason}"


def request_failure(error, response):
    """Describe a failed model request and name its HTTP status."""
    status = (response or {}).get("status_code")
    if status == 429:
        return "API returned HTTP 429 (rate limit or quota)."
    reason = diagnostic_excerpt(error)
    return f"HTTP {status}. {reason}" if type(status) is int else reason


def failure_detail(result, selection, obligation):
    if selection.get("status") == "failed":
        return {"stage": selection.get("failed_stage", "context"), "reason": diagnostic_excerpt(selection.get("error"))}

    if result.get("sketch_error"):
        stage = "sketch_validation" if result.get("sketch_response_content") else "sketch"
        return {"stage": stage, "reason": request_failure(result["sketch_error"], result.get("sketch_response"))}

    native_error = (result.get("native_search") or {}).get("error")
    step_error = obligation.get("error")
    reason = diagnostic_excerpt(step_error or native_error or result.get("verify_error"))
    if result.get("failure_category") in {"timeout", "interrupt_breakdown"} and native_error:
        reason = diagnostic_excerpt(native_error)
    detail = {"stage": "prove", "reason": reason}
    for field in ("line", "preceding_line"):
        value = str(obligation.get(field, ""))
        if value.isdecimal() and int(value) > 0:
            detail[field] = int(value)
            break
    return detail

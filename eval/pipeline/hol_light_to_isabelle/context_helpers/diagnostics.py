"""Capture concise failure evidence alongside each evaluation outcome."""

import re

DIAGNOSTIC_CHARS = 240


def diagnostic_excerpt(message):
    lines = [line.strip() for line in (message or "").splitlines() if line.strip()]
    if not lines:
        return ""
    # Isabelle builds put the actionable compiler error after the wrapper error.
    line = next((line[4:] for line in lines if line.startswith("*** ")
                 and not line.startswith(("*** At command", "*** The error(s) above", "*** Unfinished session"))),
                lines[0])
    line = re.sub(r"^(?:(?:NativeFailure|InferenceError|TimeoutError|ValueError|RuntimeError): )+", "", line)
    line = re.sub(r'(?<=Cannot load theory file ")[^"]+',
                  lambda match: match[0].replace("\\", "/").rsplit("/", 1)[-1], line)
    text = " ".join(line.split()).removesuffix(":").removesuffix("; isolated job aborted")
    return text if len(text) <= DIAGNOSTIC_CHARS else text[:DIAGNOSTIC_CHARS - 3].rstrip() + "..."


def failure_detail(result, selection, obligation):
    if selection.get("status") == "failed":
        return {"stage": "context", "reason": diagnostic_excerpt(selection.get("error"))}

    if result.get("sketch_error"):
        stage = "sketch_validation" if result.get("sketch_response_content") else "sketch"
        reason = diagnostic_excerpt(result["sketch_error"])
        status = (result.get("sketch_response") or {}).get("status_code")
        if status == 429:
            reason = "API returned HTTP 429 (rate limit or quota)."
        elif type(status) is int:
            reason = f"HTTP {status}. {reason}"
        return {"stage": stage, "reason": reason}

    native_error = (result.get("native_search") or {}).get("error")
    step_error = obligation.get("error")
    reason = diagnostic_excerpt(step_error or native_error or result.get("verify_error"))
    if result.get("failure_category") == "timeout" and native_error:
        reason = diagnostic_excerpt(native_error)
    detail = {"stage": "prove", "reason": reason}
    for field in ("line", "preceding_line"):
        value = str(obligation.get(field, ""))
        if value.isdecimal() and int(value) > 0:
            detail[field] = int(value)
            break
    return detail

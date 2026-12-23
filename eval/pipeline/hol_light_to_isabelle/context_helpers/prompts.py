"""Contract and direct Sketch prompt for complete HOL Light helper proofs."""

import re

from ..babel_formal_pipeline.common import fingerprint

BUNDLE_FIELD = "source_helper_bundle"
BUNDLE_DIGEST = "source_helper_bundle_sha256"
BUNDLE_VERSION = "hol_light_source_helper_bundle_v1"
EXPAND_PROMPT_VERSION = "expand_p2"

SUPPORT_TITLE = "COMPLETED HOL LIGHT HELPER PROOFS"
EXPANSION_RULES = (
    "HELPER PROOFS\n"
    "- " + SUPPORT_TITLE + " show how the source proves facts that the selected proof uses. For each "
    "instance that still needs a proof, turn the relevant steps into a local have: children before their "
    "dependents, where their variables and premises are in scope. Discharge every premise from the "
    "oracle's assumptions, the context or proved facts, and use the existing target definitions. Close the "
    "local proof with a method, or with a standalone sledgehammer gap and the relevant facts.\n"
    "- A possible Isabelle counterpart is one of the supplied facts. Check its types, premises and "
    "conclusion before applying it."
)


def is_expansion(record):
    arm = record.get("metadata", {}).get("context_experiment", {}).get("arm", "")
    return arm.split("-", 1)[0] == "expand"


def expansion_rules(record):
    """Every target of an expand arm gets these rules, so its system prompt stays the same."""
    return "\n\n" + EXPANSION_RULES if is_expansion(record) else ""


def direct_prompt_version(record, base_version):
    if is_expansion(record):
        return f"{base_version}_{EXPAND_PROMPT_VERSION}"
    return base_version


def validate_bundle(record):
    """Check the published bundle against the digest of the consumed source evidence."""
    if not is_expansion(record):
        if BUNDLE_FIELD in record:
            raise ValueError("source helper bundle requires an expand experiment arm")
        return None
    bundle = record.get(BUNDLE_FIELD)
    digest = record["metadata"]["context_experiment"].get(BUNDLE_DIGEST)
    if (not isinstance(bundle, dict) or bundle.get("version") != BUNDLE_VERSION
            or not isinstance(bundle.get("helpers"), list) or fingerprint(bundle) != digest):
        raise ValueError("missing, unsupported or stale source helper bundle")
    seen = set()
    for helper in bundle["helpers"]:
        if (not isinstance(helper, dict)
                or any(not isinstance(helper.get(field), str) or not helper[field].strip()
                       for field in ("id", "name", "statement", "proof"))
                or not isinstance(helper.get("references"), dict)
                or helper["id"] in seen or helper["name"] == record.get("hol_light_target_name")):
            raise ValueError("invalid source helper package")
        seen.add(helper["id"])
    return bundle


def _quoted(text):
    # Use a fence longer than any run of tildes in the source.
    longest = max((len(match.group()) for match in re.finditer(r"~{3,}", text)), default=2)
    fence = "~" * (longest + 1)
    return f"{fence}\n{text}\n{fence}"


def render_helper(helper, *, with_proof=True):
    """Write a helper as HOL Light source and name the Isabelle facts that may correspond to it."""
    name, term = helper["name"], chr(96) + helper["statement"] + chr(96)
    names = [fact["name"] for fact in helper["references"].get("isabelle_candidates", ())]
    note = f"(* Possible Isabelle counterpart: {', '.join(names)} *)\n" if names else ""
    if with_proof:
        return f"{note}let {name} = prove\n ({term},\n  {helper['proof']});;"
    return f"{note}let {name} = {term};;"


def render_support(helpers):
    if not helpers:
        return ""
    return f"\n\n{SUPPORT_TITLE}\n" + _quoted("\n\n".join(map(render_helper, helpers)))

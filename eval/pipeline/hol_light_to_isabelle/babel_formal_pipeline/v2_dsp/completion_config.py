"""Independent inference profile for all proof-completion stages."""

import json

from eval.pipeline.proof_transfer.llm import resolve_model_config

from ..common import fingerprint, repo_path
from .proof_completion import ProofCompletion

# The local provers and the names of their result folders. The first one is the default.
PROVERS = {
    "muse-glimmer-xhigh": "eval/configs/inference/muse_glimmer_completion.example.json",
    "qwen4-xhigh": "eval/configs/inference/qwen4_completion.example.json",
}
DEFAULT_PROFILE = PROVERS["muse-glimmer-xhigh"]


def prover_name(profile=None):
    """Name the result folder of a completion profile. Profiles of the user get a digest of their content."""
    path = repo_path(profile or DEFAULT_PROFILE)
    for name, known in PROVERS.items():
        if repo_path(known) == path:
            return name
    return fingerprint(json.loads(path.read_text(encoding="utf-8")))[:10]


def add_completion_arguments(parser, *, standalone=False):
    parser.add_argument("--proof-completion", action="store_true",
                        help="Let a model go on after a timeout or a rejected Sketch step "
                             "(default: local Muse Glimmer 1.5 30B xhigh)")
    flags = ["--completion-llm-config"]
    if standalone:
        flags.append("--llm-config")
    parser.add_argument(*flags, metavar="PROFILE",
                        help=f"Completion JSON profile (default: {DEFAULT_PROFILE})" +
                        ("" if standalone else " or 'sketch' to reuse the Sketch model"))
    parser.add_argument("--completion-concurrency", type=int, help="Maximum simultaneous completion requests")


def resolve_completion(args, sketch=None, *, dry_run=False):
    profile = args.completion_llm_config
    limit = args.completion_concurrency
    if not args.proof_completion:
        if profile is not None or limit is not None:
            raise ValueError("completion settings require --proof-completion")
        return None
    if profile == "sketch":
        if sketch is None:
            raise ValueError("provide a completion JSON profile when running standalone Prove")
        llm = sketch
    else:
        llm = resolve_model_config(profile or DEFAULT_PROFILE, dry_run=dry_run)
    if llm.backend == "vllm":
        if not dry_run and llm.server_info is None:
            raise ValueError(f"Missing local completion manifest {llm.server_manifest}. "
                             "Start the vLLM server or explicitly choose a completion profile.")
        capacity = (llm.server_info or {}).get("settings", {}).get("max_num_seqs", 1)
        if type(capacity) is not int or capacity < 1:
            raise ValueError("invalid max_num_seqs in the completion server manifest")
        limit = capacity if limit is None else min(limit, capacity)
    elif limit is None:
        limit = getattr(args, "sketch_concurrency", 1)
    return ProofCompletion(llm, concurrency=min(limit, args.workers))

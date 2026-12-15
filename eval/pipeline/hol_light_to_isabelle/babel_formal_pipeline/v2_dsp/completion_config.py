"""Independent inference profile for all proof-completion stages."""

from eval.pipeline.proof_transfer.llm import resolve_model_config

from .proof_completion import ProofCompletion

DEFAULT_PROFILE = "eval/configs/inference/qwen4_completion.example.json"


def add_completion_arguments(parser, *, standalone=False):
    parser.add_argument("--proof-completion", action="store_true",
                        help="Attempt proof completion after native timeouts (default model: local Qwen4 xhigh)")
    flags = ["--completion-llm-config"]
    if standalone:
        flags.append("--llm-config")
    parser.add_argument(*flags, metavar="PROFILE",
                        help="Completion JSON profile (default: local Qwen4 xhigh)" +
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
        llm = resolve_model_config(profile or DEFAULT_PROFILE, default_effort="high", dry_run=dry_run)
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

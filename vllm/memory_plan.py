"""Share out limited memory on several GPUs between a model and its KV cache (standard library only).

vLLM keeps the KV cache of a layer on the GPU that runs the layer, so the weights cannot sit on one GPU and the KV
cache on the others. The plan spreads the layers over all GPUs instead, and each GPU holds its share of both.
"""

from __future__ import annotations

from itertools import combinations
import json
import math
from pathlib import Path
import re
from typing import NamedTuple

GB = 10**9
# What each GPU needs besides the weights and the KV cache.
CUDA_MEMORY = 2*GB     # CUDA's and NCCL's own memory, which PyTorch's limit does not cover
WORKING_MEMORY = 4*GB  # activations, CUDA graphs and other buffers
SPARE = 1*GB           # stays free where other programs leave less than the limit
BATCH_TOKENS = 8192    # vLLM's default batch on an H100, fixed because both needs above and below depend on it


class Checkpoint(NamedTuple):
    layers: list[int]  # weight bytes of each decoder layer
    shared: int        # weight bytes of the embedding, the last norm and the output head
    cycle: int         # one layer in each cycle attends to the whole context, the others to a window
    window: int        # tokens in that window
    heads: int         # heads in the KV cache of a layer
    head_bytes: int    # bytes of one token in one of these heads


def read_checkpoint(directory: Path) -> Checkpoint:
    """Read the sizes of the text model from the headers of its weight files."""
    config = json.loads((directory/"config.json").read_text(encoding="utf-8"))
    config = config.get("text_config", config)
    count = config["num_hidden_layers"]
    kinds = config.get("layer_types") or ["full_attention"]*count
    cycle = kinds.index("full_attention") + 1 if "full_attention" in kinds else count
    if kinds != (["sliding_attention"]*(cycle - 1) + ["full_attention"])*(count//cycle):
        raise ValueError("gpu_memory_limit_gb supports only models that repeat one cycle of sliding window layers "
                         "and a full attention layer")
    layers, shared = [0]*count, 0
    for path in directory.glob("*.safetensors"):
        with path.open("rb") as stream:
            header = json.loads(stream.read(int.from_bytes(stream.read(8), "little")))
        for name, tensor in header.items():
            if name == "__metadata__" or "vision" in name:
                continue
            start, end = tensor["data_offsets"]
            if layer := re.search(r"\.layers\.(\d+)\.", name):
                layers[int(layer[1])] += end - start
            else:
                shared += end - start
    # Keys and values in BF16
    return Checkpoint(layers, shared, cycle, config.get("sliding_window") or 0,
                      config["num_key_value_heads"], 2*2*config["head_dim"])


def layer_splits(layers: int, stages: int) -> list[tuple[int, ...]]:
    """All ways to cut the layers into pipeline stages, the most even ones first."""
    splits = [tuple(end - start for start, end in zip((0, *cuts), (*cuts, layers)))
              for cuts in combinations(range(1, layers), stages - 1)]
    return sorted(splits, key=lambda split: max(split) - min(split))


def plan_memory(checkpoint: Checkpoint, *, free: list[int], limits: list[int], tensor_parallel: int, stages: int,
                tokens: int, requests: int) -> dict:
    """Plan the layers of each pipeline stage and the memory of each GPU, in bytes.

    The stages get equally many layers if the KV cache then has room for all requests at full length. Otherwise
    layers move to the GPUs that may use more memory. The KV cache gets everything that the weights leave.
    """
    budgets = [min(limit, available - SPARE) for limit, available in zip(limits, free, strict=True)]
    tightest = [min(budgets[start:start + tensor_parallel]) for start in range(0, len(budgets), tensor_parallel)]
    # A block of the KV cache holds one layer of each cycle. Window layers also keep the batches in flight.
    in_flight = (stages + 1)*BATCH_TOKENS
    request = tokens + (checkpoint.cycle - 1)*min(tokens, checkpoint.window + in_flight)
    layer_bytes = max(1, checkpoint.heads//tensor_parallel)*checkpoint.head_bytes

    room = None
    for split in layer_splits(len(checkpoint.layers), stages):
        ends = [sum(split[:stage + 1]) for stage in range(stages)]
        weights = [(sum(checkpoint.layers[end - count:end]) + checkpoint.shared)//tensor_parallel
                   for count, end in zip(split, ends)]
        token_bytes = [math.ceil(count/checkpoint.cycle)*layer_bytes for count in split]
        cached = min((budget - weight - CUDA_MEMORY - WORKING_MEMORY)//size
                     for budget, weight, size in zip(tightest, weights, token_bytes))
        if room is None or cached > room:
            room, best = cached, (split, weights, token_bytes)
        if room >= requests*request:
            break
    if room < request:
        raise ValueError(f"too little GPU memory for one request of {tokens} tokens. The GPUs may use "
                         + ", ".join(f"{budget/GB:.1f}" for budget in budgets)
                         + " GB. Free memory on them, raise --gpu-memory-limit-gb or lower max_model_len")
    split, weights, token_bytes = best
    return {
        "layers": list(split),
        "kv_cache_bytes": room*max(token_bytes),
        "full_length_requests": room//request,
        "gpus": [{
            "limit_bytes": limit, "free_bytes": available, "pytorch_bytes": budget - CUDA_MEMORY,
            "weight_bytes": weights[gpu//tensor_parallel], "kv_cache_bytes": room*token_bytes[gpu//tensor_parallel],
        } for gpu, (limit, available, budget) in enumerate(zip(limits, free, budgets))],
    }


def describe(plan: dict, tokens: int) -> str:
    lines = [f"GPU {index} may use {(gpu['pytorch_bytes'] + CUDA_MEMORY)/GB:.1f} GB "
             f"({gpu['free_bytes']/GB:.1f} GB are free): weights {gpu['weight_bytes']/GB:.1f} GB, "
             f"KV cache {gpu['kv_cache_bytes']/GB:.1f} GB" for index, gpu in enumerate(plan["gpus"])]
    return "\n".join([*lines, f"Layers per pipeline stage: {', '.join(map(str, plan['layers']))}. The KV cache "
                              f"has room for {plan['full_length_requests']} requests of {tokens} tokens"])

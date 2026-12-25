"""Validate the isolated environment and exec the official vLLM server."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import importlib.metadata as packages
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import socket
import sys

from memory_plan import BATCH_TOKENS, describe, plan_memory, read_checkpoint
from settings import ROOT, cache_environment, memory_limits, read_config, repo_path, verify_checkpoint


def reasoning_parser(config):
    if "Muse-Glimmer" in config["model"]:
        return "muse_glimmer"
    return "qwen4" if config["model"].startswith("Qwen/Qwen4-") else "qwen3"


def command(config: dict, memory: dict | None = None) -> list[str]:
    result = [
        sys.executable,"-m","vllm.entrypoints.cli.main","serve",
        str(repo_path(config["model_dir"])),
        "--served-model-name",config["model"],
        "--host",config["host"],"--port",str(config["port"]),
        "--dtype",config["dtype"],"--tensor-parallel-size",str(config["tensor_parallel_size"]),
        "--max-model-len",str(config["max_model_len"]),"--max-num-seqs",str(config["max_num_seqs"]),
        "--reasoning-parser",reasoning_parser(config),"--language-model-only","--generation-config","vllm",
    ]
    if "pipeline_parallel_size" in config:
        result.extend(["--pipeline-parallel-size",str(config["pipeline_parallel_size"])])
    if "gpu_memory_utilization" in config:
        result.extend(["--gpu-memory-utilization",str(config["gpu_memory_utilization"])])
    elif memory:
        # Give the size of the KV cache. vLLM would derive it from the free memory of the whole GPU, which other
        # programs change while the server starts.
        result.extend(["--kv-cache-memory-bytes",str(memory["kv_cache_bytes"]),
                       "--gpu-memory-utilization",str(memory["gpu_memory_utilization"]),
                       "--max-num-batched-tokens",str(BATCH_TOKENS),
                       "--worker-extension-cls","itpeval_worker.LimitedWorker"])
    if reasoning_parser(config) == "qwen4":
        # The pinned Qwen4 checkpoint ships its own tokenizer implementation.
        result.append("--trust-remote-code")
    if config["quantization"]:
        result.extend(["--quantization",config["quantization"]])
    return result


def gpu_memory(config: dict, cuda) -> dict:
    """Share out the memory that is free on the GPUs now, within the limits of the config."""
    limits = memory_limits(config)
    free,total = zip(*(cuda.mem_get_info(index) for index in range(len(limits))))
    memory = plan_memory(read_checkpoint(repo_path(config["model_dir"])),free=list(free),limits=limits,
                         tensor_parallel=config["tensor_parallel_size"],stages=config.get("pipeline_parallel_size",1),
                         tokens=config["max_model_len"],requests=config["max_num_seqs"])
    # vLLM refuses to start unless this share of each GPU is free.
    share = min(gpu["pytorch_bytes"]/size for gpu,size in zip(memory["gpus"],total))
    return {**memory,"gpu_memory_utilization":math.floor(share*1000)/1000}


def worker_environment(memory: dict) -> dict[str,str]:
    """Pass the plan to the worker processes of vLLM, which load vllm/worker/itpeval_worker.py."""
    path = os.pathsep.join(filter(None,[str(ROOT/"vllm"/"worker"),os.environ.get("PYTHONPATH")]))
    return {"PYTHONPATH":path,"VLLM_PP_LAYER_PARTITION":",".join(map(str,memory["layers"])),
            "ITPEVAL_PYTORCH_BYTES":",".join(str(gpu["pytorch_bytes"]) for gpu in memory["gpus"])}


def preflight(config: dict) -> dict:
    if platform.system()!="Linux":
        raise ValueError("the native vLLM server requires the Linux lab environment")
    conda_prefix = os.environ.get("CONDA_PREFIX")
    if not conda_prefix:
        raise ValueError("activate the Python 3.12 server environment: conda activate vllm")
    if Path(sys.prefix).resolve()!=Path(conda_prefix).expanduser().resolve():
        raise ValueError("Python must come from the active conda environment; run conda activate vllm")
    if sys.version_info[:2]!=(3,12):
        raise ValueError("the vLLM server requires Python 3.12; run conda activate vllm")
    versions = {name:packages.version(name) for name in config["expected_versions"]}
    for name,expected in config["expected_versions"].items():
        # Qwen4 builds include nightly wheels. Record the exact runtime and
        # package freeze in the manifest used by the inference cache.
        if reasoning_parser(config) == "qwen4":
            if expected == "*" and name != "vllm":
                continue
            if expected.startswith(">=") and name == "vllm":
                from packaging.version import Version
                if Version(versions[name]) >= Version(expected[2:]):
                    continue
        if versions[name]!=expected:
            raise ValueError(f"{name} must be {expected}, found {versions[name]}")
    checkpoint = verify_checkpoint(config)
    import torch
    if not torch.cuda.is_available():
        raise ValueError("CUDA GPU is unavailable in the server environment. Compare the CUDA version that nvidia-smi "
                         f"shows for the driver with PyTorch's CUDA {torch.version.cuda}")
    needed = config["tensor_parallel_size"]*config.get("pipeline_parallel_size",1)
    if torch.cuda.device_count()<needed:
        raise ValueError(f"the server needs {needed} GPUs, but only {torch.cuda.device_count()} are visible")
    gpu = []
    for index in range(torch.cuda.device_count()):
        prop = torch.cuda.get_device_properties(index)
        if config["dtype"]=="bfloat16" and prop.major<8:
            raise ValueError("bfloat16 requires supported GPU hardware; choose float16 explicitly if needed")
        gpu.append({"index":index,"name":prop.name,"memory_bytes":prop.total_memory,
                    "capability":[prop.major,prop.minor]})
    versions.update(torch=torch.__version__,cuda=torch.version.cuda,python=platform.python_version(),
                    environment_sha256=hashlib.sha256(package_freeze().encode()).hexdigest())
    manifest = {
        "schema_version":"itpeval_qwen_server_v1","model":config["model"],
        "model_revision":config["revision"],"tokenizer_revision":config["revision"],
        "model_path":str(repo_path(config["model_dir"])),
        "tokenizer_sha256":checkpoint["tokenizer_sha256"],"template_sha256":checkpoint["template_sha256"],
        "versions":versions,"gpu":gpu,
        "base_url":f'http://{config["host"]}:{config["port"]}/v1',
        "settings":{**{name:config[name] for name in (
            "dtype","quantization","tensor_parallel_size","pipeline_parallel_size","max_model_len","max_num_seqs",
            "gpu_memory_utilization") if name in config},
            "reasoning_parser":reasoning_parser(config),"language_model_only":True,"generation_config":"vllm",
            "cuda_visible_devices":os.environ.get("CUDA_VISIBLE_DEVICES")},
    }
    if "gpu_memory_limit_gb" in config:
        # Not a setting, because it differs from launch to launch and has no influence on the answers.
        manifest["memory"] = gpu_memory(config,torch.cuda)
    return manifest


def package_freeze() -> str:
    return "\n".join(sorted(f"{item.metadata['Name']}=={item.version}" for item in packages.distributions()))+"\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config",default="vllm/server.example.json")
    parser.add_argument("--dry-run",action="store_true")
    parser.add_argument("--preflight",action="store_true")
    parser.add_argument("--gpu-memory-limit-gb",type=float,nargs="+",metavar="GB",
                        help="Most memory to use on each GPU, one number for all GPUs or one for each. "
                             "Replaces gpu_memory_limit_gb of the config")
    args = parser.parse_args()
    config = read_config(args.config,memory_limit=args.gpu_memory_limit_gb)
    limited = "gpu_memory_limit_gb" in config
    if args.dry_run:
        print(json.dumps({"command":command(config),"environment":cache_environment(create=False),
                          "manifest":str(repo_path(config["manifest"])),
                          **({"planned_at_launch":"GPU memory within "+str(config["gpu_memory_limit_gb"])+" GB"}
                             if limited else {})},indent=2))
        return
    os.environ.update(cache_environment())
    os.environ.setdefault("CUDA_VISIBLE_DEVICES",config["cuda_visible_devices"])
    if limited:
        os.environ.setdefault("CUDA_DEVICE_ORDER","PCI_BUS_ID")  # The numbers of nvidia-smi
    manifest = preflight(config)
    memory = manifest.get("memory")
    if memory:
        print(describe(memory,config["max_model_len"]),file=sys.stderr,flush=True)
    if args.preflight:
        print(json.dumps(manifest,indent=2))
        return
    # Never attach to or stop an unrelated service already using this port.
    with socket.socket() as listener:
        listener.bind((config["host"],config["port"]))
    path = repo_path(config["manifest"])
    path.parent.mkdir(parents=True,exist_ok=True)
    freeze = package_freeze()
    (path.parent/"server_packages.txt").write_text(freeze,encoding="utf-8")
    manifest["started_at"] = datetime.now(timezone.utc).isoformat()
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(manifest,indent=2)+"\n",encoding="utf-8")
    temporary.replace(path)
    log = repo_path(config["log"])
    log.parent.mkdir(parents=True,exist_ok=True)
    print("Starting vLLM; server manifest: "+str(path),flush=True)
    print("Server log: "+str(log),flush=True)
    with log.open("a",encoding="utf-8") as stream:
        os.dup2(stream.fileno(),sys.stdout.fileno())
        os.dup2(stream.fileno(),sys.stderr.fileno())
    os.chdir(ROOT)
    if memory:
        os.environ.update(worker_environment(memory))
    os.execvpe(sys.executable,command(config,memory),os.environ)


if __name__ == "__main__":
    main()

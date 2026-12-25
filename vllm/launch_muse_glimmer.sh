#!/usr/bin/env bash
# Start the default prover on four GPUs. Example: bash vllm/launch_muse_glimmer.sh --gpu-memory-limit-gb 35
set -euo pipefail
SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
exec bash "$SCRIPT_DIR/launch_qwen.sh" --config vllm/server.muse_glimmer.example.json "$@"

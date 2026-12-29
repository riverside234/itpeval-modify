# Local models for ITPEval

| Model | Use | Server config | Port |
|---|---|---|---|
| Muse Glimmer 1.5 30B, 8 bits | Default prover of `--proof-completion` | `server.muse_glimmer.example.json` | 30004 |
| Qwen4-35B-A3B | Other prover | `server.qwen4.example.json` | 30003 |
| Qwen3.8-27B | Draft and Sketch | `server.example.json` | 30002 |

All three run in the same Python 3.12 environment with `requirements-vllm.txt`.

## Local Muse Glimmer proof completion

With `--proof-completion`, the runners use this model unless
`--completion-llm-config` names another profile. The checkpoint is
[Muse-Glimmer-1.5-30B-W8](https://huggingface.co/GuilhermeCBR/Muse-Glimmer-1.5-30B-W8/tree/6f8b49323c44c48884669546fb8bc682d17a8aac),
an 8-bit version of Meta's model made by a member of the community. Its model
card reports the same GSM8K accuracy as the 16-bit original and the same most
likely next token in 99% of cases. The prover thinks at the level `xhigh`.

### Set up the server once

~~~bash
cd /data/not_backed_up/yxu209/itpeval-modify
source vllm/env_vars.sh
nvidia-smi
conda activate vllm
python -m pip install -r requirements-vllm.txt
python -m pip check
vllm download-kernels
python vllm/download_model.py --config vllm/server.muse_glimmer.example.json
~~~

- `nvidia-smi` must show CUDA version 13 or later (driver 580 or later), because
  vLLM 0.36.0 is built for CUDA 13.2. With an older driver, NVIDIA's
  [cuda-compat package](https://docs.vllm.ai/en/latest/usage/troubleshooting/) can help on an H100.
- The requirements replace vLLM 0.32.0 in the environment. To keep the old one,
  install them into a new Python 3.12 environment instead.
- `vllm download-kernels` fetches compiled kernels. Without them the first start
  compiles them, which takes several minutes.
- The model takes 29.4 GiB in
  `/data/not_backed_up/yxu209/math-llm/Muse-Glimmer-1.5-30B-W8`, the `model_dir`
  of the server config. Run the last command even if the model is already there.
  It does not download finished files again, and it writes the record that the
  launcher checks.

### Start and check the server

~~~bash
cd /data/not_backed_up/yxu209/itpeval-modify
conda activate vllm
bash vllm/launch_muse_glimmer.sh --preflight
bash vllm/launch_muse_glimmer.sh
~~~

The first launch command only shows the memory plan. The second one starts the
server and writes `vllm/logs/muse_glimmer/server.log`. When the log says that the
server is ready, check it from the main environment on the same machine.

~~~bash
conda activate itpeval
python vllm/check_server.py --smoke \
  --llm-config eval/configs/inference/muse_glimmer_completion.example.json
~~~

Then run the [sampled evaluation](../eval/sampled_evaluation/README.md#llm-proof-completion)
with `--proof-completion`.

### GPU memory

The server uses four GPUs and at most 32 GB on each. Change
`gpu_memory_limit_gb` in the server config, or give a limit for one launch.

~~~bash
bash vllm/launch_muse_glimmer.sh --gpu-memory-limit-gb 35
bash vllm/launch_muse_glimmer.sh --gpu-memory-limit-gb 35 30 30 35
~~~

One number counts for every GPU. Four numbers set one limit for each, in the
order of `nvidia-smi`. A GB is 10<sup>9</sup> bytes, so 32 GB are about 30,500 MiB there.

| Limit per GPU | Weights | KV cache | Room for requests of 98,304 tokens |
|---:|---:|---:|---:|
| 25 GB | 8.1 GB | 10.9 GB | 17 |
| 30 GB | 8.1 GB | 15.9 GB | 24 |
| 32 GB | 8.1 GB | 17.9 GB | 28 |
| 35 GB | 8.1 GB | 20.9 GB | 32 |

The server answers up to 16 requests at once (`max_num_seqs`), so 25 GB are
enough. More memory helps only if you raise `max_num_seqs` too.

The launcher plans the memory at every start:

- It reads the free memory of each GPU. A GPU may use its limit, or all but 1 GB
  of its free memory if that is less.
- Every GPU holds about a quarter of the weights and of the KV cache. The 52 layers
  form two pipeline stages of 26 layers, and two GPUs share each stage. vLLM
  stores the KV cache of a layer on the GPUs that run the layer. It cannot put
  the weights on one GPU and the KV cache on the others.
- If another program leaves too little memory on a GPU, layers move to the other
  pair of GPUs. The launch stops with a message if the model does not fit.
- PyTorch gets a hard limit in each worker, 2 GB below the limit of the GPU.
  CUDA and NCCL need these 2 GB outside PyTorch.
- Another 4 GB stay free for computations. The KV cache gets the rest.

The author of the checkpoint tested this split into two stages with two GPUs each.
With `tensor_parallel_size` 4 and without `pipeline_parallel_size`, all four GPUs
work on every layer. This may answer faster on GPUs with NVLink, but it is not
tested with this checkpoint.

vLLM 0.36.0 cannot load the 8-bit embedding of the checkpoint yet.
`vllm/worker/itpeval_worker.py` adds this at the start of each worker, in the
same way as [the development version of vLLM](https://github.com/vllm-project/vllm/pull/75696).

## Local Qwen4 proof completion

To use the pinned
[Qwen4-35B-A3B checkpoint](https://huggingface.co/Qwen/Qwen4-35B-A3B/tree/c93e56b88723044caa5fb44d752795e41f7a0cc8)
as the prover, add
`--completion-llm-config eval/configs/inference/qwen4_completion.example.json`
to the run. It uses [xhigh reasoning](https://huggingface.co/Qwen/Qwen4-35B-A3B#thinking-control).

The [official recipe](https://recipes.vllm.ai/Qwen/Qwen4-35B-A3B) describes the
supported hardware. The example assumes one high-memory GPU and BF16. Plan for
GPU memory for weights and KV cache, plus host RAM for the N-gram table. Adjust
the GPU allocation and sequence limit to your hardware.

~~~bash
cd /data/not_backed_up/yxu209/itpeval-modify
conda activate vllm
python vllm/download_model.py --config vllm/server.qwen4.example.json
bash vllm/launch_qwen.sh --config vllm/server.qwen4.example.json
~~~

The Qwen4 launch uses `--trust-remote-code` for the tokenizer from the pinned
model snapshot. Review that code before running it on the lab machine. Exact
package versions and GPU settings are recorded under `vllm/logs/qwen4/`.

In the main environment on the same host, check the server once ready.

~~~bash
cd /data/not_backed_up/yxu209/itpeval-modify
conda activate itpeval
python vllm/check_server.py --smoke \
  --llm-config eval/configs/inference/qwen4_completion.example.json
~~~

Both prover servers reserve 32,768 of 98,304 tokens for generation. The client
keeps only the final answer and usage statistics. It validates the server manifest
and checks the token budget before generation. Use a matching server and
inference profile when changing the alias, port, manifest, or checkpoint.

## Qwen3.8 Draft and Sketch server

The Python 3.12 server runs in the activated `vllm` conda environment. The Python 3.10 ITPEval
environment sends HTTP requests to it; it does not import vLLM or PyTorch.
The `vllm/` directory contains scripts and deliberately has no `__init__.py`.

## Prepare the server environment on the Linux lab machine

Run from the repository root:

```bash
cd /data/not_backed_up/yxu209/itpeval-modify
conda activate vllm
source vllm/env_vars.sh

python -m pip install -r requirements-vllm.txt
python -m pip check
nvidia-smi
```

Reuse the existing Python 3.12 `vllm` environment; its directory may be outside
the repository. If it has not been created yet, run
`conda env create --file vllm/environment.yml` before `conda activate vllm`.
Keep the server environment separate from the main ITPEval environment.
Server caches, model downloads,
temporary files, and logs default under `ITPEval/vllm/` and are Git-ignored.
Only a model may lie elsewhere, with an absolute `model_dir` in its server config.

The root `requirements-vllm.txt` contains the server dependency pins.
`vllm/requirements.lock.txt` includes that same file for compatibility.
Use the root `requirements.txt` in the separate Python 3.10 main environment;
it installs the local project and its dependencies from `pyproject.toml`.

The dependency inputs are pinned to vLLM 0.36.0, Transformers 5.27.0, and
huggingface-hub 2.6.0, the versions that vLLM tested its release with. The file
also pins the packages for 8-bit weights and takes PyTorch for CUDA 13.2 from
PyTorch's own index. These are direct dependency pins,
not a complete transitive or GPU-validated lock. The launcher records the
installed packages in `vllm/logs/server_packages.txt`.
[Published vLLM dependencies](https://pypi.org/pypi/vllm/0.36.0/json).

Inspect `vllm/server.example.json` before downloading. Its initial settings
are BF16, one GPU, concurrency 1, and a 65,536-token total context. Choose GPU
allocation, tensor parallelism, dtype, and context length for the actual lab
hardware. Model weights, KV cache, and runtime allocations all need memory.
The launch preflight reports GPU capabilities and total memory; successful
model initialization remains a separate acceptance check.

To customize, copy the example to `vllm/server.local.json` and supply
`--config vllm/server.local.json` to the download and launch commands below.
The local file is ignored by Git. Preserve an existing scheduler-provided
`CUDA_VISIBLE_DEVICES`; otherwise the example selects GPU 0.

## Download and start the server

The downloader pins checkpoint commit
`1d4bf0f2ff6012fd82039f2fa52739d0dd7c60c0` from
[Qwen/Qwen3.8-27B](https://huggingface.co/Qwen/Qwen3.8-27B/tree/1d4bf0f2ff6012fd82039f2fa52739d0dd7c60c0).
It records the revision, file sizes, and tokenizer/template hashes.
A different revision requires a fresh model directory.

```bash
conda activate vllm
python vllm/download_model.py
python vllm/download_model.py --check

bash vllm/launch_qwen.sh --preflight
bash vllm/launch_qwen.sh
```

The launcher uses `$CONDA_PREFIX/bin/python` from the activated environment,
and preflight checks that the running interpreter matches that environment
and uses Python 3.12. It also checks package pins,
CUDA, GPU count, and the checkpoint manifest, then executes the official vLLM
server. It refuses an occupied port. The server runs in the foreground; use
another terminal to inspect `vllm/logs/qwen_server.log` or stop this server
with Ctrl-C in its launching terminal.

Defaults: `http://127.0.0.1:30002/v1` and served model name
`Qwen/Qwen3.8-27B`. The BFS-Prover server uses a separate port, 30001.
Launching writes `vllm/logs/server_manifest.json` with the actual model,
tokenizer/template hashes, versions, precision, GPU, and launch settings.
If the host, port, model, revision, or manifest location changes, update the
corresponding client profile too.

The command uses text-only serving, the `qwen3` reasoning parser, and explicit
generation parameters. Qwen's supported template effort labels are `low`,
`medium`, and `xhigh`; its profile starts with thinking enabled at `medium`.
[Official Qwen serving recipe](https://recipes.vllm.ai/Qwen/Qwen3.8-27B).

Preview the launch command without CUDA, installed server dependencies,
model files, or file creation:

```bash
python vllm/serve.py --dry-run
```

## Check the running server from the ITPEval environment

Use the usual ITPEval conda environment, with Python 3.10 or newer:

```bash
python vllm/check_server.py --smoke
```

This checks `/v1/models`, `/version`, the model root and runtime manifest,
then generates a small text response. Local inference does not require
`OPENAI_API_KEY`. Profiles contain environment variable names for optional
authentication, never actual credentials.

Measure every selected real Draft prompt, including full references:

```bash
python vllm/check_server.py \
  --records eval/results/hol_light_to_isabelle_v2/babel_formal_v2_exact_name_records.jsonl \
  --stage draft \
  --output eval/results/hol_light_to_isabelle_v2/qwen_prompt_lengths.json

python vllm/check_server.py \
  --records eval/results/hol_light_to_isabelle_v2/hundred-theorems/hundred_theorems_v2_records.jsonl \
  --stage draft \
  --output eval/results/hol_light_to_isabelle_v2/hundred-theorems/qwen_prompt_lengths.json
```

With saved Drafts, use `--stage itpeval-sketch` or `--stage dsp-sketch` to
measure each exact Sketch prompt. These checks use the server tokenizer and
chat template, report the largest prompt and failures, and make no generation
requests unless `--smoke` is also supplied.

For every generation, input tokens plus the configured output budget must
fit `max_model_len`. The output budget includes Qwen thinking and final
content. The adapter rejects overflow and incomplete outputs; it does not
truncate mathematical context.

## Generate a Qwen Draft

The input record files are the existing extracted dataset files.

```bash
python -m eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.generate_draft \
  --expected-root /data/not_backed_up/yxu209/itpeval-modify \
  --input eval/results/hol_light_to_isabelle_v2/babel_formal_v2_exact_name_records.jsonl \
  --topic circle_average --target-key circleAverage_center_independent \
  --llm-config eval/configs/inference/qwen_vllm.example.json \
  --output eval/results/hol_light_to_isabelle_v2/qwen_single_drafts.jsonl
```

Add `--dry-run` to preview the prompt and resolved model settings without
contacting the server or creating outputs. Omit the topic/target filters
for a batch. For Hundred Theorems use
`eval.pipeline.hol_light_to_isabelle.hundred_theorems_pipeline.generate_draft`
and its extracted record path; for example, select
`030_the_ballot_problem/all_countings`.

## Run Sketch and verification

Use the same saved Draft in either verifier baseline:

```bash
python -m eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_itpeval.run \
  --expected-root /data/not_backed_up/yxu209/itpeval-modify \
  --drafts eval/results/hol_light_to_isabelle_v2/qwen_single_drafts.jsonl \
  --topic circle_average --target-key circleAverage_center_independent \
  --sketch-llm-config eval/configs/inference/qwen_vllm.example.json \
  --samples 1

python -m eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.run \
  --expected-root /data/not_backed_up/yxu209/itpeval-modify \
  --config eval/configs/hol_light_to_isabelle/v2_dsp.local.json \
  --drafts eval/results/hol_light_to_isabelle_v2/qwen_single_drafts.jsonl \
  --topic circle_average --target-key circleAverage_center_independent \
  --sketch-llm-config eval/configs/inference/qwen_vllm.example.json \
  --samples 1
```

Each runner performs its existing prover preflight before generating a
Sketch. Add `--dry-run` to preview without installed prover dependencies.
Both baselines keep their original proof contracts: ITPEval generates a
complete body; DSP generates an Isar outline and fills its gaps before replay.

For Hundred Theorems use the corresponding
`hundred_theorems_pipeline.v2_itpeval.run` or
`hundred_theorems_pipeline.v2_dsp.run` module and its saved Draft file.

Independent Sketch generators accept `--llm-config`. The legacy Babel
`run_babel` runner accepts both `--draft-llm-config` and
`--sketch-llm-config`. Explicit `--model`, `--reasoning-effort`, and
`--max-output-tokens` values override profile settings. The saved-Draft
runners use the existing `--sketch-model` and `--sketch-reasoning-effort`
override names.

## API and mixed configurations

| Draft | Sketch | Configuration |
|---|---|---|
| API | API | Existing commands; no inference profile required |
| Qwen | Qwen | Qwen profile for Draft and Sketch |
| API | Qwen | Generate the API Draft first; select Qwen for Sketch |
| Qwen | API | Use the saved Qwen Draft; omit the Sketch profile |

The default API settings are GPT-6.1 Terra, medium reasoning for Draft and
Sketch, and 16,000 output tokens. The API branch keeps Responses input and
reasoning parameters. The Qwen branch uses Chat Completions and
`chat_template_kwargs`; GPT's `high` effort is rejected for Qwen.
[OpenAI reasoning guide](https://developers.openai.com/api/docs/guides/reasoning),
[vLLM server API](https://docs.vllm.ai/en/latest/serving/online_serving/openai_compatible_server/).

With no explicit output path, API/API paths stay as before. Qwen Drafts and
Qwen/Qwen Sketch stages use a `qwen_vllm/` subdirectory under the stage's
usual output directory. Mixed runs use `api_draft_qwen_sketch/` or
`qwen_draft_api_sketch/`. Explicit output flags override these defaults.
Use distinct explicit output paths for further experimental variants.

Results retain the original record schema and add `draft_response` or
`sketch_response` with token counts, finish reason, and context budget.
Model metadata records the chosen profile and runtime identity. Only final
visible content enters `draft`, `isabelle_proof`, or `isabelle_sketch`.
Reasoning fields, raw responses, and prompt text are excluded from saved
generation output. Empty finals, unfinished thinking, length stops, and
connection errors remain failed records; there is no automatic paid-API
fallback.

Resume identities include the provider, checkpoint, runtime, sampling,
thinking settings, limits, and prompt. Existing compatible API Drafts
remain reusable. Returning to an earlier cached configuration restores its
record as the latest selected result.

## Validation status

Run from the repository root:

```bash
python -m unittest discover -s tests/hol_light_to_isabelle -p 'test_*.py'
```

Tests use a fake HTTP model/tokenizer and mocked API responses. They cover
both datasets, both Sketch variants, mixed backends, cache separation,
content-only output, and server tooling. They do not establish Qwen proof
quality, actual GPU memory fit, or native Isabelle success.

Native acceptance on the lab machine still requires the smoke request,
largest-prompt checks, one target through both verification baselines, and
one Hundred Theorems target. Keep identical prompts and sample counts when
comparing models and report their different reasoning/token budgets.

## Native Isabelle2026 direct Sketch inputs

The DSP-style pipeline supports `--sketch-source hol-light-proof --records ...`
with `--sketch-llm-config eval/configs/inference/qwen_vllm.example.json`.
There is no Draft-model call. Measure complete direct prompts with:

~~~bash
python vllm/check_server.py \
  --llm-config eval/configs/inference/qwen_vllm.example.json \
  --stage dsp-sketch --sketch-source hol-light-proof \
  --records eval/results/hol_light_to_isabelle_v2/single_records.jsonl
~~~

See [native DSP lab setup and experiment commands](../eval/pipeline/hol_light_to_isabelle/babel_formal_pipeline/v2_dsp/README.md).

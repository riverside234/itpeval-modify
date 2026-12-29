from contextlib import redirect_stdout
import importlib.util
from io import StringIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import ModuleType, SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from eval.pipeline.inference.config import repository_path


def load_script(name):
    path = repository_path("vllm/"+name+".py")
    spec = importlib.util.spec_from_file_location("itpeval_vllm_"+name,path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


MUSE_SERVER = "vllm/server.muse_glimmer.example.json"
GB = 10**9


class ServerToolTests(unittest.TestCase):
    def setUp(self):
        self.settings = load_script("settings")
        with patch.dict(sys.modules,{"settings":self.settings,"memory_plan":load_script("memory_plan")}):
            self.serve = load_script("serve")

    def test_cache_paths_and_runtime_default_config_stay_under_repo(self):
        config = self.settings.read_config()
        env = self.settings.cache_environment(create=False)
        root = repository_path("vllm")
        self.assertTrue(all(Path(value).is_relative_to(root) for value in env.values()))
        self.assertEqual(30002,config["port"])
        self.assertEqual(1,config["max_num_seqs"])
        self.assertFalse(repository_path("vllm/__init__.py").exists())
        command = self.serve.command(config)
        self.assertIn("--language-model-only",command)
        self.assertEqual("qwen3",command[command.index("--reasoning-parser")+1])
        self.assertEqual("vllm",command[command.index("--generation-config")+1])

    def test_prover_profiles_match_their_dedicated_servers(self):
        from eval.pipeline.inference.config import local_thinking, resolve_config
        from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.v2_dsp.completion_config import (
            DEFAULT_PROFILE, PROVERS)
        self.assertEqual(PROVERS["muse-glimmer-xhigh"], DEFAULT_PROFILE)
        for name, server, parser in (("muse-glimmer-xhigh", MUSE_SERVER, "muse_glimmer"),
                                     ("qwen4-xhigh", "vllm/server.qwen4.example.json", "qwen4")):
            with self.subTest(prover=name):
                config = self.settings.read_config(server)
                llm = resolve_config(PROVERS[name], dry_run=True)
                command = self.serve.command(config)
                self.assertEqual(parser, command[command.index("--reasoning-parser") + 1])
                self.assertEqual(parser, local_thinking(llm.model)[0])
                self.assertEqual(config["model"], llm.model)
                self.assertEqual(config["revision"], llm.model_revision)
                self.assertEqual(config["manifest"], llm.server_manifest)
                self.assertEqual(f"http://127.0.0.1:{config['port']}/v1", llm.base_url)
                self.assertEqual("xhigh", llm.template_kwargs()["reasoning_effort"])
                self.assertLess(llm.max_output_tokens, config["max_model_len"])

    def test_memory_limit_accepts_one_number_or_one_for_each_gpu(self):
        read, limits = self.settings.read_config, self.settings.memory_limits
        self.assertEqual([32*GB]*4, limits(read(MUSE_SERVER)))
        self.assertEqual([35*GB]*4, limits(read(MUSE_SERVER, memory_limit=[35.0])))
        self.assertEqual([35*GB, 30*GB, 30.5*GB, 35*GB], limits(read(MUSE_SERVER, memory_limit=[35, 30, 30.5, 35])))
        for wrong in ([35, 30], [0], [-1], [float("nan")], [float("inf")], ["32"], [True]):
            with self.subTest(limit=wrong), self.assertRaisesRegex(ValueError, "each of the 4 GPUs"):
                read(MUSE_SERVER, memory_limit=wrong)
        # The servers that take a share of one GPU keep doing so.
        self.assertIn("gpu_memory_utilization", read())
        with self.assertRaisesRegex(ValueError, "gpu_memory_limit_gb"):
            read(memory_limit=[35])

    def test_limited_server_starts_with_the_plan_for_its_gpus(self):
        config = self.settings.read_config(MUSE_SERVER)
        gpus = [{"pytorch_bytes": size*GB} for size in (30, 30, 24, 28)]
        memory = {"layers": [30, 22], "kv_cache_bytes": 15*GB, "gpu_memory_utilization": 0.282, "gpus": gpus}
        command = self.serve.command(config, memory)
        for option, value in (("--tensor-parallel-size", "2"), ("--pipeline-parallel-size", "2"),
                              ("--kv-cache-memory-bytes", str(15*GB)), ("--gpu-memory-utilization", "0.282")):
            self.assertEqual(value, command[command.index(option) + 1])
        with patch.dict(os.environ, {"PYTHONPATH": "/other"}):
            environment = self.serve.worker_environment(memory)
        self.assertEqual("30,22", environment["VLLM_PP_LAYER_PARTITION"])
        self.assertEqual(",".join(str(size*GB) for size in (30, 30, 24, 28)), environment["ITPEVAL_PYTORCH_BYTES"])
        folder, other = environment["PYTHONPATH"].split(os.pathsep)
        module, name = command[command.index("--worker-extension-cls") + 1].split(".")
        self.assertIn(f"class {name}:", (Path(folder)/f"{module}.py").read_text(encoding="utf-8"))
        self.assertEqual("/other", other)
        # Nothing in this folder may hide a module of vLLM or its packages.
        self.assertEqual(["itpeval_worker.py"], [path.name for path in Path(folder).glob("*.py")])

    def test_dry_run_leaves_the_memory_plan_to_the_launch(self):
        result = subprocess.run([sys.executable,"-B","vllm/serve.py","--config",MUSE_SERVER,"--dry-run",
                                 "--gpu-memory-limit-gb","35"],capture_output=True,text=True,check=True,timeout=30)
        parsed = json.loads(result.stdout)
        self.assertIn("35.0", parsed["planned_at_launch"])
        self.assertNotIn("--gpu-memory-utilization", parsed["command"])

    def test_server_dry_run_and_help_need_no_server_dependencies(self):
        result = subprocess.run([sys.executable,"-B","vllm/serve.py","--dry-run"],
                                capture_output=True,text=True,check=True,timeout=30)
        parsed = json.loads(result.stdout)
        self.assertIn("--max-model-len",parsed["command"])
        self.assertTrue(parsed["manifest"].endswith("server_manifest.json"))
        for name in ("serve","download_model","check_server"):
            result = subprocess.run([sys.executable,"-B","vllm/"+name+".py","--help"],
                                    capture_output=True,text=True,check=True,timeout=30)
            self.assertIn("--help",result.stdout)

    def test_native_preflight_refuses_the_client_environment(self):
        prefix = str(repository_path("."))
        with patch.object(self.serve.platform,"system",return_value="Linux"), patch.object(
                self.serve.sys,"prefix",prefix), patch.dict(os.environ,{"CONDA_PREFIX":prefix}), patch.object(
                self.serve.sys,"version_info",(3,10,0)):
            with self.assertRaisesRegex(ValueError,"Python 3.12"):
                self.serve.preflight(self.settings.read_config())

    def test_native_preflight_requires_an_active_conda_environment(self):
        with patch.object(self.serve.platform,"system",return_value="Linux"), patch.dict(
                os.environ,{},clear=True), patch.object(self.serve.packages,"version") as version:
            with self.assertRaisesRegex(ValueError,"conda activate vllm"):
                self.serve.preflight(self.settings.read_config())
            version.assert_not_called()

    def test_native_preflight_rejects_an_interpreter_from_another_environment(self):
        prefix = str(Path(tempfile.gettempdir())/"existing-conda-envs"/"vllm")
        with patch.object(self.serve.platform,"system",return_value="Linux"), patch.object(
                self.serve.sys,"prefix",str(repository_path("."))), patch.dict(
                os.environ,{"CONDA_PREFIX":prefix}), patch.object(self.serve.packages,"version") as version:
            with self.assertRaisesRegex(ValueError,"Python must come from the active conda"):
                self.serve.preflight(self.settings.read_config())
            version.assert_not_called()

    def test_native_preflight_accepts_existing_conda_environment_outside_repo(self):
        # Dependency/CUDA fixtures test environment selection, not actual GPU inference.
        prefix = str(Path(tempfile.gettempdir())/"existing-conda-envs"/"vllm")
        self.assertFalse(Path(prefix).resolve().is_relative_to(repository_path(".")))
        config = self.settings.read_config()
        torch = SimpleNamespace(
            __version__="fixture",version=SimpleNamespace(cuda="fixture"),
            cuda=SimpleNamespace(is_available=lambda:True,device_count=lambda:1,
                get_device_properties=lambda index:SimpleNamespace(
                    major=8,minor=0,name="FIXTURE GPU",total_memory=1024)))
        with patch.object(self.serve.platform,"system",return_value="Linux"), patch.object(
                self.serve.platform,"python_version",return_value="3.12.0"), patch.object(
                self.serve.sys,"prefix",prefix), patch.object(self.serve.sys,"version_info",(3,12,0)), patch.dict(
                os.environ,{"CONDA_PREFIX":prefix,"CONDA_DEFAULT_ENV":"vllm"}), patch.object(
                self.serve.packages,"version",side_effect=config["expected_versions"].__getitem__), patch.object(
                self.serve,"verify_checkpoint",return_value={"tokenizer_sha256":"a"*64,"template_sha256":"b"*64}), patch.object(
                self.serve,"package_freeze",return_value="fixture==1\n"), patch.dict(sys.modules,{"torch":torch}):
            manifest = self.serve.preflight(config)
        self.assertEqual("3.12.0",manifest["versions"]["python"])
        self.assertEqual(config["expected_versions"]["vllm"],manifest["versions"]["vllm"])
        self.assertNotIn("memory",manifest)
        self.assertEqual({"dtype","quantization","tensor_parallel_size","max_model_len","max_num_seqs",
                          "gpu_memory_utilization","reasoning_parser","language_model_only","generation_config",
                          "cuda_visible_devices"},set(manifest["settings"]))

    def test_free_memory_changes_the_plan_but_not_the_identity_of_a_limited_server(self):
        prefix = str(Path(tempfile.gettempdir())/"existing-conda-envs"/"vllm")
        config = self.settings.read_config(MUSE_SERVER)
        checkpoint = self.serve.read_checkpoint.__globals__["Checkpoint"]([514*10**6]*52, 28*10**8, 4, 2048, 2, 512)
        manifests = []
        for free in ([80]*4, [16, 80, 80, 80]):
            torch = SimpleNamespace(
                __version__="fixture", version=SimpleNamespace(cuda="fixture"),
                cuda=SimpleNamespace(
                    is_available=lambda: True, device_count=lambda: 4,
                    mem_get_info=lambda index, free=free: (free[index]*GB, 85*GB),
                    get_device_properties=lambda index: SimpleNamespace(
                        major=9, minor=0, name="FIXTURE GPU", total_memory=85*GB)))
            with patch.object(self.serve.platform, "system", return_value="Linux"), patch.object(
                    self.serve.sys, "prefix", prefix), patch.object(
                    self.serve.sys, "version_info", (3, 12, 0)), patch.dict(
                    os.environ, {"CONDA_PREFIX": prefix}), patch.object(
                    self.serve.packages, "version", side_effect=config["expected_versions"].__getitem__), patch.object(
                    self.serve, "verify_checkpoint", return_value={"tokenizer_sha256": "a"*64, "template_sha256": "b"*64}), patch.object(
                    self.serve, "read_checkpoint", return_value=checkpoint), patch.object(
                    self.serve, "package_freeze", return_value="fixture==1\n"), patch.dict(sys.modules, {"torch": torch}):
                manifests.append(self.serve.preflight(config))
        first, second = (manifest.pop("memory") for manifest in manifests)
        self.assertEqual(manifests[0], manifests[1])
        self.assertEqual([26, 26], first["layers"])
        self.assertLess(second["layers"][0], 26)
        for memory, free in ((first, 80), (second, 16)):
            # vLLM starts only if this share of each GPU is free besides CUDA's own memory.
            self.assertLessEqual(memory["gpu_memory_utilization"]*85, free - 3)

    def test_checkpoint_identity_sizes_and_template_changes_are_checked(self):
        base = repository_path("eval/results/inference_tests")
        base.mkdir(parents=True,exist_ok=True)
        with tempfile.TemporaryDirectory(dir=base) as folder:
            directory = Path(folder)
            # Minimal byte fixtures; these are not downloaded model artifacts.
            (directory/"weights.safetensors").write_bytes(b"fixture")
            (directory/"tokenizer.json").write_text('{"fixture":true}')
            (directory/"tokenizer_config.json").write_text('{"chat_template":"fixture"}')
            config = self.settings.read_config()
            config["model_dir"] = str(directory)
            manifest = {
                "schema_version":"itpeval_checkpoint_v1","model":config["model"],"revision":config["revision"],
                "files":{path.name:path.stat().st_size for path in directory.iterdir()},
                **self.settings.metadata_hashes(directory),
            }
            path = directory/".itpeval_download.json"
            path.write_text(json.dumps(manifest))
            self.settings.verify_checkpoint(config)
            (directory/"tokenizer_config.json").write_text('{"chat_template":"changed"}')
            with self.assertRaisesRegex(ValueError,"incomplete|modified"):
                self.settings.verify_checkpoint(config)


class ModelFolderTests(unittest.TestCase):
    def setUp(self):
        self.settings = load_script("settings")
        self.data = json.loads(repository_path(MUSE_SERVER).read_text(encoding="utf-8"))
        base = repository_path("eval/results/inference_tests")
        base.mkdir(parents=True, exist_ok=True)
        work = tempfile.TemporaryDirectory(dir=base)
        self.addCleanup(work.cleanup)
        self.config = Path(work.name)/"server.json"

    def write(self, **changes):
        self.config.write_text(json.dumps({**self.data, **changes}), encoding="utf-8")
        return self.config

    def test_only_an_absolute_model_folder_may_lie_outside_the_repository(self):
        folder = "/data/not_backed_up/yxu209/math-llm/Muse-Glimmer-1.5-30B-W8"
        with patch.dict(sys.modules, {"settings": self.settings, "memory_plan": load_script("memory_plan")}):
            command = load_script("serve").command(self.settings.read_config(MUSE_SERVER))
        self.assertEqual(str(Path(folder).resolve()), command[command.index("serve") + 1])
        for changes in ({"model_dir": "../math-llm/model"}, {"manifest": "/data/manifest.json"}, {"log": "/data/log"}):
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, "under ITPEval"):
                self.settings.read_config(self.write(**changes))

    def test_download_writes_the_record_for_a_model_outside_the_repository(self):
        def snapshot_download(*, repo_id, revision, local_dir):
            self.assertEqual((self.data["model"], self.data["revision"]), (repo_id, revision))
            for name in ("model.safetensors", "tokenizer.json", "tokenizer_config.json"):
                (Path(local_dir)/name).write_text("{}")

        hub = SimpleNamespace(snapshot_download=snapshot_download, HfApi=lambda: SimpleNamespace(
            model_info=lambda model, revision: SimpleNamespace(sha=revision)))
        with tempfile.TemporaryDirectory() as outside:
            path = self.write(model_dir=str(Path(outside)/"model"))
            with self.assertRaisesRegex(ValueError, "download_model.py with the same --config"):
                self.settings.verify_checkpoint(self.settings.read_config(path))
            with patch.object(self.settings, "cache_environment", return_value={}), patch.dict(
                    sys.modules, {"settings": self.settings, "huggingface_hub": hub}), patch.object(
                    sys, "argv", ["download_model.py", "--config", str(path)]), redirect_stdout(StringIO()):
                load_script("download_model").main()
            record = self.settings.verify_checkpoint(self.settings.read_config(path))
        self.assertEqual({"model.safetensors", "tokenizer.json", "tokenizer_config.json"}, set(record["files"]))


class MemoryPlanTests(unittest.TestCase):
    def setUp(self):
        self.plan = load_script("memory_plan")
        # The sizes of Muse Glimmer 1.5 30B W8
        self.model = self.plan.Checkpoint([514_166_016]*52, 2_794_728_664, 4, 2048, 2, 512)

    def make(self, free, limits, *, tensor_parallel=2, stages=2, requests=16):
        result = self.plan.plan_memory(
            self.model, free=[size*GB for size in free], limits=[size*GB for size in limits],
            tensor_parallel=tensor_parallel, stages=stages, tokens=98304, requests=requests)
        self.assertEqual(52, sum(result["layers"]))
        for gpu, available, limit in zip(result["gpus"], free, limits):
            budget = min(limit*GB, (available - 1)*GB)
            self.assertEqual(budget - 2*GB, gpu["pytorch_bytes"])
            self.assertLessEqual(gpu["weight_bytes"] + gpu["kv_cache_bytes"] + 4*GB, gpu["pytorch_bytes"])
            self.assertLessEqual(gpu["kv_cache_bytes"], result["kv_cache_bytes"])
        return result

    def test_equal_gpus_share_weights_and_kv_cache_equally(self):
        for limit, requests in ((30, 24), (32, 28), (35, 32)):
            result = self.make([80]*4, [limit]*4)
            self.assertEqual([26, 26], result["layers"])
            self.assertEqual(requests, result["full_length_requests"])
            self.assertEqual(1, len({(gpu["weight_bytes"], gpu["kv_cache_bytes"]) for gpu in result["gpus"]}))
        text = self.plan.describe(result, 98304)
        self.assertIn("GPU 3 may use 35.0 GB (80.0 GB are free): weights 8.1 GB, KV cache 20.9 GB", text)

    def test_free_memory_counts_where_it_is_below_the_limit(self):
        result = self.make([30, 60, 60, 60], [35]*4)
        self.assertEqual([26, 26], result["layers"])  # Enough for all requests, so the stages stay even.
        self.assertLess(result["kv_cache_bytes"], self.make([60]*4, [35]*4)["kv_cache_bytes"])

    def test_layers_move_away_from_a_gpu_that_other_programs_use(self):
        for stages, tensor_parallel in ((2, 2), (4, 1)):
            result = self.make([80, 80, 80, 14], [32]*4, stages=stages, tensor_parallel=tensor_parallel)
            self.assertLess(result["layers"][-1], min(result["layers"][:-1]))
            self.assertGreaterEqual(result["full_length_requests"], 1)

    def test_one_stage_and_too_little_memory(self):
        self.assertEqual([52], self.make([80]*4, [32]*4, tensor_parallel=4, stages=1)["layers"])
        with self.assertRaisesRegex(ValueError, r"9\.0, 9\.0, 9\.0, 9\.0 GB.*--gpu-memory-limit-gb"):
            self.make([10]*4, [32]*4)

    def test_sizes_come_from_the_headers_of_the_weight_files(self):
        base = repository_path("eval/results/inference_tests")
        base.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=base) as folder:
            directory = Path(folder)
            text = {"num_hidden_layers": 4, "num_key_value_heads": 2, "head_dim": 128, "sliding_window": 2048,
                    "layer_types": ["sliding_attention", "full_attention"]*2}
            sizes = {"model.language_model.layers.0.mlp.up_proj.weight_packed": 40,
                     "model.language_model.layers.3.self_attn.o_proj.weight_scale": 8,
                     "model.language_model.embed_tokens.weight_packed": 100, "lm_head.weight_packed": 50,
                     "model.vision_tower.layers.0.attn.proj.weight": 1000}
            for number, (name, size) in enumerate(sizes.items()):
                header = json.dumps({"__metadata__": {"format": "pt"},
                                     name: {"dtype": "I32", "shape": [size//4], "data_offsets": [0, size]}}).encode()
                (directory/f"model-{number}.safetensors").write_bytes(
                    len(header).to_bytes(8, "little") + header + bytes(size))
            (directory/"config.json").write_text(json.dumps({"text_config": text}))
            self.assertEqual(([40, 0, 0, 8], 150, 2, 2048, 2, 512), tuple(self.plan.read_checkpoint(directory)))
            for kinds in (["linear_attention", "full_attention"]*2, ["full_attention", "sliding_attention"]*2):
                (directory/"config.json").write_text(json.dumps({"text_config": {**text, "layer_types": kinds}}))
                with self.assertRaisesRegex(ValueError, "gpu_memory_limit_gb supports"):
                    self.plan.read_checkpoint(directory)


class LimitedWorkerTests(unittest.TestCase):
    """vLLM and PyTorch are stand-ins here. They show what the worker asks for, not that a GPU can do it."""

    def load(self, **modules):
        torch = SimpleNamespace(cuda=SimpleNamespace(mem_get_info=Mock(return_value=(70*GB, 85*GB)),
                                                     set_per_process_memory_fraction=Mock()))
        logger = SimpleNamespace(init_logger=lambda name: Mock())
        fakes = {"torch": torch, "vllm": ModuleType("vllm"), "vllm.logger": logger,
                 "vllm.model_executor": ModuleType("vllm.model_executor"),
                 "vllm.model_executor.models": ModuleType("vllm.model_executor.models"), **modules}
        limits = {"ITPEVAL_PYTORCH_BYTES": f"{30*GB},{30*GB},{17*GB},{30*GB}"}
        for patcher in (patch.dict(sys.modules, fakes), patch.dict(os.environ, limits)):
            patcher.start()
            self.addCleanup(patcher.stop)
        return load_script("worker/itpeval_worker"), torch.cuda.set_per_process_memory_fraction

    def test_worker_gets_the_limit_of_its_own_gpu(self):
        worker, limit = self.load()
        worker.LimitedWorker.init_worker_extension(SimpleNamespace(local_rank=2, device="cuda:2"))
        limit.assert_called_once_with(17/85, "cuda:2")

    def test_embedding_is_built_with_the_quantization_of_the_checkpoint(self):
        class MuseGlimmerModel:
            def __init__(self, *, vllm_config, prefix=""):
                self.config = SimpleNamespace(vocab_size=202048, hidden_size=6656)
                self.embed_tokens, self.layers = "unquantized", prefix + ".layers"

        module = SimpleNamespace(MuseGlimmerModel=MuseGlimmerModel, VocabParallelEmbedding=Mock())
        worker, _ = self.load(**{"vllm.model_executor.models.muse_glimmer": module})
        worker.LimitedWorker.init_worker_extension(SimpleNamespace(local_rank=0, device="cuda:0"))
        model = MuseGlimmerModel(vllm_config=SimpleNamespace(quant_config="W8"), prefix="model")
        module.VocabParallelEmbedding.assert_called_once_with(
            202048, 6656, quant_config="W8", prefix="model.embed_tokens")
        self.assertIs(module.VocabParallelEmbedding.return_value, model.embed_tokens)
        self.assertEqual("model.layers", model.layers)


BASH = (str(Path("C:/Program Files/Git/bin/bash.exe"))
        if os.name=="nt" and Path("C:/Program Files/Git/bin/bash.exe").is_file()
        else shutil.which("bash") if os.name!="nt" else None)


@unittest.skipUnless(BASH,"Bash is required for launcher routing tests")
class LauncherTests(unittest.TestCase):
    def setUp(self):
        base = repository_path("eval/results/inference_tests")
        base.mkdir(parents=True,exist_ok=True)
        self.temp = tempfile.TemporaryDirectory(prefix="conda-launcher-",dir=base)
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        scripts = self.root/"server"
        scripts.mkdir()
        for name in ("launch_qwen.sh","launch_muse_glimmer.sh"):
            (scripts/name).write_bytes(repository_path("vllm/"+name).read_bytes())
        self.launcher = scripts/"launch_qwen.sh"
        # Avoid creating real server caches; the fake interpreter only prints its arguments.
        (scripts/"env_vars.sh").write_bytes(b":\n")
        self.prefix = self.root/"existing conda envs"/"vllm"
        self.python = self.prefix/"bin"/"python"
        self.python.parent.mkdir(parents=True)
        self.env = os.environ.copy()

    @staticmethod
    def shell_path(path):
        value = path.resolve().as_posix()
        return "/"+value[0].lower()+value[2:] if os.name=="nt" else value

    def run_launcher(self,*args):
        return subprocess.run([BASH,self.shell_path(self.launcher),*args],env=self.env,
                              capture_output=True,text=True,timeout=15)

    def test_launcher_uses_active_prefix_with_spaces_and_preserves_arguments(self):
        self.python.write_bytes(b'#!/usr/bin/env bash\nprintf "%s\\n" "ACTIVE_CONDA_PYTHON" "$@"\n')
        self.python.chmod(0o755)
        self.env["CONDA_PREFIX"] = self.shell_path(self.prefix)
        syntax = subprocess.run([BASH,"-n",self.shell_path(self.launcher)],
                                capture_output=True,text=True,timeout=15)
        self.assertEqual(0,syntax.returncode,syntax.stderr)
        result = self.run_launcher("--preflight","--config","server config.json")
        self.assertEqual(0,result.returncode,result.stderr)
        lines = result.stdout.splitlines()
        self.assertEqual("ACTIVE_CONDA_PYTHON",lines[0])
        self.assertTrue(lines[1].endswith("/server/serve.py"))
        self.assertEqual(["--preflight","--config","server config.json"],lines[2:])

    def test_muse_glimmer_launcher_selects_its_server_and_passes_the_memory_limit(self):
        self.python.write_bytes(b'#!/usr/bin/env bash\nprintf "%s\\n" "$@"\n')
        self.python.chmod(0o755)
        self.env["CONDA_PREFIX"] = self.shell_path(self.prefix)
        self.launcher = self.launcher.with_name("launch_muse_glimmer.sh")
        result = self.run_launcher("--gpu-memory-limit-gb","35","30","30","35")
        self.assertEqual(0,result.returncode,result.stderr)
        self.assertEqual(["--config",MUSE_SERVER,"--gpu-memory-limit-gb","35","30","30","35"],
                         result.stdout.splitlines()[1:])

    def test_launcher_requests_activation_if_no_environment_is_active(self):
        self.env.pop("CONDA_PREFIX",None)
        result = self.run_launcher("--preflight")
        self.assertNotEqual(0,result.returncode)
        self.assertIn("conda activate vllm",result.stderr)
        self.assertEqual("",result.stdout)

    def test_launcher_rejects_missing_python_in_the_active_environment(self):
        self.env["CONDA_PREFIX"] = self.shell_path(self.prefix)
        result = self.run_launcher("--preflight")
        self.assertNotEqual(0,result.returncode)
        self.assertIn("Missing Python interpreter in the active conda environment",result.stderr)
        self.assertEqual("",result.stdout)


if __name__ == "__main__":
    unittest.main()

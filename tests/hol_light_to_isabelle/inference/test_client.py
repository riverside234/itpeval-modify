import asyncio
from dataclasses import replace
import json
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from eval.pipeline.inference.client import (
    InferenceError, async_api_generator, generate_text, response_content_only, server_preflight,
)
from eval.pipeline.inference.config import (
    InferenceConfig, QWEN_MODEL, QWEN_REVISION, resolve_config, repository_path,
)
from inference.fixtures import fake_vllm


class ClientTests(unittest.TestCase):
    def setUp(self):
        base = repository_path("eval/results/inference_tests")
        base.mkdir(parents=True,exist_ok=True)
        self.directory = tempfile.TemporaryDirectory(dir=base)
        self.addCleanup(self.directory.cleanup)
        self.path = Path(self.directory.name)

    def api(self,response):
        client = Mock()
        client.responses.create.return_value = response
        manager = Mock()
        manager.__enter__ = Mock(return_value=client)
        manager.__exit__ = Mock(return_value=False)
        factory = Mock(return_value=manager)
        return client,factory

    def test_default_api_request_and_metadata_contract(self):
        response = SimpleNamespace(
            output_text="VISIBLE", status="completed",id="api-response",model="gpt-6.1-terra",
            usage={"input_tokens":10,"output_tokens":12,"total_tokens":22,
                   "input_tokens_details":{"cached_tokens":6,"cache_write_tokens":3},
                   "output_tokens_details":{"reasoning_tokens":8}})
        client,factory = self.api(response)
        with patch.dict("sys.modules",{"openai":SimpleNamespace(OpenAI=factory)}), patch.dict(
                os.environ,{"OPENAI_API_KEY":"test-key"}):
            result = generate_text(system_prompt="SYSTEM",user_prompt="USER",config=InferenceConfig())
        self.assertEqual("VISIBLE",result)
        self.assertEqual({"input_tokens":10,"output_tokens":12,"total_tokens":22,"reasoning_tokens":8,
                          "cached_tokens":6,"cache_write_tokens":3},result.metadata["usage"])
        factory.assert_called_once_with(api_key="test-key")
        self.assertEqual({"effort":"medium"},client.responses.create.call_args.kwargs["reasoning"])
        self.assertEqual("gpt-6.1-terra",client.responses.create.call_args.kwargs["model"])
        self.assertEqual("input_text",client.responses.create.call_args.kwargs["input"][0]["content"][0]["type"])
        self.assertEqual({
            "provider":"openai","model":"gpt-6.1-terra","reasoning_effort":"medium",
            "max_output_tokens":16000,"stored_output":"content_only"},InferenceConfig().to_metadata())

    def test_api_errors_do_not_echo_keys_or_raw_provider_bodies(self):
        client,factory = self.api(None)
        client.responses.create.side_effect = RuntimeError("SECRET_KEY_AND_RAW_PROVIDER_BODY")
        with patch.dict("sys.modules",{"openai":SimpleNamespace(OpenAI=factory)}), patch.dict(
                os.environ,{"OPENAI_API_KEY":"test-key"}):
            with self.assertRaises(InferenceError) as failure:
                generate_text(system_prompt="s",user_prompt="u",config=InferenceConfig())
        self.assertNotIn("SECRET_KEY",str(failure.exception))
        self.assertEqual("RuntimeError",failure.exception.metadata["error_type"])

    def test_api_context_limit_is_classified_without_echoing_provider_body(self):
        client, factory = self.api(None)
        error = RuntimeError("PROVIDER_BODY")
        error.code = "context_length_exceeded"
        error.status_code = 400
        client.responses.create.side_effect = error
        with patch.dict("sys.modules", {"openai": SimpleNamespace(OpenAI=factory)}), patch.dict(
                os.environ, {"OPENAI_API_KEY": "test-key"}):
            with self.assertRaisesRegex(InferenceError, "context limit") as failure:
                generate_text(system_prompt="s", user_prompt="u", config=InferenceConfig())
        self.assertEqual("prompt_context_overflow", failure.exception.metadata["failure_category"])
        self.assertNotIn("PROVIDER_BODY", str(failure.exception))

    def test_api_incomplete_response_cannot_be_saved_as_success(self):
        response = {"status":"incomplete","output_text":"partial proof","usage":{"output_tokens":128}}
        client,factory = self.api(response)
        with patch.dict("sys.modules",{"openai":SimpleNamespace(OpenAI=factory)}), patch.dict(
                os.environ,{"OPENAI_API_KEY":"test-key"}):
            with self.assertRaises(InferenceError) as failure:
                generate_text(system_prompt="s",user_prompt="u",config=InferenceConfig())
        self.assertEqual("incomplete",failure.exception.metadata["finish_reason"])
        self.assertNotIn("partial proof",str(failure.exception))

    def ask_claude(self, answer, *, version="2.25.0", streaming=False):
        """Send one request through the sync and one through the async client of a fake SDK."""
        self.calls = calls = []

        class Stream:
            def __enter__(self):
                if isinstance(answer, Exception):
                    raise answer
                return SimpleNamespace(get_final_message=lambda: answer)

            def __exit__(self, *error):
                pass

            async def __aenter__(self):
                async def message():
                    return answer
                self.__enter__()
                return SimpleNamespace(get_final_message=message)

            async def __aexit__(self, *error):
                pass

        class Client:
            def __init__(self, **options):
                self.options = options
                self.messages = SimpleNamespace(stream=lambda **request: calls.append((options, request)) or Stream())

            def __enter__(self):
                return self

            def __exit__(self, *error):
                pass

            async def __aenter__(self):
                return self

            async def __aexit__(self, *error):
                pass

        async def ask(config):
            async with async_api_generator(config) as generate:
                return await generate(system_prompt="RULES", user_prompt="THEOREM")

        config = resolve_config("eval/configs/inference/claude_sonnet_5_5.example.json")
        sdk = SimpleNamespace(Anthropic=Client, AsyncAnthropic=Client, __version__=version)
        results = []
        with patch.dict("sys.modules", {"anthropic": sdk}), patch.dict(
                os.environ, {"ANTHROPIC_API_KEY": "claude-key", "OPENAI_API_KEY": "other-key"}):
            for call in (lambda: generate_text(system_prompt="RULES", user_prompt="THEOREM", config=config),
                         lambda: asyncio.run(ask(config))):
                try:
                    results.append(call())
                except InferenceError as exc:
                    results.append(exc)
        self.assertEqual(str(results[0]), str(results[1]))
        self.assertEqual(getattr(results[0], "metadata"), getattr(results[1], "metadata"))
        return results[0]

    def test_claude_request_uses_adaptive_thinking_at_high_effort_and_counts_cached_input(self):
        result = self.ask_claude(SimpleNamespace(
            id="msg", model="claude-sonnet-5-5", stop_reason="end_turn",
            content=[SimpleNamespace(type="thinking", thinking="HIDDEN"), SimpleNamespace(type="text", text="by "),
                     SimpleNamespace(type="text", text="simp")],
            usage=SimpleNamespace(input_tokens=5, cache_read_input_tokens=70, cache_creation_input_tokens=None,
                                  output_tokens=9)))
        self.assertEqual("by simp", result)
        self.assertEqual({"input_tokens": 75, "output_tokens": 9, "total_tokens": 84, "cached_tokens": 70,
                          "cache_write_tokens": 0}, result.metadata["usage"])
        self.assertNotIn("HIDDEN", str(result.metadata))
        self.assertEqual(2, len(self.calls))
        for options, request in self.calls:
            self.assertEqual({"api_key": "claude-key"}, options)
            self.assertEqual({
                "model": "claude-sonnet-5-5", "max_tokens": 64000,
                "thinking": {"type": "adaptive"}, "output_config": {"effort": "medium"},
                "system": [{"type": "text", "text": "RULES", "cache_control": {"type": "ephemeral"}}],
                "messages": [{"role": "user", "content": "THEOREM"}]}, request)

    def test_claude_failures_are_explained_and_never_saved_as_answers(self):
        partial = [{"type": "text", "text": "partial proof"}]
        for reason, details, message in (
                ("max_tokens", None, "limit of 64000 output tokens"),
                ("refusal", {"category": "general_harms", "explanation": "PRIVATE"}, r"declined .*general_harms"),
                ("refusal", None, "category not given"),
                ("model_context_window_exceeded", None, "did not complete"),
                ("end_turn", None, "nonempty final text")):
            with self.subTest(reason=reason):
                error = self.ask_claude({"stop_reason": reason, "stop_details": details, "usage": {"output_tokens": 3},
                                         "content": [] if reason == "end_turn" else partial})
                self.assertIsInstance(error, InferenceError)
                self.assertRegex(str(error), message)
                self.assertNotRegex(str(error) + str(error.metadata), "partial|PRIVATE")
                self.assertEqual((reason, 3), (error.metadata["finish_reason"], error.metadata["usage"]["output_tokens"]))

        overloaded = RuntimeError("PRIVATE_PROVIDER_BODY")
        overloaded.status_code, overloaded.type = 200, "overloaded_error"
        error = self.ask_claude(overloaded)
        self.assertEqual("API request failed during the answer: overloaded_error", str(error))
        self.assertNotIn("status_code", error.metadata)
        overloaded.status_code = 529
        self.assertEqual(529, self.ask_claude(overloaded).metadata["status_code"])

        self.assertRegex(str(self.ask_claude(None, version="0.77.1")), "0.77.1 is too old .*pip install -U anthropic")
        self.assertFalse(self.calls)

    def test_claude_profile_needs_its_own_key_and_accepts_only_its_own_options(self):
        config = resolve_config("eval/configs/inference/claude_sonnet_5_5.example.json")
        self.assertEqual({"provider": "anthropic", "model": "claude-sonnet-5-5", "reasoning_effort": "medium",
                          "max_output_tokens": 64000, "stored_output": "content_only"}, config.to_metadata())
        with patch.dict("sys.modules", {"anthropic": SimpleNamespace(Anthropic=Mock(), __version__="1.0.0")}), patch.dict(
                os.environ, {"OPENAI_API_KEY": "other-key"}, clear=True):
            with self.assertRaisesRegex(InferenceError, "ANTHROPIC_API_KEY"):
                generate_text(system_prompt="s", user_prompt="u", config=config)
        for options in ({"temperature": 0.0}, {"base_url": "https://example.test/v1"}, {"reasoning_effort": "none"}):
            with self.subTest(options=options), self.assertRaisesRegex(ValueError, "Claude profile"):
                InferenceConfig(model="claude-sonnet-5-5", **options)

    def test_response_extractor_ignores_reasoning_items(self):
        response = {"output":[{"type":"reasoning","text":"HIDDEN"},
                              {"type":"message","content":[{"type":"output_text","text":"FINAL"}]}]}
        self.assertEqual("FINAL",response_content_only(response))

    def test_vllm_needs_no_openai_key_and_uses_chat_template_settings(self):
        with fake_vllm(self.path) as state, patch.dict(os.environ,{},clear=True):
            config = resolve_config(state["profile_path"])
            result = generate_text(system_prompt="SYSTEM",user_prompt="USER",config=config)
            self.assertIn("### Step",result)
            self.assertNotIn("HIDDEN",result)
            self.assertEqual("stop",result.metadata["finish_reason"])
            request = next(payload for url,payload in state["calls"] if url.endswith("/chat/completions"))
            self.assertEqual(QWEN_MODEL,request["model"])
            self.assertEqual({"enable_thinking":True,"reasoning_effort":"medium"},request["chat_template_kwargs"])
            self.assertEqual(128,request["max_tokens"])
            self.assertNotIn("reasoning",request)
            self.assertEqual("SYSTEM",request["messages"][0]["content"])
            self.assertNotIn("HIDDEN_REASONING_MARKER",json.dumps(result.metadata))

    def test_muse_glimmer_gets_only_the_thinking_level_that_its_template_knows(self):
        with fake_vllm(self.path) as state:
            name = "GuilhermeCBR/Muse-Glimmer-1.5-30B-W8"
            state["model"] = state["manifest"]["model"] = name
            profile = {**state["profile"],"model":name}
            del profile["reasoning_effort"]
            state["profile_path"].write_text(json.dumps(profile),encoding="utf-8")
            state["manifest_path"].write_text(json.dumps(state["manifest"]),encoding="utf-8")
            with self.assertRaisesRegex(ValueError,"muse_glimmer reasoning parser"):
                resolve_config(state["profile_path"])
            state["manifest"]["settings"]["reasoning_parser"] = "muse_glimmer"
            state["manifest_path"].write_text(json.dumps(state["manifest"]),encoding="utf-8")
            config = resolve_config(state["profile_path"])
            generate_text(system_prompt="s",user_prompt="u",config=config)
            self.assertEqual([{"reasoning_effort":"xhigh"}]*2,
                             [payload["chat_template_kwargs"] for _,payload in state["calls"]])
            self.assertEqual("high",resolve_config(config,reasoning_effort="high",dry_run=True).reasoning_effort)
            for options in ({"reasoning_effort":"minimal"},{"enable_thinking":False,"reasoning_effort":None}):
                with self.subTest(options=options),self.assertRaises(ValueError):
                    replace(config,**options)

    def test_vllm_rejects_truncated_unfinished_or_empty_outputs(self):
        cases = [("length","partial"),("stop","<think>unfinished"),("stop",""),
                 ("stop","</think>unmatched"),("stop","<think>thought only</think>")]
        with fake_vllm(self.path) as state:
            config = resolve_config(state["profile_path"])
            for reason,content in cases:
                with self.subTest(reason=reason,content=content):
                    state.update(finish_reason=reason,content=content)
                    with self.assertRaises(InferenceError):
                        generate_text(system_prompt="s",user_prompt="u",config=config)

    def test_complete_thinking_block_is_removed_from_visible_output(self):
        with fake_vllm(self.path) as state:
            state["content"] = "<think>PRIVATE</think>FINAL"
            result = generate_text(system_prompt="s",user_prompt="u",config=resolve_config(state["profile_path"]))
            self.assertEqual("FINAL",result)

    def test_overflow_is_rejected_without_truncation_or_generation(self):
        with fake_vllm(self.path) as state:
            state["token_count"] = 65500
            with self.assertRaisesRegex(InferenceError,"exceeds") as failure:
                generate_text(system_prompt="s",user_prompt="u",config=resolve_config(state["profile_path"]))
            self.assertEqual(65500,failure.exception.metadata["token_budget"]["prompt_tokens"])
            self.assertEqual("prompt_context_overflow", failure.exception.metadata["failure_category"])
            self.assertFalse([url for url,_ in state["calls"] if url.endswith("/chat/completions")])

    def test_wrong_server_model_or_version_is_rejected(self):
        with fake_vllm(self.path) as state:
            config = resolve_config(state["profile_path"])
            state["model"] = "wrong"
            with self.assertRaisesRegex(InferenceError,"alias"):
                server_preflight(config)
            state["model"] = QWEN_MODEL
            state["version"] = "unexpected"
            with self.assertRaisesRegex(InferenceError,"version"):
                server_preflight(config)

    def test_server_http_error_does_not_persist_raw_body(self):
        with fake_vllm(self.path) as state:
            state["http_error"] = True
            with self.assertRaises(InferenceError) as failure:
                generate_text(system_prompt="s",user_prompt="u",config=resolve_config(state["profile_path"]))
            self.assertNotIn("DO_NOT_PERSIST",str(failure.exception))

    def test_profile_defaults_cli_overrides_and_invalid_settings(self):
        qwen = resolve_config("eval/configs/inference/qwen_vllm.example.json",dry_run=True)
        self.assertEqual("medium",qwen.reasoning_effort)
        self.assertEqual(QWEN_MODEL,qwen.model)
        for profile in (None, "eval/configs/inference/api.example.json"):
            config = resolve_config(profile,dry_run=True)
            self.assertEqual(("gpt-6.1-terra","medium"),(config.model,config.reasoning_effort))
        # Explicitly pinned older models remain usable for controlled comparisons.
        pinned = self.path / "pinned-api.json"
        pinned.write_text('{"model":"gpt-5.6-terra"}',encoding="utf-8")
        self.assertEqual("gpt-5.6-terra",resolve_config(pinned,dry_run=True).model)
        self.assertEqual("gpt-6.1-terra",resolve_config(
            pinned,model="gpt-6.1-terra",dry_run=True).model)
        changed = resolve_config(qwen,reasoning_effort="low",max_output_tokens=77,dry_run=True)
        self.assertEqual(("low",77),(changed.reasoning_effort,changed.max_output_tokens))
        self.assertEqual("high",resolve_config("eval/configs/inference/api.example.json",reasoning_effort="high",dry_run=True).reasoning_effort)
        for options in ({"reasoning_effort":"high"},{"max_output_tokens":0},{"temperature":float("nan")}):
            with self.subTest(options=options),self.assertRaises(ValueError):
                replace(qwen,**options)
        path = self.path/"bad.json"
        path.write_text('{"api_key":"MUST_NOT_STORE_A_KEY"}',encoding="utf-8")
        with self.assertRaisesRegex(ValueError,"unknown"):
            resolve_config(path)

    def test_mixed_backend_default_outputs_are_separate(self):
        from eval.pipeline.inference.config import output_path_for_profile
        api = InferenceConfig()
        qwen = resolve_config("eval/configs/inference/qwen_vllm.example.json",dry_run=True)
        path = "eval/results/stage/results.jsonl"
        api_draft = [{"draft_model":{"provider":"openai"}}]
        qwen_draft = [{"draft_model":{"provider":"vllm"}}]
        self.assertEqual(Path(path),Path(output_path_for_profile(None,path,api,draft_records=api_draft)))
        self.assertIn("qwen_draft_api_sketch",str(output_path_for_profile(None,path,api,draft_records=qwen_draft)))
        self.assertIn("api_draft_qwen_sketch",str(output_path_for_profile(None,path,qwen,draft_records=api_draft)))
        self.assertIn("qwen_vllm",str(output_path_for_profile(None,path,qwen,draft_records=qwen_draft)))
        claude = InferenceConfig(model="claude-sonnet-5-5")
        for drafts, folder in ((None,"claude"),([{"draft_model":{"provider":"anthropic"}}],"claude"),
                               (api_draft,"mixed_drafts_claude_sketch")):
            self.assertEqual(folder,Path(output_path_for_profile(None,path,claude,draft_records=drafts)).parent.name)

    def test_loopback_inference_bypasses_environment_proxy(self):
        with fake_vllm(self.path) as state, patch.dict(
                os.environ,{"HTTP_PROXY":"http://127.0.0.1:1","NO_PROXY":""}):
            result = generate_text(system_prompt="s",user_prompt="u",config=resolve_config(state["profile_path"]))
            self.assertTrue(str(result))

    def test_missing_or_changed_manifest_is_an_explicit_failure(self):
        config = resolve_config("eval/configs/inference/qwen_vllm.example.json",dry_run=True)
        with self.assertRaisesRegex(InferenceError,"manifest"):
            server_preflight(config)
        with fake_vllm(self.path) as state:
            data = state["manifest"]
            data["model_revision"] = "b"*40
            state["manifest_path"].write_text(json.dumps(data),encoding="utf-8")
            with self.assertRaisesRegex(ValueError,"checkpoint"):
                resolve_config(state["profile_path"])


if __name__ == "__main__":
    unittest.main()

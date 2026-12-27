"""Final-content-only clients for OpenAI Responses, Claude Messages and local Chat Completions."""

from __future__ import annotations

from contextlib import asynccontextmanager
import json
import os
import re
import time
from typing import Any
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener, urlopen
from urllib.parse import urlsplit

from .config import InferenceConfig

CLAUDE_SDK = (0, 78)  # The first release of the anthropic package with adaptive thinking.


class InferenceError(ValueError):
    def __init__(self, message: str, *, metadata: dict | None = None):
        super().__init__(message)
        self.metadata = metadata or {}


class GeneratedText(str):
    """A string for legacy callers, carrying safe generation statistics."""
    def __new__(cls, value: str, metadata: dict):
        result = super().__new__(cls,value)
        result.metadata = metadata
        return result


def _field(value: Any, name: str, default=None):
    return value.get(name,default) if isinstance(value,dict) else getattr(value,name,default)


def response_content_only(response: Any) -> str:
    content = _field(response,"output_text")
    if isinstance(content,str) and content:
        return content.strip()
    texts = []
    for item in _field(response,"output",[]) or []:
        if _field(item,"type") == "message":
            texts.extend(_field(part,"text","") for part in _field(item,"content",[]) or []
                         if _field(part,"type") == "output_text" and _field(part,"text"))
    return "\n".join(texts).strip()


def visible_text(content: Any) -> str:
    if not isinstance(content,str):
        raise InferenceError("response did not contain final text")
    # Do not let an unfinished thinking block become a Draft or Sketch.
    remaining = content
    while match := re.search(r"<think\b[^>]*>",remaining,re.I):
        end = re.search(r"</think\s*>",remaining[match.end():],re.I)
        if end is None:
            raise InferenceError("response contains unfinished thinking")
        close = match.end()+end.end()
        inner = remaining[match.end():match.end()+end.start()]
        if re.search(r"<think\b",inner,re.I):
            raise InferenceError("response contains nested thinking markers")
        remaining = remaining[:match.start()]+remaining[close:]
    if re.search(r"</?think\b",remaining,re.I):
        raise InferenceError("response contains unmatched thinking markers")
    if not remaining.strip():
        raise InferenceError("response did not contain nonempty final text")
    return remaining.strip()


def _usage(response: Any) -> dict:
    source = _field(response,"usage") or {}
    result = {}
    for name in ("input_tokens","output_tokens","prompt_tokens","completion_tokens","total_tokens"):
        value = _field(source,name)
        if isinstance(value,int) and not isinstance(value,bool):
            result[name] = value
    for detail in ("output_tokens_details","completion_tokens_details"):
        reasoning = _field(_field(source,detail) or {},"reasoning_tokens")
        if isinstance(reasoning,int) and not isinstance(reasoning,bool):
            result["reasoning_tokens"] = reasoning
    details = _field(source,"input_tokens_details") or _field(source,"prompt_tokens_details") or {}
    for name in ("cached_tokens","cache_write_tokens"):
        value = _field(details,name)
        if isinstance(value,int) and not isinstance(value,bool):
            result[name] = value
    return result


def _request(config: InferenceConfig, url: str, payload: dict | None = None, *,
             deadline: float | None = None) -> dict:
    key = os.environ.get(config.api_key_env,"EMPTY") if config.api_key_env else "EMPTY"
    request = Request(url, headers={"Content-Type":"application/json","Authorization":"Bearer "+key},
                      data=json.dumps(payload,ensure_ascii=False).encode("utf-8") if payload is not None else None)
    timeout = config.timeout_s or 3600
    if deadline is not None:
        timeout = min(timeout, deadline - time.monotonic())
        if timeout <= 0:
            raise InferenceError("vLLM request deadline exceeded")
    try:
        # A local model endpoint must not be routed through HTTP_PROXY.
        open_request = (build_opener(ProxyHandler({})).open
                        if urlsplit(url).hostname in {"localhost","127.0.0.1","::1"} else urlopen)
        with open_request(request,timeout=timeout) as response:
            result = json.load(response)
    except HTTPError as exc:
        # Never persist error bodies that may echo prompts or model reasoning.
        status = exc.code
        exc.close()
        raise InferenceError(f"vLLM HTTP {status} at {request.selector.split('?')[0]}") from exc
    except (URLError,TimeoutError,OSError) as exc:
        raise InferenceError("vLLM server is unavailable or timed out") from exc
    except (ValueError,UnicodeError) as exc:
        raise InferenceError("vLLM returned invalid JSON") from exc
    if not isinstance(result,dict):
        raise InferenceError("vLLM returned a non-object response")
    return result


def server_preflight(config: InferenceConfig, *, deadline: float | None = None) -> dict:
    if config.backend != "vllm":
        raise ValueError("server_preflight requires vllm")
    if config.server_info is None:
        raise InferenceError("missing server manifest; start the vLLM server first (see vllm/README.md)")
    budget = {} if deadline is None else {"deadline": deadline}
    models = _request(config,config.base_url.rstrip("/")+"/models", **budget).get("data",[])
    matching = [model for model in models if model.get("id") == config.model]
    if len(matching) != 1:
        raise InferenceError("vLLM does not serve the requested model alias")
    model = matching[0]
    if model.get("root") != config.server_info["model_path"]:
        raise InferenceError("vLLM model root does not match the pinned server manifest")
    base = config.base_url.rstrip("/").removesuffix("/v1")
    version = _request(config,base+"/version", **budget).get("version")
    if version != config.server_info["versions"].get("vllm"):
        raise InferenceError("vLLM runtime version does not match the server manifest")
    return {"model":config.model,"vllm_version":version}


def token_budget(config: InferenceConfig, messages: list[dict], *, deadline: float | None = None) -> dict:
    base = config.base_url.rstrip("/").removesuffix("/v1")
    options = {} if deadline is None else {"deadline": deadline}
    response = _request(config,base+"/tokenize",{
        "model":config.model,"messages":messages,"add_generation_prompt":True,
        "chat_template_kwargs":config.template_kwargs(),
    }, **options)
    count = response.get("count")
    limit = config.server_info["settings"].get("max_model_len")
    actual_limit = response.get("max_model_len",limit)
    if not isinstance(count,int) or isinstance(count,bool) or count < 1:
        raise InferenceError("vLLM tokenizer did not return a valid token count")
    if not isinstance(limit,int) or limit < 1 or (actual_limit is not None and actual_limit != limit):
        raise InferenceError("vLLM context limit does not match the server manifest")
    metadata = {"prompt_tokens":count,"max_output_tokens":config.max_output_tokens,"context_limit":limit}
    if count+config.max_output_tokens > limit:
        raise InferenceError("prompt plus output budget exceeds the configured context limit",
                             metadata={"token_budget":metadata,"failure_category":"prompt_context_overflow"})
    return metadata


def _api_options(config):
    env_name = config.api_key_env or ("ANTHROPIC_API_KEY" if config.provider == "anthropic" else "OPENAI_API_KEY")
    key = os.environ.get(env_name)
    if not key:
        raise InferenceError("missing API key environment variable: " + env_name)
    options = {"api_key": key}
    if config.base_url is not None:
        options["base_url"] = config.base_url
    if config.timeout_s is not None:
        options["timeout"] = config.timeout_s
    return options


def _api_request(config, system_prompt, user_prompt):
    request = {
        "model": config.model, "max_output_tokens": config.max_output_tokens,
        "input": [
            {"role": "system", "content": [{"type": "input_text", "text": system_prompt}]},
            {"role": "user", "content": [{"type": "input_text", "text": user_prompt}]},
        ],
        **config.sampling(),
    }
    if config.reasoning_effort is not None:
        request["reasoning"] = {"effort": config.reasoning_effort}
    return request


def _api_error(exc):
    metadata = {"backend": "api", "error_type": type(exc).__name__}
    status_code = getattr(exc, "status_code", None)
    if status_code == 200:
        # Claude's answer had already started. The type is a fixed name such as overloaded_error.
        return InferenceError(f"API request failed during the answer: {getattr(exc, 'type', None) or type(exc).__name__}",
                              metadata=metadata)
    if isinstance(status_code, int):
        metadata["status_code"] = status_code
    if getattr(exc, "code", None) in ("context_length_exceeded", "context_window_exceeded"):
        metadata["failure_category"] = "prompt_context_overflow"
        return InferenceError("API prompt exceeds the configured context limit", metadata=metadata)
    return InferenceError("API request failed: " + type(exc).__name__, metadata=metadata)


def _api_result(response, config):
    status = _field(response, "status")
    metadata = {"backend": "api", "response_id": _field(response, "id"),
                "model": _field(response, "model", config.model), "finish_reason": status,
                "usage": _usage(response)}
    if status is not None and status != "completed":
        raise InferenceError("API response was not completed", metadata=metadata)
    try:
        return GeneratedText(visible_text(response_content_only(response)), metadata)
    except InferenceError as exc:
        raise InferenceError(str(exc), metadata=metadata) from exc


def _claude_sdk():
    import anthropic

    if tuple(map(int, anthropic.__version__.split(".")[:2])) < CLAUDE_SDK:
        raise InferenceError(f"the installed anthropic package {anthropic.__version__} is too old for Claude's "
                             "thinking levels. Update it with: pip install -U anthropic")
    return anthropic


def _claude_request(config, system_prompt, user_prompt, *, cache_ttl=None):
    cache = {"type": "ephemeral", **({"ttl": cache_ttl} if cache_ttl else {})}
    return {
        "model": config.model, "max_tokens": config.max_output_tokens,
        "thinking": {"type": "adaptive"}, "output_config": {"effort": config.reasoning_effort},
        # The system prompt holds the shared rules. Later requests read them from the cache at a lower price.
        "system": [{"type": "text", "text": system_prompt, "cache_control": cache}],
        "messages": [{"role": "user", "content": user_prompt}],
    }


def _claude_result(message, config):
    source, reason = _field(message, "usage") or {}, _field(message, "stop_reason")
    new, cached, written, output = (_field(source, name) or 0 for name in (
        "input_tokens", "cache_read_input_tokens", "cache_creation_input_tokens", "output_tokens"))
    # Claude's input_tokens leaves out the cached part. OpenAI's includes it, so report the sum.
    usage = {"input_tokens": new + cached + written, "output_tokens": output,
             "total_tokens": new + cached + written + output, "cached_tokens": cached, "cache_write_tokens": written}
    metadata = {"backend": "api", "response_id": _field(message, "id"),
                "model": _field(message, "model", config.model), "finish_reason": reason, "usage": usage}
    if reason != "end_turn":
        problem = f"Claude did not complete its answer ({reason})"
        if reason == "max_tokens":
            problem = f"Claude reached the limit of {config.max_output_tokens} output tokens, which includes its thinking"
        elif reason == "refusal":
            category = _field(_field(message, "stop_details") or {}, "category")
            problem = f"Claude declined the request (category {category or 'not given'})"
        raise InferenceError(problem, metadata=metadata)
    text = "".join(_field(block, "text") or "" for block in _field(message, "content") or []
                   if _field(block, "type") == "text")
    try:
        return GeneratedText(visible_text(text), metadata)
    except InferenceError as exc:
        raise InferenceError(str(exc), metadata=metadata) from exc


@asynccontextmanager
async def async_api_generator(config: InferenceConfig):
    """Share one async client across a batch of requests."""
    claude = config.provider == "anthropic"
    if claude:
        factory = _claude_sdk().AsyncAnthropic
    else:
        import openai
        factory = openai.AsyncOpenAI

    options = _api_options(config)
    try:
        client = factory(**options)
    except Exception as exc:
        raise _api_error(exc) from None
    async with client:
        async def generate(*, system_prompt, user_prompt):
            request = (_claude_request if claude else _api_request)(config, system_prompt, user_prompt)
            try:
                if claude:
                    # Long answers need streaming. The SDK puts the whole message together.
                    async with client.messages.stream(**request) as stream:
                        response = await stream.get_final_message()
                else:
                    response = await client.responses.create(**request)
            except Exception as exc:
                raise _api_error(exc) from None
            return (_claude_result if claude else _api_result)(response, config)

        yield generate


def _generate_claude(system_prompt, user_prompt, config):
    factory, options = _claude_sdk().Anthropic, _api_options(config)
    try:
        with factory(**options) as client, client.messages.stream(
                **_claude_request(config, system_prompt, user_prompt)) as stream:
            message = stream.get_final_message()
    except Exception as exc:
        raise _api_error(exc) from None
    return _claude_result(message, config)


def generate_text(*, system_prompt: str, user_prompt: str, config: InferenceConfig,
                  deadline: float | None = None) -> GeneratedText:
    if config.provider == "anthropic":
        return _generate_claude(system_prompt, user_prompt, config)
    if config.backend == "api":
        import openai

        options = _api_options(config)
        request = _api_request(config, system_prompt, user_prompt)
        try:
            with openai.OpenAI(**options) as client:
                response = client.responses.create(**request)
        except Exception as exc:
            raise _api_error(exc) from None
        return _api_result(response, config)

    options = {} if deadline is None else {"deadline": deadline}
    server_preflight(config, **options)
    messages = [{"role":"system","content":system_prompt},{"role":"user","content":user_prompt}]
    budget = token_budget(config,messages, **options)
    response = _request(config,config.base_url.rstrip("/")+"/chat/completions",{
        "model":config.model,"messages":messages,"max_tokens":config.max_output_tokens,
        "stream":False, **config.sampling(), "chat_template_kwargs":config.template_kwargs(),
    }, **options)
    choices = response.get("choices")
    if not isinstance(choices,list) or len(choices) != 1:
        raise InferenceError("vLLM must return exactly one completion")
    choice = choices[0]
    metadata = {"backend":"vllm","response_id":response.get("id"),"model":response.get("model"),
                "finish_reason":choice.get("finish_reason"),"usage":_usage(response),"token_budget":budget}
    if choice.get("finish_reason") != "stop":
        raise InferenceError("vLLM response was truncated or did not finish normally",metadata=metadata)
    if response.get("model") != config.model:
        raise InferenceError("vLLM response model does not match the requested model",metadata=metadata)
    try:
        return GeneratedText(visible_text((choice.get("message") or {}).get("content")),metadata)
    except InferenceError as exc:
        raise InferenceError(str(exc),metadata=metadata) from exc

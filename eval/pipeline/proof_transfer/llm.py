"""Backward-compatible proof-transfer facade for API and vLLM inference."""

from __future__ import annotations

import asyncio
import time

from eval.pipeline.inference.config import (
    DEFAULT_DRAFT_MODEL, DEFAULT_REASONING_EFFORT, ReasoningEffort,
    InferenceConfig as DraftModelConfig, resolve_config as resolve_model_config,
)
from eval.pipeline.inference.batch import answer_in_batches
from eval.pipeline.inference.client import (
    async_api_generator, generate_text, response_content_only,
)


def _load_keys() -> None:
    try:
        from dotenv import load_dotenv
        from pathlib import Path
        load_dotenv(Path(__file__).parents[2]/".env")
    except ImportError:
        pass


_loaded = False


def _ensure_loaded() -> None:
    global _loaded
    if not _loaded:
        _load_keys()
        _loaded = True


def call_draft_model(*, system_prompt: str, user_prompt: str,
                     config: DraftModelConfig | None = None, deadline: float | None = None) -> str:
    """Return visible text, with optional safe statistics on its metadata attribute."""
    cfg = config or DraftModelConfig()
    if cfg.backend == "api" or cfg.api_key_env:
        _ensure_loaded()
    options = {} if deadline is None else {"deadline": deadline}
    return generate_text(system_prompt=system_prompt, user_prompt=user_prompt, config=cfg, **options)


def async_draft_model(config: DraftModelConfig):
    """Load the same API profile and credentials for an async Sketch batch."""
    _ensure_loaded()
    return async_api_generator(config)


async def _send_all(jobs, config, concurrency, finish):
    slots = asyncio.Semaphore(concurrency)
    async with async_draft_model(config) as generate:
        async def send(item, prompt):
            async with slots:
                started, answer, error = time.monotonic(), None, None
                try:
                    answer = await generate(system_prompt=prompt.system_prompt, user_prompt=prompt.user_prompt)
                except Exception as exc:
                    error = exc
                finish(item, answer, error, time.monotonic() - started)

        await asyncio.gather(*(send(item, prompt) for item, prompt in jobs))


def call_draft_models(jobs, config: DraftModelConfig, *, concurrency: int, finish) -> None:
    """Send the prompt of every (item, prompt) and call finish(item, answer, error, seconds) after each reply.

    An API profile keeps up to `concurrency` requests in flight. A local vLLM profile sends one after another.
    """
    if not jobs:
        return
    if config.backend == "api":
        asyncio.run(_send_all(jobs, config, concurrency, finish))
        return
    for item, prompt in jobs:
        started, answer, error = time.monotonic(), None, None
        try:
            answer = call_draft_model(system_prompt=prompt.system_prompt, user_prompt=prompt.user_prompt, config=config)
        except Exception as exc:
            error = exc
        finish(item, answer, error, time.monotonic() - started)


def call_batched_models(jobs, config: DraftModelConfig, *, log, resume: bool, finish) -> None:
    """The same as call_draft_models through the provider's batch API. A single request has no time of its own."""
    if jobs:
        _ensure_loaded()
        answer_in_batches(jobs, config, log=log, resume=resume, finish=finish)

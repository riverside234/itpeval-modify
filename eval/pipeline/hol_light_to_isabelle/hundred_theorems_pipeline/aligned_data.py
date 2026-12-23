"""Load the raw HOL Light and Isabelle files of each topic.

Completed Isabelle proofs are not loaded here.
"""

from __future__ import annotations

from functools import lru_cache
import json
from pathlib import Path

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.aligned_data import (
    FILE_SUFFIX, LAST_JSON_ID, AlignedTopic,
)
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.isabelle_syntax import remove_document_tags
from .common import SOURCE, repo_path, sha256
from .hol_syntax import mask_reference, plain_source
from .masking import mask_isabelle_reference

DATA_DIR = "data/hundred-theorems"
TIER = "b"
TOPICS = Path(__file__).parent / "manifests" / "hundred_topics.json"


@lru_cache(maxsize=1)
def topic_ids() -> dict[int, str]:
    data = json.loads(TOPICS.read_text(encoding="utf-8"))
    topics = {theorem_id: topic for topic, theorem_id in data["topics"].items()}
    if data.get("source") != SOURCE or len(topics) != len(data["topics"]):
        raise ValueError("invalid Hundred Theorems topic manifest")
    return topics


def list_topics() -> list[tuple[int, str]]:
    return sorted(topic_ids().items())


def read_file(topic: str, kind: str, prover: str) -> str:
    path = repo_path(f"{DATA_DIR}/{kind}/{prover}/{topic}{FILE_SUFFIX[prover]}")
    try:
        content = path.read_text(encoding="utf-8")
    except FileNotFoundError as exc:
        raise ValueError(f"missing Hundred Theorems file {path}") from exc
    if not content.strip():
        raise ValueError(f"empty Hundred Theorems file {path}")
    return content


def raw_inputs(theorem_id: int) -> tuple[str, str, str]:
    """Return the HOL Light proofs and the HOL Light and Isabelle statements."""
    topic = topic_ids()[theorem_id]
    return (read_file(topic, "proofs", "hol-light"), read_file(topic, "stmts", "hol-light"),
            read_file(topic, "stmts", "isabelle"))


@lru_cache(maxsize=128)
def load_topic(theorem_id: int) -> AlignedTopic:
    proof, source, target = raw_inputs(theorem_id)
    if theorem_id > LAST_JSON_ID:
        # The saved records of the older topics depend on their exact text.
        target = remove_document_tags(target)
    proof = plain_source(proof)
    source_context = mask_reference(plain_source(source))
    target_context = mask_isabelle_reference(target)
    return AlignedTopic(
        theorem_id, topic_ids()[theorem_id], TIER, proof,
        source_context, target_context, sha256(proof),
        sha256(source_context), sha256(target_context), source=SOURCE, data_dir=DATA_DIR)


def iter_topics(*, topic: str | None = None, theorem_id: int | None = None):
    for tid, title in list_topics():
        if (topic is None or topic == title) and (theorem_id is None or theorem_id == tid):
            yield load_topic(tid)

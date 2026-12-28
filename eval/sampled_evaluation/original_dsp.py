"""The DSP experiment: the published Draft, Sketch, and Prove, starting from the Isabelle statement.

Both requests hold three of the original examples and then the theorem in the same format, as in
https://github.com/albertqjiang/draft_sketch_prove. The model there only continued a text. A chat model also needs to
be told what to do, so the first lines and the system prompt are those of the authors' own version for chat models
(https://github.com/wellecks/ntptutorial, partII_dsp, MIT License). The model sees no HOL Light. Of the theory, it
sees only the definitions behind the statement. The search at the gaps of the Sketch is the one of the pipeline.
"""

from __future__ import annotations

from dataclasses import replace
from functools import lru_cache
import json
from pathlib import Path
import random

from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.common import fingerprint, key
from eval.pipeline.hol_light_to_isabelle.babel_formal_pipeline.prompt import Prompt, normalize_visible_content
from eval.pipeline.hol_light_to_isabelle.context_helpers.datasets import DRAFT_SKETCH

from .draft import DraftStage
from .finished_proof import given_statement, given_theorem, proof_alone, show_definitions

ARM = "dsp"
DRAFT_PROMPT_VERSION = "dsp_draft_p2"  # The first versions showed the statement alone.
SKETCH_PROMPT_VERSION = "dsp_sketch_p2"
SYSTEM_PROMPT = "You are a helpful assistant."
DRAFT_TASK = """Draft an informal solution similar to below.
The informal solution will be used to sketch a formal Isabelle proof.
Here are some examples:
"""
SKETCH_TASK = """Translate the informal solution into a sketch of the
formal Isabelle proof. Add `sledgehammer` in the sketch whenever
possible. `sledgehammer` will be used to call the automated Sledgehammer prover.
Here are some examples:
"""
# The only addition. The original model could do nothing but continue after the statement.
CLOSING = "Return only the Isabelle proof that follows this statement."


@lru_cache(maxsize=1)
def all_examples():
    return json.loads(Path(__file__).with_name("dsp_examples.json").read_text(encoding="utf-8"))["examples"]


def examples_for(record):
    """Three random examples, as in the original, but always the same three for one theorem.

    The original draws them from one half of the pool if the name of a problem says algebra or number theory.
    The theorems of our datasets have no such label, so all twenty examples are candidates.
    """
    pool = all_examples()
    return [pool[tag] for tag in random.Random(fingerprint(key(record))).sample(sorted(pool), 3)]


def problem(record):
    """The theorem in the format of the examples. It has no informal statement, so the Isabelle one stands there."""
    return f"Informal:\n(*### Problem\n\n{given_theorem(record)}\n\n### Solution"


def draft_request(record):
    # A Draft example ends before its formal part.
    examples = "".join(f"Example:\n{text.partition('Formal:')[0]}\n\n" for text in examples_for(record))
    return Prompt(SYSTEM_PROMPT, DRAFT_TASK + examples + problem(record), DRAFT_PROMPT_VERSION)


def sketch_request(record):
    examples = "".join(f"{text}\n\n" for text in examples_for(record))
    theorem = f"{problem(record)}\n\n{record['draft']}*)\n\nFormal:\n{given_statement(record)}"
    return Prompt(SYSTEM_PROMPT, f"{SKETCH_TASK}{examples}{theorem}\n\n{CLOSING}", SKETCH_PROMPT_VERSION)


def read_draft(answer):
    """The solution itself, without the marks around it that the examples have."""
    text = normalize_visible_content(answer)
    before, heading, solution = text.partition("### Solution")
    text = (solution if heading else before).partition("\nFormal:")[0].strip()
    return text.removeprefix("(*").removesuffix("*)").strip()


class OriginalDsp(DraftStage):
    read_draft = staticmethod(read_draft)

    def __init__(self, source, records, **options):
        super().__init__(source, ARM, max_prompt_chars=None, **options)
        self.records = {key(row): row for row in records}
        self.dataset = replace(DRAFT_SKETCH[source.source], prompt=sketch_request, read_answer=proof_alone,
                               prompt_version=SKETCH_PROMPT_VERSION)

    def prompt(self, row):
        return draft_request(row)

    def run(self, prepared):
        show_definitions(prepared, self.records, ARM)
        super().run(prepared)

    def sketch_input(self, row):
        return row

"""The batch APIs of both providers, without a network."""

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from eval.pipeline.inference import batch
from eval.pipeline.inference.client import InferenceError, _api_request, _claude_request
from eval.pipeline.inference.config import resolve_config
from eval.pipeline.proof_transfer.llm import call_batched_models
from inference.fixtures import FakeBatches, http_error

GPT = resolve_config("eval/configs/inference/api.example.json")
CLAUDE = resolve_config("eval/configs/inference/claude_sonnet_5_5.example.json")
PROFILES = {"gpt": GPT, "claude": CLAUDE}


def user_text(request):
    message = (request.get("input") or request["messages"])[-1]["content"]
    return message if isinstance(message, str) else message[0]["text"]


class BatchTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.log = Path(folder.name) / "run" / "batches.jsonl"
        self.start()

    def start(self, replies=None):
        """A provider that has seen no batch. Its answers follow the requests' own text."""
        self.replies = replies or {}
        self.api = FakeBatches(lambda request: self.replies.get(user_text(request), f"by {user_text(request)}"))
        self.log.unlink(missing_ok=True)

    def ask(self, *users, config=GPT, resume=True, stop=False):
        """Send the requests and return each answer or error. With `stop`, the user interrupts the waiting."""
        found, self.pauses, self.output = {}, [], io.StringIO()

        def pause(seconds):
            self.pauses.append(seconds)
            if stop:
                raise KeyboardInterrupt

        def finish(item, answer, error, seconds):
            self.assertIsNone(seconds)
            self.assertNotIn(item, found)
            found[item] = error or answer

        with patch.dict("sys.modules", self.api.modules), patch.dict(
                os.environ, {"OPENAI_API_KEY": "fixture", "ANTHROPIC_API_KEY": "fixture"}), patch.object(
                batch, "time", SimpleNamespace(monotonic=lambda: 0.0, sleep=pause)), redirect_stdout(self.output):
            call_batched_models([(f"id {user}", SimpleNamespace(system_prompt="RULES", user_prompt=user)) for user in users],
                                config, log=self.log, resume=resume, finish=finish)
        return {item.removeprefix("id "): result for item, result in found.items()}

    def sizes(self):
        return [len(requests) for requests in self.api.sent.values()]

    def test_requests_are_those_of_the_normal_api_in_one_batch(self):
        for name, config in PROFILES.items():
            with self.subTest(name=name):
                self.start({"b": "by simp \u2028 \x85 \u2200"})
                self.assertEqual({"a": "by a", "b": "by simp \u2028 \x85 \u2200", "c": "by c"},
                                 self.ask("a", "b", "c", config=config))
                requests, = self.api.sent.values()
                expected = [(_api_request if name == "gpt" else _claude_request)(config, "RULES", user) for user in "abc"]
                if name == "claude":
                    for request in expected:  # The cached rules live longer, because a batch can take longer.
                        request["system"][0]["cache_control"]["ttl"] = "1h"
                self.assertEqual(expected, list(requests.values()))
                self.assertTrue(all(len(custom_id) == 64 and custom_id.isalnum() for custom_id in requests))
                self.assertEqual([batch.CHECK_S], self.pauses)
        self.ask()
        self.assertEqual([3], self.sizes())

    def test_answers_carry_their_usage_and_failures_are_explained(self):
        def failed(status, **error):
            return {"response": {"status_code": status, "body": {"error": {"message": "PRIVATE", **error}}}}

        def errored(kind):
            return SimpleNamespace(type="errored", error=SimpleNamespace(error=SimpleNamespace(type=kind, message="PRIVATE")))

        cases = {
            "gpt": {
                "long": (failed(400, code="context_length_exceeded"), "exceeds the configured context limit"),
                "limit": (failed(429, code=None, type="rate_limit_error"), "failed in the batch: rate_limit_error"),
                "late": ({"error": {"code": "batch_expired", "message": "PRIVATE"}}, "expired"),
                "cut": ({"response": {"status_code": 200, "body": {"status": "incomplete"}}}, "not completed"),
                "lost": (None, "without an answer")},
            "claude": {
                "bad": (errored("invalid_request_error"), "failed in the batch: invalid_request_error"),
                "late": (SimpleNamespace(type="expired"), "expired"),
                "gone": (SimpleNamespace(type="canceled"), "failed in the batch: canceled"),
                "no": ({"stop_reason": "refusal", "stop_details": {"category": "cyber"}}, "declined .*cyber"),
                "lost": (None, "without an answer")},
        }
        for name, failures in cases.items():
            with self.subTest(name=name):
                self.start({user: result for user, (result, _) in failures.items()})
                found = self.ask("fine", *failures, config=PROFILES[name])
                self.assertEqual("by fine", found["fine"])
                usage = found["fine"].metadata["usage"]
                self.assertEqual((10, 2), (usage["input_tokens"], usage["output_tokens"]))
                for user, (_, message) in failures.items():
                    self.assertIsInstance(found[user], InferenceError)
                    self.assertRegex(str(found[user]), message)
                    self.assertNotIn("PRIVATE", str(found[user]) + str(found[user].metadata))
                self.assertEqual({"batch_1"}, {result.metadata["batch_id"] for result in found.values()})
                if name == "gpt":
                    self.assertEqual("prompt_context_overflow", found["long"].metadata["failure_category"])
                    self.assertEqual(429, found["limit"].metadata["status_code"])

    def test_a_stopped_run_picks_its_batch_up_again(self):
        for name, config in PROFILES.items():
            with self.subTest(name=name):
                self.start({"b": None})
                with self.assertRaises(KeyboardInterrupt):
                    self.ask("a", "b", config=config, stop=True)
                self.assertEqual([2], self.sizes())
                found = self.ask("a", "b", "c", config=config)  # Only the new request needs a batch.
                self.assertEqual([2, 1], self.sizes())
                self.assertEqual(("by a", "by c"), (found["a"], found["c"]))
                self.assertIsInstance(found["b"], InferenceError)
                self.replies.clear()
                self.assertEqual({"b": "by b"}, self.ask("b", config=config))  # The failed request is sent again.
                self.assertEqual([2, 1, 1], self.sizes())

    def test_a_fresh_start_leaves_older_batches_alone_and_the_newest_wins(self):
        for resume in (True, False):
            with self.assertRaises(KeyboardInterrupt):
                self.ask("a", "b", resume=resume, stop=True)
        self.assertEqual([2, 2], self.sizes())
        found = self.ask("a", "b")
        self.assertEqual([2, 2], self.sizes())
        self.assertEqual({"batch_2"}, {answer.metadata["batch_id"] for answer in found.values()})

    def test_a_lost_connection_only_delays_the_answers(self):
        library_error = type("ReadError", (Exception,), {"__module__": "httpx2"})
        self.api.trouble = [self.api.connection_error(), http_error(529), http_error(429), library_error()]
        self.assertEqual({"a": "by a"}, self.ask("a"))
        self.assertEqual([1], self.sizes())
        self.assertEqual(5, len(self.pauses))
        self.assertNotIn("PRIVATE", self.output.getvalue())

    def test_other_errors_stop_the_run_and_keep_the_batch(self):
        for error, message in ((http_error(401), "API request failed"), (http_error(404), "does not find the new batch"),
                               (TypeError("bug"), "TypeError")):
            with self.subTest(message=message):
                self.start()
                self.api.trouble = [error]
                with self.assertRaisesRegex(InferenceError, message):
                    self.ask("a")
                self.assertEqual({"a": "by a"}, self.ask("a"))
                self.assertEqual([1], self.sizes())

    def test_a_batch_that_the_provider_has_deleted_is_sent_again(self):
        for config in PROFILES.values():
            self.start()
            with self.assertRaises(KeyboardInterrupt):
                self.ask("a", config=config, stop=True)
            self.api.trouble = [http_error(404)]
            self.assertEqual({"a": "by a"}, self.ask("a", config=config))
            self.assertEqual([1, 1], self.sizes())
            self.assertIn("no longer available", self.output.getvalue())

    def test_a_batch_beyond_openais_queue_limit_is_split(self):
        users = [f"u{i}" for i in range(24)]
        self.api.refusals = [batch.QUEUE_FULL, None, batch.QUEUE_FULL, batch.QUEUE_FULL]
        found = self.ask(*users)
        self.assertEqual({user: f"by {user}" for user in users}, found)
        # The second half is split again. Its first quarter is small, so it waits for other batches.
        self.assertEqual([24, 12, 12, 6, 6, 6], self.sizes())
        self.assertEqual(1, self.pauses.count(batch.QUEUE_S))
        closed = [row["batch"] for row in map(json.loads, self.log.read_text(encoding="utf-8").splitlines()) if "closed" in row]
        self.assertEqual(list(self.api.sent), closed)

    def test_another_refusal_stops_the_run_and_the_next_one_starts_anew(self):
        self.api.refusals = ["billing_hard_limit_reached"]
        with self.assertRaisesRegex(batch.BatchRefused, "billing_hard_limit_reached") as refused:
            self.ask("a")
        self.assertNotIn("org-123", str(refused.exception))
        self.assertEqual({"a": "by a"}, self.ask("a"))
        self.assertEqual([1, 1], self.sizes())

    def test_a_local_model_has_no_batches(self):
        with self.assertRaisesRegex(ValueError, "OpenAI or Claude"):
            self.ask("a", config=SimpleNamespace(backend="vllm"))


if __name__ == "__main__":
    unittest.main()

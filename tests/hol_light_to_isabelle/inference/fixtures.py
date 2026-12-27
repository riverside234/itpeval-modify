"""An explicit fake HTTP vLLM server, not a language model or tokenizer."""

from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
from threading import Thread
from types import SimpleNamespace

from eval.pipeline.inference.config import QWEN_MODEL, QWEN_REVISION


@contextmanager
def fake_vllm(directory: Path):
    state = {
        "model":QWEN_MODEL, "root":str(directory/"model"),
        "version":"0.32.0", "context_limit":65536,
        "finish_reason":"stop", "content":None, "token_count":None,
        "calls":[], "get_calls":[], "http_error":False,
    }

    class Handler(BaseHTTPRequestHandler):
        def log_message(self,*args):
            pass

        def reply(self,value,code=200):
            data = json.dumps(value).encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type","application/json")
            self.send_header("Content-Length",str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def do_GET(self):
            state["get_calls"].append(self.path)
            if self.path=="/v1/models":
                self.reply({"data":[{"id":state["model"],"root":state["root"]}]})
            elif self.path=="/version":
                self.reply({"version":state["version"]})
            else:
                self.reply({},404)

        def do_POST(self):
            payload = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
            state["calls"].append((self.path,payload))
            if self.path=="/tokenize":
                count = state["token_count"]
                if count is None:
                    # Deliberately fake; tests do not establish real context fit.
                    count = 10+sum(len(item["content"])//4 for item in payload["messages"])
                self.reply({"count":count,"max_model_len":state["context_limit"]})
            elif self.path=="/v1/chat/completions":
                if state["http_error"]:
                    self.reply({"error":{"message":"DO_NOT_PERSIST_RAW_ERROR_OR_PROMPT"}},400)
                    return
                system = payload["messages"][0]["content"]
                content = state["content"]
                if content is None:
                    if "standalone sledgehammer" in system:
                        content = "proof -\n  show ?thesis\n    sledgehammer\nqed"
                    elif "Isabelle/HOL proof engineer" in system:
                        content = "by simp"
                    else:
                        content = "### Step 1\nUse the source argument."
                self.reply({
                    "id":"fake-completion","model":state["model"],
                    "choices":[{"finish_reason":state["finish_reason"],
                                "message":{"role":"assistant","content":content,
                                           "reasoning":"HIDDEN_REASONING_MARKER",
                                           "reasoning_content":"HIDDEN_REASONING_MARKER"}}],
                    "usage":{"prompt_tokens":42,"completion_tokens":24,"total_tokens":66,
                             "completion_tokens_details":{"reasoning_tokens":8}},
                })
            else:
                self.reply({},404)

    server = ThreadingHTTPServer(("127.0.0.1",0),Handler)
    server.daemon_threads = True
    base = f"http://127.0.0.1:{server.server_port}/v1"
    manifest = {
        "schema_version":"itpeval_qwen_server_v1","model":QWEN_MODEL,
        "model_revision":QWEN_REVISION,"tokenizer_revision":QWEN_REVISION,
        "model_path":state["root"],"tokenizer_sha256":"a"*64,
        "template_sha256":"b"*64,"versions":{"vllm":"0.32.0"},
        "settings":{"max_model_len":65536,"dtype":"bfloat16","quantization":None},
        "base_url":base,"gpu":[{"name":"FAKE GPU"}],
    }
    manifest_path = directory/"server.json"
    manifest_path.write_text(json.dumps(manifest),encoding="utf-8")
    profile = {
        "backend":"vllm","model":QWEN_MODEL,"base_url":base,
        "model_revision":QWEN_REVISION,"tokenizer_revision":QWEN_REVISION,
        "server_manifest":str(manifest_path),"enable_thinking":True,
        "reasoning_effort":"medium","max_output_tokens":128,
        "temperature":1.0,"top_p":0.95,"top_k":20,"timeout_s":5,
    }
    profile_path = directory/"qwen.json"
    profile_path.write_text(json.dumps(profile),encoding="utf-8")
    state.update(profile=profile,profile_path=profile_path,manifest=manifest,manifest_path=manifest_path)
    thread = Thread(target=server.serve_forever,daemon=True)
    thread.start()
    try:
        yield state
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=5)


class FakeBatches:
    """The batch endpoints of OpenAI and Claude without a network.

    `reply(request)` gives the answer to one request: its text, a whole result in the provider's format, or None for
    no result at all.
    """

    def __init__(self, reply):
        self.reply = reply
        self.sent = {}  # The requests of every batch by custom_id.
        self.files, self.ended = {}, set()
        self.refusals = []  # Error codes with which OpenAI refuses the next batches.
        self.trouble = []  # Exceptions of the next looks at a batch.
        self.connection_error = type("APIConnectionError", (Exception,), {})
        self.modules = {"openai": self.sdk(OpenAI=self.openai), "anthropic": self.sdk(Anthropic=self.claude)}

    def sdk(self, **names):
        return SimpleNamespace(APIConnectionError=self.connection_error, __version__="1.0.0", **names)

    def client(self, **endpoints):
        return type("Client", (), {"__enter__": lambda client: client, "__exit__": lambda client, *error: None,
                                   **endpoints})()

    def new(self, requests):
        batch_id = f"batch_{len(self.sent) + 1}"
        self.sent[batch_id] = requests
        return SimpleNamespace(id=batch_id)

    def look(self, batch_id):
        """A batch ends after the first look at it."""
        if self.trouble:
            raise self.trouble.pop(0)
        if batch_id not in self.sent:
            raise http_error(404)
        ended = batch_id in self.ended
        self.ended.add(batch_id)
        return ended

    def results(self, batch_id):
        found = {name: self.reply(request) for name, request in reversed(self.sent[batch_id].items())}
        return {name: answer for name, answer in found.items() if answer is not None}

    def openai(self, **options):
        def upload(*, file, purpose):
            assert purpose == "batch"
            self.files["input"] = file[1]
            return SimpleNamespace(id="input")

        def create(*, input_file_id, endpoint, completion_window):
            assert (endpoint, completion_window) == ("/v1/responses", "24h")
            rows = [json.loads(line) for line in self.files[input_file_id].decode("utf-8").splitlines()]
            assert {(row["method"], row["url"]) for row in rows} == {("POST", endpoint)}
            batch = self.new({row["custom_id"]: row["body"] for row in rows})
            if self.refusals and (code := self.refusals.pop(0)):
                self.files[batch.id] = code
            return batch

        def retrieve(batch_id):
            batch = SimpleNamespace(id=batch_id, status="in_progress", request_counts=None, errors=None,
                                    output_file_id=None, error_file_id=None)
            if not self.look(batch_id):
                return batch
            total = len(self.sent[batch_id])
            batch.request_counts = SimpleNamespace(total=total, completed=total, failed=0)
            if code := self.files.get(batch_id):
                batch.status = "failed"
                batch.errors = SimpleNamespace(data=[SimpleNamespace(code=code, message="PRIVATE org-123")])
                return batch
            batch.status, lines = "completed", {"output": "", "error": ""}
            for name, answer in self.results(batch_id).items():
                if isinstance(answer, str):
                    answer = {"response": {"status_code": 200, "body": {
                        "id": "resp", "status": "completed", "usage": {"input_tokens": 10, "output_tokens": 2},
                        "output": [{"type": "message", "content": [{"type": "output_text", "text": answer}]}]}}}
                kind = "output" if (answer.get("response") or {}).get("status_code") == 200 else "error"
                lines[kind] += json.dumps({"custom_id": name, "response": None, "error": None, **answer},
                                          ensure_ascii=False) + "\n"
            for kind, text in lines.items():
                if text:
                    self.files[f"{batch_id}-{kind}"] = text.encode("utf-8")
                    setattr(batch, f"{kind}_file_id", f"{batch_id}-{kind}")
            return batch

        return self.client(files=SimpleNamespace(
            create=upload, content=lambda name: SimpleNamespace(content=self.files[name])),
            batches=SimpleNamespace(create=create, retrieve=retrieve))

    def claude(self, **options):
        def create(*, requests):
            return self.new({row["custom_id"]: row["params"] for row in requests})

        def retrieve(batch_id):
            ended = self.look(batch_id)
            return SimpleNamespace(id=batch_id, processing_status="ended" if ended else "in_progress",
                                   results_url="results" if ended else None)

        def results(batch_id):
            for name, answer in self.results(batch_id).items():
                if isinstance(answer, str):
                    answer = {"stop_reason": "end_turn", "content": [{"type": "text", "text": answer}],
                              "usage": {"input_tokens": 3, "cache_read_input_tokens": 7, "output_tokens": 2}}
                if isinstance(answer, dict):
                    answer = SimpleNamespace(type="succeeded", message=answer)
                yield SimpleNamespace(custom_id=name, result=answer)

        return self.client(messages=SimpleNamespace(batches=SimpleNamespace(
            create=create, retrieve=retrieve, results=results)))


def http_error(status):
    error = RuntimeError("PRIVATE_PROVIDER_BODY")
    error.status_code = status
    return error

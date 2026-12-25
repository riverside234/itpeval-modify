"""Limit the memory of each vLLM worker, and load Muse Glimmer's 8-bit embedding.

serve.py passes this class as --worker-extension-cls. vLLM calls it in every worker process once the worker has its
GPU and before it loads the model.
"""

import os

import torch
from vllm.logger import init_logger

logger = init_logger("vllm.itpeval")


class LimitedWorker:
    def init_worker_extension(self):
        limit = int(os.environ["ITPEVAL_PYTORCH_BYTES"].split(",")[self.local_rank])
        total = torch.cuda.mem_get_info(self.device)[1]
        torch.cuda.set_per_process_memory_fraction(min(1.0, limit/total), self.device)
        logger.info("PyTorch may use at most %.1f GB on GPU %d", limit/10**9, self.local_rank)
        quantize_muse_glimmer_embedding()


def quantize_muse_glimmer_embedding():
    """Build the embedding from the checkpoint's quantization, as vLLM does itself since pull request 75696.

    vLLM 0.36.0 always builds it unquantized and then finds no weights for it in an 8-bit checkpoint.
    """
    try:
        from vllm.model_executor.models.muse_glimmer import MuseGlimmerModel, VocabParallelEmbedding
    except ModuleNotFoundError:
        return  # Later versions keep the model in another module and need no change.
    build = MuseGlimmerModel.__init__

    def init(self, *, vllm_config, prefix=""):
        build(self, vllm_config=vllm_config, prefix=prefix)
        self.embed_tokens = VocabParallelEmbedding(
            self.config.vocab_size, self.config.hidden_size,
            quant_config=vllm_config.quant_config, prefix=f"{prefix}.embed_tokens")

    MuseGlimmerModel.__init__ = init

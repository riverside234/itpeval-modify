"""Check each saved Sketch in the prepared Isabelle context as it becomes ready."""

import asyncio
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from functools import partial
import json
from threading import Event

from ..babel_formal_pipeline.common import key
from ..babel_formal_pipeline.v2_dsp.generate_sketch import generate_sketches
from ..babel_formal_pipeline.v2_dsp.input_contract import save_results
from ..babel_formal_pipeline.v2_dsp.parallel import plan_parallel, run_cancellable
from ..babel_formal_pipeline.v2_dsp.prove import check_sketch, verification_cache


def generate_and_prove(*, sketch_options, config, parallel, prepared_native, expected, output_path,
                       proof_completion=None, cached_results=None):
    plan = plan_parallel(config, **parallel)
    config = replace(config, threads=plan.threads_per_worker)
    print("Native proof parallelism: " + json.dumps(plan.metadata()), flush=True)

    mode, resume = sketch_options["sketch_source"], sketch_options["resume"]
    backend, factory = prepared_native
    completed = (cached_results if cached_results is not None and resume
                 else verification_cache(output_path, mode, resume=resume))
    check = partial(check_sketch, config=config, backend=backend, native_factory=factory,
                    results_dir=str(output_path.parent), sketch_source=mode, completed=completed,
                    proof_completion=proof_completion)
    order = {key(row): index for index, row in enumerate(expected)}
    results = {}
    cancel = Event()

    def checkpoint():
        ordered = [results[i] for i in sorted(results)]
        save_results(output_path, ordered, mode=mode, expected=expected, expected_samples=1,
                     preserve_unselected=resume)
        return ordered

    with ThreadPoolExecutor(max_workers=plan.workers, thread_name_prefix="isabelle") as pool:
        async def verify(record):
            loop = asyncio.get_running_loop()
            result = await loop.run_in_executor(pool, run_cancellable, check, record, cancel)
            results[order[key(result)]] = result
            print(f"DSP {'PASS' if result['verified'] else 'FAIL'} "
                  f"{result['topic']}/{result['target_key']} sample={result['sample_idx']}", flush=True)
            if len(results) % 10 == 0:
                checkpoint()

        try:
            written = generate_sketches(**sketch_options, worker_limit=plan.requested_workers, on_sketch_ready=verify)
        finally:
            cancel.set()
            ordered = checkpoint() if results else []
    if len(ordered) != len(expected):
        raise ValueError("overlapping Sketch and Prove did not produce one outcome per target")
    return written, ordered, plan.metadata()

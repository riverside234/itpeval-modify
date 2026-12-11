# Sampled HOL Light to Isabelle evaluation

- Dataset **hundred-theorems** in **expand** mode with seed **42**
- Sample size **2** of 99 extracted targets
- Elapsed time 650.0 s
- Verified **1/2 (50.0%)**
- Schedule **overlap** with a shared limit of 10 workers
- Model `gpt-6.1-terra` with up to 2 concurrent Sketch requests
- Isabelle context worker limit 10
- Isabelle proof worker limit 10
- Verified by native search **0/2**
- LLM completion verified **1/2** attempted timeouts
  - `hammer_timeout` 1/2 verified
- Sketch generation reported 15,118 input tokens and 9,160 output tokens
- Source helper proofs 5 across 1 targets

| Failure category | Targets |
|---|---:|
| timeout | 1 |

[Failure summary](failure/hundred-theorems-n2-seed-42-expand-proof-completion.md)

Run artifacts under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n2-seed-42/expand/proof-completion`.

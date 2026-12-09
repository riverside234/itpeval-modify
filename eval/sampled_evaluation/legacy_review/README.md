# Review saved theorem tests

From the repository root, export the 13 run folders used for the original
legacy review.

~~~bash
python -m eval.sampled_evaluation.legacy_review
~~~

For a different set of tests, repeat `--run` with run directories or
verification JSONL files. Supply a new repository-local path with
`--output-dir` to choose the destination.

~~~bash
python -m eval.sampled_evaluation.legacy_review \
  --run eval/results/hol_light_to_isabelle_v2/most-match/context_helpers/Conformal_Mappings/Bloch/expand \
  --run eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/rsum-bound/expand \
  --output-dir eval-res/legacy-test-review-custom
~~~

The default destination is a fresh `eval-res/legacy-test-review-<UTC timestamp>/`
folder. The exporter reads each result file once and chooses one row per
dataset, topic, and Isabelle theorem. It uses the verification file's
modification time. The first supplied file wins a time tie, and the last
row wins within a file.

- `failures.md` records the reason, phase, and sketch location for each failed test.
- `failed-sketches.md` shows the saved sketches with one-based line numbers. The `>`
  marker shows the line cited in the failure report.
- `successful-proofs.md` contains the checked Isabelle proofs and a static style
  screen covering proof structure, long lines, and repeated automation.

Use the lab checkout that contains the original `verified.jsonl` files.
The exporter prints the report directory after writing the three files.

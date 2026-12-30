# Grouped proof and measurement reports

Run `sh formal/native/reconciliation/grouped_reports/test.sh` with Kamotsu
from this checkout. The [native reader](src/main.mkt) consumes compact
JSON with sorted keys. The [grouped driver](../vector_verify.sh) supplies fresh
observations for each qualification.

* The Lean projection preserves the original four bytes and word
  numbers at five batch sites and 16 EXT instructions in the scalar
  function. The decoder in Lean checks the operand fields.
* Both measured image pairs are pinned. The reader requires equal
  function addresses and hashes across each rebuild. It checks the
  path reports, emulation counts, Sail and SLEIGH identities, operand
  coverage and disjoint region names. The chain also needs the caller,
  full retail partition, carry and publication observations.
* The [timing cases](src/study.mkt) build 30 requests from the
  [measurement plan](../study_reports/plan.json). Each covers two
  builds, two runs and nine workloads, with a deliberately omitted
  block in the incomplete case. The host calls the original benchmark
  gate and the separate [timing reader](../study_reports/README.md).
  The cases exercise both clocks and both execution orders, including
  ties, slower runs, NaN and infinity.

The offline machine reports are synthetic. They use published image
identities only to exercise the binding checks. The expected summaries
and Lean projection came from the original reader. To repeat the
checks on retained reports, set `GROUPED_ARCHIVE` to the directory
containing `chain.json` and optionally `slices.json`. The script checks
the original reports and eight edits in disposable copies. A successful
report replay does not rerun the decoder, proof search or benchmark.

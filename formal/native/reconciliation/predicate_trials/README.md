# SVE predicate, search and vector trials

Use a Kamotsu built from this checkout. The test copies the package to
a temporary directory and uses the [shared C templates](../count_trials)
with the local observer body.

    sh formal/native/reconciliation/predicate_trials/test.sh

The [program](src/main.mkt) reads a compact or whitespace-separated JSON
document from a file. The [predicate host](../effect_vector.sh) passes
the declarations and finite domains from the two independent readers.
For `--run-search` the [PNEXT reader](../effect_programs/src/pnext.mkt)
checks five call sites and supplies the finite search domain. The host
retains the pinned archive bindings.

* `cases ROWS` emits one JSON line with ordered labels, 7,440 requests
  of 1,248 bytes each and 7,440 answers of 40 bytes each. A 96-byte
  little-endian header and a variant byte seed SHAKE256. Each request
  stores the header, four 256-byte vector patterns and four 32-byte
  predicate patterns. A result holds the entire destination and NZCV.
* `search DOMAIN` emits the five coverage counts followed by 5,120
  requests and answers of the same sizes. PNEXT uses just the header
  as its seed. The mask scan starts over at every set destination cell,
  so a candidate must follow the last such cell.
* `harness ROWS MODEL RESET ABI PRE BODY TRAPS` checks every prototype
  and carrier before it writes the C dispatch, disabled probes and
  observer. The search driver uses one target.
* `remaining ROWS` generates 4,800 requests of 1,152 bytes and 256-byte
  results for deferred vector operations. The [lane evaluator](src/deferred.mkt)
  reads the original bank throughout execution. It handles conditional
  writes, signed division using unsigned magnitudes, explicit zero
  divisors, rotation, predicate packing, and both integer estimates.
* `vector-harness` takes the same inputs as `harness` with `VECTOR.c.in`
  as the body. This observer checks the entire vector destination and
  uses the same stack-pointer sentinel as the lane evaluator.
* `vector ROWS` evaluates each [projected source expression](src/projected.mkt)
  on six deterministic register banks per admitted width and length.
  Rows use the source plan returned by [vector_projection](../vector_projection).
  The evaluator reads the original operands throughout the transfer and
  leaves the destination above VL intact. A JSON label line precedes
  all 1,152-byte requests and all 256-byte expected destinations.
* `full-harness` uses the vector template with projected signatures,
  checks the general registers and stack pointer, and supplies both
  width and value for Sail small bits. The host requires 281 distinct
  targets and 27,540 calls. The [observation checker](../vector_tables/src/main.mkt)
  rechecks low, upper and final bit flips, an omitted result and a trap edit.

The fixture uses synthetic signatures, model fragments and a reset
placeholder. The expected digests cover the full streams from the
original independent generators, including signed immediates, inactive
cells and aliasing. The checks do not execute the pinned Arm object.
Use the [projected vector](../effect-vector.md), [predicate](../effect-predicate.md),
[search](../effect-search.md) and [deferred vector](../effect-remaining.md) reproduction commands for that comparison.

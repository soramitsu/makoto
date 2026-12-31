# Grouped record_batch path checks

Run `sh formal/native/reconciliation/vector_paths/test.sh` with Kamotsu
from this checkout. Each [request](src/cases.mkt) names an observation
for the [entry and step proof](../vector_proof/README.md) or for the
scalar host with Capstone and Z3. A successful replay checks the full
ordered response. Follow the [live commands](../grouped-arm64.md#reproduction)
to regenerate those observations.

| Input | Coverage |
| --- | --- |
| `entry.hex` | Words 0–71 and 412–421 at both public entry addresses. Zeroes stand in for the unobserved middle words. |
| `step.hex` | Words 72–279, including the 156-word inner loop. The checker also binds the source header and exercises all 24 handoff cells. |
| `scalar.hex` | First 29 scalar instructions through the shape guard. Separate cases exercise all three loop headers, caller and saved slots, call and return addresses and an invalid branch. |

The [native mutation driver](src/edits.mkt) checks each original word
or computes a masked replacement. It requires the edited PC to be
reached and the intended rejection to be reported. Solver timeouts,
missing verdicts and unrelated failures leave the check open. The step
observer also exercises a forced unknown solver result as a separate
failure case.

The 20 entry and 13 step rejection records came from the linked ranges.
The sparse scalar file `scalar-words.gz` contains only the 17 original
words used in the edits and a sample caller instruction. Its rejection
and retained-link records are **synthetic**. They exercise the protocol
and the expected counts. Only a live run with both timing images checks
the 1,055 reachable words, 472 excluded words and 49 feasible paths
among 55 explored paths per link.

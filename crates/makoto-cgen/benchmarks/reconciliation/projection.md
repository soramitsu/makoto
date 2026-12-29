# Bounded receipt projection

[projection.rs](projection.rs) provides an opt-in Rust caller for the
Makoto reconciliation library. It uses the existing typed receipt
conversion and safe `ffi::record_batch` wrapper. The compiler, proof
profile and emitted kernel have not changed.

The caller takes a length, a width from 1 through 65,535 and an indexed
producer of owned or borrowed receipts. After all eight reservations
succeed, it fills one batch, submits the live slices and resets their
lengths for reuse. It never needs to retain a full list of receipts.
For an existing slice `rows` the call inside the NiuePay self-check is

```rust
let (accepted, code) = projection::record(
    &mut totals, rows.len(), projection::LIMIT, |i| &rows[i],
)?;
```

Use `mod projection;` next to the self-check's `push_row` and `ffi`.
The result uses `TryReserveError` for allocation failure. All reservations
precede the first producer call and the first ledger change. An invalid
width returns `(0, 7)`, even with empty input. A valid empty batch
succeeds with `(0, 0)`. Earlier batches stay committed if the producer
panics. Producer errors and durable checkpointing are the caller's
responsibility.

## Retrying safely

The returned index counts only committed rows. The producer supplies
the whole current batch before validation. If row 65,535 fails at width
65,535, the first batch is committed and the second may already have
read through row 131,069. No later batch is read. Keep the input
replayable and advance its external checkpoint by the accepted count.
Retry from the first refused row with the returned ledger. Replaying
an unchanged failure immediately refuses at offset zero, even with a
different valid width. Correct the invalid data or resolve the exhausted
limit before expecting progress.

Only the live prefixes of the eight columns cross the batch interface.
The mapping substitutes zero for an absent assessment and retains only
presence bits for the hash and effective time. This avoids staging the
original receipt array for a generator. Clearing a vector leaves old
values outside its length. Keep the storage private and serialize
only the active fields. This adapter provides no memory erasure guarantee.

## Allocation and refusal checks

The benchmark and probes share a [Makoto source preparer](../../../../formal/native/reconciliation/projection_inputs/README.md).
It checks each variant of the optimized Rust loop and takes the checked
reference from the original measured source. It also stages the
reservation-failure tests in a private build directory.

The [relink audit](../../../../formal/native/reconciliation/README.md#relinked-bounded-caller)
keeps a new Apple ARM64 executable built from the study inputs.
Its timed entry point expects the retail generator to finish and
asserts `(len, 0)`. Use `projection::record` for the fallible result.
The exercise retries only after checking that first result against
the reference. A successful retry allocation can use fresh buffers.

A separate instrumented build injects an actual null return at each
allocation position for capacities 1, 3, 7 and 65,535. All 32 failures
return before reading a receipt, preserve all seven opening totals
and release every earlier allocation in order. Eleven refusals,
four nonempty successes, two empty inputs and three invalid widths
exercise the same observer. No refill requests extra storage on
these inputs. The observed maximum of 3,276,750 bytes covers Rust
payload requests inside the call. It excludes allocator overhead,
the input, the call stack and the caller's own storage.

## Generator and retry position

The [bounded generator proof](../../../../formal/native/reconciliation/README.md#bounded-receipt-generator)
covers the relink's arithmetic and the bytes of the one reused receipt
slot that reach projection. Independent execution reproduced every
retail column digest and random-state transition with two different
initial byte patterns.

The producer fills a batch before the ledger accepts any part of it.
For example, if row 65,535 is refused on the million-row input
(using zero-based indices), 65,535 rows were committed and 131,070
were generated. Retry from row 65,535. Save the uncommitted rows or
regenerate from the corresponding seed. Resuming at the producer's
current random state would skip the refused row.

## Reservation and partial writes

The [bounded store proof](../../../../formal/native/reconciliation/README.md#bounded-column-stores)
checks how the relink copies eight vector headers, clears their
lengths and fills the columns. Each receipt contributes 50 live
bytes. The caller reads the row count from the first updated length.
A shorter final batch therefore exposes only its new rows, even
though the buffers still contain older bytes.

Reserve at least `min(65535, n)` entries in every column before
filling. The helper compares each length with its own capacity
immediately before writing. If the fee column fills first, the
six preceding columns already contain the new values. The checked
fast path excludes such growth. The proof assumes valid, disjoint
buffers and stops at the growth edge. A ledger refusal happens
after a complete batch has been prepared.

## Returning to the bounded caller

The [shared-memory qualification](../../../../formal/native/reconciliation/README.md#shared-memory-across-bounded-calls)
checks the headers, ledger, stack and column buffers across the
Rust adapter and Makoto batch. A separate ARM64 harness reuses
the same synthetic rows and allocations when retrying a refused
suffix. All 117 retries kept the same refusal code and ledger and
committed zero additional rows. Each of the 35 successful ranges
also matched a two-part execution using the first part's returned
ledger.

These checks apply while the caller owns the buffers. A timed
assertion can end the run and the destructor can release the
storage. A durable retry still needs a saved committed count,
ledger and access to the corresponding producer state or input.
The harness supplies no new timing samples.

## When the columns are released

The [destruction checks](../../../../formal/native/reconciliation/README.md#bounded-column-destruction)
cover successful completion, a refused row and cleanup after a
partial reservation. A vector with zero length can still own its
full allocation. In the instrumented run 2,176 of 5,248 releases
came from such vectors. A cleared column still needs to be dropped.

Keep the output separate from the full reserved buffers. On a retry
use the returned ledger, the committed count and replayable input.
Pointers into the old columns expire when the caller drops them.
These checks give no erasure guarantee or new timing result.

## Stack during reservation

The [reservation replay](../../../../formal/native/reconciliation/README.md#reservation-from-entry-to-the-caller-branch)
checks the linked caller up to its first normal or error branch
after allocation. The fifth column goes through an extra helper.
The modeled stack then reaches 1,200 bytes below entry SP before
the allocator runs. Partial cleanup after an allocation failure
uses 1,088 bytes. These depths exclude loader and allocator frames.
They are separate from the reserved payload count below.

## Measurement on Apple ARM64

The experiment uses the same one million retail receipts, seed
`0x0123456789abcdef`, and Makoto 0.2.0 deferred object from `7f2d9dfc`.
Both Makoto and matched Rust run with each caller. Each trial starts
with generation and includes allocation, projection, all 16 calls,
the result and buffer destruction. This measures a larger region than
the [prebuilt-column kernel benchmark](delta.md#fourth-measurement).
The paired results belong to this workload only.

| Payload capacity at peak | Original | Bounded |
| --- | ---: | ---: |
| Receipt vector | 160,000,000 B | 0 B |
| Two byte columns and six word columns | 52,428,800 B | 3,276,750 B |
| Total | 212,428,800 B | 3,276,750 B |

This is **98.46% less reserved vector payload**. The figures use
observed Rust capacities and element sizes. They exclude allocator
overhead, stack, caller-owned input and other process memory. Every
column kept its original pointer across all calls. The final call
used 16,975 rows. The observer checked all 50,000,000 live bytes
against an independent generator.

Each of 40 blocks ran all four arms. Four initial warm-up blocks were
excluded in advance. The four-order rotation balances positions and
preceding arms. The table reports the median of within-block ratios,
with wins out of 40 in parentheses. A ratio above one favors the
second entry of the comparison.

| Comparison | Elapsed | Thread CPU | Thread CPU median interval |
| --- | ---: | ---: | ---: |
| Original Makoto / bounded Makoto | 2.3412× (32) | 2.3604× (40) | 2.2801–2.5109× |
| Original Rust / bounded Rust | 2.5462× (32) | 2.3215× (40) | 2.2623–2.4212× |
| Original Rust / original Makoto | 0.9714× (19) | 0.9847× (17) | 0.9343–1.0224× |
| Bounded Rust / bounded Makoto | 1.0180× (23) | 1.0051× (22) | 0.9707–1.0217× |

The machine was heavily loaded. Its one-minute load samples were
557.35 before and 537.84 after. In 95 of 160 timed calls, elapsed time
exceeded twice the thread CPU time. All observations were retained.
The intervals are pointwise 95% sign intervals conditional on independent
ratios with a common median. The [reader](projection_stats.py) also
reports position summaries and intervals over ten full cycles. The
bounded Makoto / original Makoto improvement is substantial in this
run. Both language comparisons remain inconclusive. An isolated-host
repeat and workloads beyond this seed remain open.

## Reproduction

Use the extracted `7f2d9dfc-delta-projection` directory as `v`. Run
from a trusted checkout with a current Kamotsu on PATH. The native
[projection reader](../../../../formal/native/reconciliation/capture_rows/src/projection.mkt)
regenerates all expected live bytes. A fresh execution requires the pinned Apple ARM64 toolchain
and a new output path. The source hashes and the rebuilt Makoto C
object are checked before timing. A new timing run will have new clocks.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
run="$v/seeded/capture/stack/caller/arm/validation/delta-run"
python3.12 -OB "$bench/projection_stats_test.py"
python3.12 -OB "$bench/projection.py" --run "$run" --replay "$v/study" --pairs 40
python3.12 -OB "$bench/projection.py" --run "$run" --observe fresh-observation.json
python3.12 -OB "$bench/projection_cases.py" --run "$run" --study "$v/study"
python3.12 -OB "$bench/projection.py" --run "$run" --out new-study --pairs 40
```

The [proof notes](../../../../formal/native/reconciliation/README.md#bounded-receipt-projection)
describe the model, trust boundary and full archive verification.

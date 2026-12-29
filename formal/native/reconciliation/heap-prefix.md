# Allocation lifetimes across the retail entry

The [entry probe](sail_heap_prefix.c) runs the 96 Sail steps from
`0x100177628` to the first batch entry at `0x1001b89d0` without resetting the
allocation table. It records the PC and fetched instruction at every model
call, the end of that call and the end of the adapter's register sample.
The [reader](sail_heap_prefix.py) checks the boot, all 8,260 instruction
packet bytes, 384 PC bytes, the 541,968-byte memory record and the complete
542,544-byte closing snapshot against the archived entry segment. It also
checks PC and word agreement between the step cuts and the packet stream.

| Measurement | First isolated SUB | All 96 steps with sampling |
|---|---:|---:|
| Model events including borrowed stack intervals | 3,890 | 435,892 |
| Adapter events inside the trace | 0 | 6,144 |
| Heap allocations | 689 | 10,075 |
| Heap retirements outside resize | 58 | 8,471 |
| Resizes with separate release and claim | 63 | 113 |
| Heap lifetimes started and ended inside the trace | 120 | 8,581 |
| Borrowed stack headers | 0 | 28 |
| Vector guards | 185 | 28,069 |
| Header initializations | 22 | 2,839 |
| Header observations | 2,810 | 392,300 |
| Zero-capacity observations | 156 | 3,307 |

The 442,036 raw events include one open and one close for each borrowed
`mpz_t`. The monitor assigns them IDs starting at 2³², distinct from the
heap sequence. The observation period begins immediately before the first
`zstep_model` and ends after the 96th register sample. The final snapshot
adds 64 vector and 64 header guards to the monitor totals outside that
period. The normalized first 3,890 events reproduce the standalone SUB
schedule. In two fresh captures the complete schedule digest was
`a9da9e3bd12d014af9c504cb78d033b8d32e4eeddd23a6a2952e5d4ac9f65692`.
This digest omits addresses. The replay separately verifies concrete
addresses, separation and reuse against the two allocation tables.

## What the kernel checks

The reader checks the full allocator inventory, starting with 73,016 live
heap allocations and ending with 74,620. It projects the 10,666 identities
touched by the trace and all register reservations into 12,483 lifetime
records. Every allocation, retirement, resize half, borrow boundary and
initialization remains in order. The first and last occurrence of each
distinct read guard also remain, along with the model and step boundaries.

The resulting 31,520 events are the anchors. An ordered dictionary of 7,997
nodes encodes the other 410,516 guard occurrences. Python checks exact
re-expansion to the original event tuples before emitting Lean literals.
[HeapPrefix](HeapPrefix.lean) checks the dictionary, the contiguous wire
offsets and the contents and lifetime witnesses of the anchors. Each raw
position lies in exactly one chunk. A repeated guard must lie between two
identical observations, with the same IDs and fields. Both observations
must permit the relevant access. A single allocation ID has a contiguous
lifetime, which gives permission at every intervening occurrence.
A resize release and its replacement are adjacent even in the expanded
trace. No guard may use either reservation in the gap.

[HeapPrefixRun](HeapPrefixRun.lean) applies these results to all 96 intervals
and the two register layouts observed at 97 boundaries. All 1,888 register
reservations observed after the first SUB are live from that model exit
through the rest of the probe. All 28 stack headers have a permitted guard
inside their borrow and no permission before opening or after closing.
[Kernel controls](HeapPrefixControls.lean) change a dictionary leaf, tree
shape, wire offset, release gap and stack identity after Python validation.

## Inlined GMP reads in the observer

A [separate capture](sail_heap_bank.py) additionally records two slices
of the private Darwin ARM64 executable. They are 21 words around the
`step_vector` call in the per-step register sampler and 28 words from its
callee. Apple Clang 21.0.0 inlined both `mpz_getlimbn` calls at this site.
[HeapBank](HeapBank.lean) checks the branch targets of the calls and the
return-side sign test. It interprets the heap-read paths after a successful
return, including the 32-bit subtraction, carry and zero flag test selecting
the second limb. It proves header and limb bounds for any checked guard
with a nonnegative used count. For zero used limbs the path only reads the
size field and supplies two zero words. The Python replay observed this
case in all 3,072 sampled vector registers. It also rejects each of 1,568
single-bit changes to the two captured slices.

The proof assumes the helper returns the observed header, that no intervening
write changes it or its limbs, and that the output bank is separate. It
projects the relevant loads and result sources, omitting the frame, the
monitor internals and observer stores. Other GMP routines, allocator
implementation, coverage of the C hooks, identity tags, the Python projection
and the connection between the compiled model and architectural Sail remain
trust boundaries. The 96 steps are a separate prefix execution. Transient
lifetime coverage of the remaining 20,069,883 instructions remains open.

## Reproduction

Use the pinned local step build and request from the
[register storage audit](grouped-arm64.md#indirect-register-storage).
The capture commands require the trusted local build and an ARM64 Darwin
toolchain. To replay existing data, omit both `--build` and `--request` and
use a fresh proof directory. An archived run supplies only bounded data.

```sh
export SDKROOT="$(xcrun --show-sdk-path)"
export PATH="/usr/bin:$PATH"
sh "$d/heap_guards/test.sh"
"$py" -OB "$d/sail_heap_prefix.py" --build "$work/steps/model" \
  --request "$work/request" --run "$work/entry-heap" \
  --output "$work/entry-heap-proof" --lean-bin "$LEAN_BIN"
MAKOTO_TEST_PREFIX_RUN="$work/entry-heap" \
  MAKOTO_TEST_PREFIX_LEAN="$work/entry-heap-proof/lean" \
  MAKOTO_TEST_LEAN_BIN="$LEAN_BIN" "$py" -OB "$d/sail_heap_prefix.py" --controls
"$py" -OB "$d/sail_heap_bank.py" --build "$work/steps/model" \
  --request "$work/request" --run "$work/entry-bank" \
  --output "$work/entry-bank-proof" --lean-bin "$LEAN_BIN"
```

Each proof directory contains generated literals, Lean 4.30.0 and
`leanchecker` logs and a `report.json` listing input digests and theorem
dependencies. The [Makoto checker](heap_guards/README.md) builds the
dictionary and checks the replay verdicts for 12 changes to borrows,
guard order, lengths, cuts and pinned inputs. The
[single-step controls](grouped-arm64.md#allocation-lifetimes-within-one-instruction)
use their own fixed profile and archive.

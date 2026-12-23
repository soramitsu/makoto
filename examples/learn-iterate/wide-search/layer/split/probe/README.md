# A bounded search before and after splitting

Use `probe::learn` for a mix of early fits and ambiguous logs. It
has the same buffers and [result guarantees](src/probe.spec.mkt)
as [`split::learn`](../README.md). A small initial search avoids
paying for a parent matrix traversal on an easy fit. A second,
larger budget gives ambiguous logs another chance.

```makoto
let m = probe::learn(&log, &mut path, &mut sensor, &mut parents, &mut copy, [], [], none);
```

Depend on `jointprobe` here and `widesearch` three directories up.
The [benchmark manifest](bench/Kamotsu.toml) shows both paths from
its directory. For L readings and state cap C, supply L visits,
C sensor bands, L × C parent indices and L samples in `copy`.
Only status 2 exposes a usable path and sensor. It proves minimum
size. Status 1 excludes the cap, 3 is inconclusive and 0 indicates
invalid input or a failed check. The last three arguments are erased
values for a competing explanation. The [executable examples](src/probe.mkt)
use an empty path, empty table and a zeroed ghost model.

## What the budgets buy

1. [Ticket](../../../stream/replay/README.md) checks rigid period
   conflicts and tries at most 2L rows of exact search. Return
   immediately if it decides.
2. On status 3, use the [layered solver](../../README.md) and
   [one-gap refinement](../README.md). These can eliminate whole
   families of paths even if the first search made little progress.
3. Only on another status 3, restart ticket with at most 32L rows.
   The first stage has already checked periods. A failed retry
   leaves status 3.

The constants are tuning choices. A complete pass along one path
uses L attempts. The first allowance leaves room for small detours,
and the second limits the extra work on unresolved inputs. Both
allowances saturate at `usize::MAX`. Their source contracts and
ticket's attempt bound give at most 34L extra row attempts. A row
may scan back through L visits, and the initial period scan costs
O(C L). With the packing and unit bounds, the extra time is
O(L² + C L) in word operations. All stages reuse the same buffers.
Total worst-case time remains O(L² (L² + L C⁴)) and space
O(L C + L + C) for L ≥ 1. `tried` belongs to the returning stage.

For the same calling convention with arbitrary-width gap
refinement, see [`capped::learn`](capped/README.md). It decides
the 14-row case below that `probe::learn` leaves open.

## Examples and checks

The `decide` example uses a three-state cycle observed at 14 times.
The terminal pattern 0 then 1 allows a short fit. Asking for 1 then
1 makes it impossible. A short uncertain gap lets splitting prove
that exclusion. Widening that gap to [1, `usize::MAX`] defeats
the split and exhausts all 448 final attempts. This example
demonstrates why status 3 must remain distinct from an exclusion.
The `retry` example also checks undersized index and sample arrays.

The library replayed all 3,028 obligations on `makoto-linear/4`.
All 100 tests and examples agreed across the interpreter, checked
native, ASan and TSan. The interpreter covered all 52 executable
lines. In three separate
copies, reporting a spent budget as exclusion, changing the final
multiplier to 33 and allowing one extra size before doubling each
left proof obligations open. The [native benchmark](bench/README.md)
compares the same three workloads as the original split benchmark
and checks the full 59,049-case regression set.

## Direct independent comparison

A separate copy of the [split benchmark](../bench/README.md)
checked `probe::learn` directly against the ordinary successor
tables and binary sensor maps. All 3,203 goals replayed. On the
19,683 five-reading logs at three caps, the output was
`cases 57369 872 808 0`. Relative to the first layered pass, the
probe settled another 872 fits and 808 exclusions. No case in
this finite corpus remained open.

To repeat this extra check, stage the probe library using the
[benchmark instructions](bench/README.md#reproduce). Also copy
`layer/split/bench` into the staged tree using just `src` and
`Kamotsu.toml`. In that copy add
`jointprobe = { path = "../probe" }` to the dependencies. In
`compare` change the single `let q = split::learn(` call to
`let q = probe::learn(`. Leave the timing calls unchanged.
Build that copy with `build --release --native-proofs --unreviewed`
and run `target/release/splitbench`. Only the `cases` line and exit
status concern the extra check.

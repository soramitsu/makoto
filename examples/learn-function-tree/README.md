# Learn which tree total stops a sequence first

The [teacher](src/tree.mkt) folds supply and demand over an ordered
binary tree, clipping each total to 255. Write the totals as `[x, y]`.
When supply is zero the result is empty. Otherwise it repeats that pair
until the step limit or the first of two stopping positions, `x + 257`
and `y + 300`. The stopping row itself is excluded.

| Totals | Budget | Pairs emitted | Reason |
| --- | ---: | ---: | --- |
| `[0, 7]` | 600 | 0 | No supply |
| `[12, 23]` | 600 | 269 | Supply threshold |
| `[180, 4]` | 600 | 304 | Demand threshold |
| `[55, 12]` | 600 | 312 | Both thresholds |
| `[180, 4]` | 256 | 256 | Step limit |

A root with readings `[50, 2]` and one child with readings `[130, 2]`
has the same totals as the third example. Its sequence continues at
position 48 but stops at position 304. The low byte alone cannot
distinguish these positions.

## Fit and replay

Run from the repository root with Clang and `jq`.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-function-tree
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item tree::labels --as tree::both --architecture fold \
    --hidden-width 2 --inputs "$pkg/inputs.json" \
    --output-length function --max-error 0 --selection native \
    --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [22 training inputs](inputs.json) supply trees and budgets. The
teacher emits 5,124 pairs across them, including four empty sequences.
Each emitted row records a decision to continue. A sequence shorter
than its budget provides a terminal observation, including at position
zero. Reaching the budget leaves the next decision unknown.

Inspect `model.function.tree` in the report. The learned tests ask
whether the first byte is zero, then compare the full `usize` position
against each context channel plus its own offset. The decoder initializes
both channels from the root state, then copies the previous pair.

## Check unseen trees

The [contract](src/tree.spec.mkt) ensures the output length stays within
the supplied budget. The separate `core-identity-v1` proof checks identical
executable Core for all well-typed inputs with the same allocation outcomes.

For a finite proof, replace `--prove-equivalent all` with
`--prove-equivalent "$pkg/domain.json"` and use a new output directory.
The [domain](domain.json) covers all 36 ordered trees with one or two
nodes and readings drawn independently from `[0, 144]`. Applying budgets
of 0, 2, 299 and 520 gives 144 cases, all absent from training. The
interpreter compares the lengths and contents of 17,939 pairs. This
proof covers those cases with successful allocation.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree.json"
sh "$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree-all.json"
```

The [driver](benchmark.sh) checks all 65,536 possible leaves with a
budget of 520. Its oracle computes both deadlines directly and constructs
the expected vector by repetition. Both implementations also run on a
64 KiB worker stack with trees up to 262,144 levels deep. The eight
timing workloads include 172 trees and return up to 512 pairs. Reports
preserve 16 timing pairs per workload, with randomized order. A ratio
above one favors the fitted function.

The repeated row allows the `indexed-function` optimization to calculate
both stopping positions once and reserve the shorter run, capped by the
budget. That allocation schedule differs from the teacher's incremental
reservations. Inspect `fit.attempts` in each report to see which candidates
passed the requested proof and reached native timing.

The [graph example](../learn-function-graph/README.md) uses one learned
threshold on a pooled signal.

## Check allocation failures

The [failure domain](failures.json) uses one node and budgets of 0, 2,
5 and 260. It covers 36 inputs, 36 unseen in training, and 132 reachable
paths. The teacher returns an empty vector if a growth request fails.
One large reservation can avoid a later failure, changing this result.
The checker rejects that candidate before native timing. Use
`--prove-equivalent "$pkg/failures.json"` in the learn command or run

```sh
sh "$pkg/benchmark.sh" --failures --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree-failures.json"
```

The proof explores allocator answers in the interpreter. The timing
workloads use normal native allocation. The
[retry benchmark](../learn-allocations/README.md) also injects failures
into the native allocator.

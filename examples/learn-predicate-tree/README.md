# Learn two stopping conditions on a tree

The [teacher](src/tree.mkt) adds supply and demand across a binary tree,
clipping each total to 255. It emits a pair while supply is above two
and demand is below nine. After each emission supply drops by one and
demand rises by one. The final `steps` argument is a hard upper bound.

| Initial totals | Budget | Returned pairs | Why emission ends |
| --- | ---: | --- | --- |
| `[4, 2]` | 5 | `[[4, 2], [3, 3]]` | Supply reaches 2 |
| `[9, 7]` | 5 | `[[9, 7], [8, 8]]` | Demand reaches 9 |
| `[9, 7]` | 1 | `[[9, 7]]` | The budget runs out |
| `[11, 9]` | 4 | `[]` | Demand starts at 9 |

A root with readings `[3, 2]` and one child with readings `[6, 5]`
starts at the same totals as the second example. The model returns
at most nine pairs, even for a very deep tree or a large budget.

## Train and replay

Run from the repository root with the Makoto 0.2 toolchain, Clang and `jq`.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-predicate-tree
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item tree::labels --as tree::both --architecture fold \
    --hidden-width 2 --inputs "$pkg/inputs.json" \
    --output-length predicate --max-error 0 --selection native \
    --prove-equivalent all-success --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [26 training inputs](inputs.json) provide trees and budgets. The
teacher returns 58 pairs across the examples, with ten empty results.
The learner obtains the stopping decisions from the observed sequences
and limits. It receives no labels on the tree nodes.

Inspect `model.predicate.tree` in the report. The decision tree tests
whether demand has reached nine or supply has dropped to two or less.
A true leaf stops generation before the current pair is emitted. Both
transitions read the previous pair and apply biases of −1 and +1.

## What the proof covers

The [contract](src/tree.spec.mkt) bounds the vector length by the step
budget. The separate `all-success` proof compares returned values for all
well-typed trees and step limits, **assuming all reservations succeed
in both executions**. The teacher reserves space for eight pairs up front.
The learned implementation grows its output as needed. The
`core-reserve-v1` checker accounts for the different reservation sites.
This check excludes allocation failures and spare capacity. A strict
`--prove-equivalent all` request fails on this example.

For a finite proof, replace `--prove-equivalent all-success` with
`--prove-equivalent "$pkg/domain.json"` and choose a fresh output
directory. The [domain](domain.json) covers all 528 ordered binary
trees of one or two nodes with both readings independently chosen
from `[2, 3, 8, 9]`. Each is checked at budgets 0, 2 and 17. All 1,584
input combinations are absent from training. The interpreter compares
lengths, order and the contents of 777 pairs under successful allocation.
This proof applies only to the enumerated inputs.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree.json"
sh "$pkg/benchmark.sh" --all-success --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree-success.json"
```

The [Makoto validator](../learn-fold/bench/src/validation.mkt) checks
both branches of the stopping predicate. The launcher replays the proof.
The [native driver](benchmark.sh) checks all 65,536 leaves at a budget
of 257. It calculates the two distances to the stopping boundaries and
uses the smaller distance, capped by the budget, to determine how many
rows to expect.

Eight timing workloads include 172 trees. Both functions also run on
a 64 KiB worker stack with trees up to 262,144 levels deep. Reports
preserve 16 randomized timing pairs per workload. Measurements include
allocation, length checks, copying and freeing the vectors. Ratios above
one favor the learned implementation. See the
[graph example](../learn-predicate-graph/README.md) for a predicate
with two distinct stopping values on a single channel.

### Supply the stopping condition

The driver's `--stop-predicate` flag runs the same workloads with
`kamotsu learn --stop-predicate tree::finished`. In a temporary copy of
the package, it moves the teacher's inline condition into this pure
Makoto function.

```makoto
fn finished(a: u8, b: u8, x: u8, y: u8, k: usize) -> bool {
    if 9u8 <= b { true } else { a <= 2u8 }
}
```

The teacher and the fitted loop call `finished(a, b, have, want, k)`
before each emission. The first two arguments are the current pair,
the next two are the original tree totals, and the last is the
zero-based position. This rule only needs the current pair. The
[custom graph example](../learn-custom-stop/README.md) uses the full
position to distinguish indices over 255.

```sh
sh "$pkg/benchmark.sh" --stop-predicate --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree-function.json"
sh "$pkg/benchmark.sh" --stop-predicate --all-success \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
    --report "$out/tree-function-success.json"
```

The reports name the function in `model.predicate.function`. The
benchmark still checks every leaf against the independent distance
formula. It skips the separate decision tree check because the
predicate is supplied.

# Learn a countdown with two stopping values

With readings `[5, 2]` and two edges from 0 to 1, the pooled signal is
10. A budget of five steps produces `[10, 9, 8]`. The decoder stops
before emitting 7. A starting value of 6 gives `[6, 5, 4]`, stopping
before 3. Starting at 3 or 7 yields an empty vector.

These two markers make a single threshold insufficient. **Starting below
three** never reaches either marker. The value decreases to zero and stays
there until the budget runs out. A starting value of 2 with a budget of
four produces `[2, 1, 0, 0]`. Choose a finite budget suitable for the
memory available to store the returned `Vec<u8>`.

## Train and replay

Run from the repository root with the Makoto 0.2 toolchain, Clang and jq.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-predicate-graph
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length predicate --max-error 0 --selection native \
    --prove-equivalent all-success --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [24 training cases](inputs.json) supply graphs and budgets. The
[teacher](src/flow.mkt) sums messages at each vertex, clips each sum to
255, then adds the vertex states and clips again. Running it on these
inputs produces 862 output bytes, with three empty results.

Read `model.predicate.tree` in the fit report. The learned decision tree
asks whether the current byte equals 7 or 3 **before** each emission.
The transition in `model.decoder` subtracts one from the last output,
clipping at zero. Hitting the step limit alone gives no evidence about
whether the next byte would have satisfied the predicate.

## What the proof covers

The [contract](src/flow.spec.mkt) limits the output length to `steps`.
The separate `all-success` check proves that returned values agree on all
well-typed inputs **when every reservation in both executions succeeds**.
It covers row order and contents. It excludes allocation failures and
the vector's spare capacity.

The teacher reserves space for eight bytes up front. The learned loop
grows its output as needed. The `core-reserve-v1` checker accounts for
this difference. A strict `--prove-equivalent all` request fails on this
example. For instance, when the starting value is 10, failing the second
allocation can leave the teacher able to return three bytes while the
learned function returns an empty vector.

To compare implementations over a finite domain, replace
`--prove-equivalent all-success` with
`--prove-equivalent "$pkg/domain.json"` and use a fresh output directory.
The [domain](domain.json) covers all 540 graphs with one or two vertices,
readings in `[1, 3, 4, 7, 8]` and up to two ordered directed edges.
It includes self-loops and duplicate edges. Applying budgets of 0, 2
and 17 gives 1,620 cases, all absent from training. The interpreter
compares lengths and all 4,043 output bytes under successful allocation.
This proof only covers the enumerated cases.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph.json"
sh "$pkg/benchmark.sh" --all-success --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph-success.json"
```

The [shared checks](../learn-sequence-graph/bench/src/coverage.mkt) evaluate the reported decision tree for
all 256 possible bytes and replay the proof. The [native driver](benchmark.sh)
checks 65,536 pairs of senders and eight malformed or oversized inputs.
It computes each expected output by picking the highest reachable marker
and constructing a descending range, with zero padding below three.

The eight timing workloads cover 128 graphs and outputs of up to 131,073
bytes. Reports preserve 16 randomized timing pairs per workload. Each
measurement includes allocation, length checks, copying and freeing the
vector. Ratios above one favor the learned implementation. See the
[tree example](../learn-predicate-tree/README.md) for a predicate across
two channels.

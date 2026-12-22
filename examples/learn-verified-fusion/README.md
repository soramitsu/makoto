# All-input graph and recursive tree comparisons

The [Makoto library](src/model.mkt) contains two pairs of complete models.
Each returns a variable-length `Vec<[u8;2]>`. Kamotsu compares the public
entry points, including their reachable helper functions. The inputs do
not come from a finite training or test domain.

| Entry points | What constitutes one site |
| --- | --- |
| `graph_full` and `graph_fast` | A destination holding the clipped sum of its senders' bytes |
| `tree_full` and `tree_fast` | A root holding the clipped sum of its own and its descendants' bytes |

For a directed graph, supply 1 to 4,096 nodes, at most 4,096 edges and
equal-length lists of valid source and destination indices. A forest
has 1 to 4,096 roots. Each [Tree](src/model.spec.mkt) has a byte and two
optional boxed children. The same recursive visit with `u64::MAX` fuel
runs on both paths. It can skip a subtree after its parent's partial sum
reaches 255. Invalid shapes, a zero budget and a refused reservation
produce an empty vector.

Each result row holds total intensity `a` and the number of nonzero
sites `b`, independently clipped to 255. The count is
`min(steps, 263 + 3*a + 2*b)`. For example, two messages of value 5
going to the same destination produce `[10,1]`. Splitting them between
two destinations produces `[10,2]`.

## What changes in the proof

`two_pass` sums the intensities and counts active sites in separate
loops. `one_pass` computes the same two reductions together. Each
accumulator fits in a `u32` since even 4,096 times 255 fits. Both
variants clip once per channel. Both bypass pooling for single edges
or roots, and graph readout ends at the greatest destination index plus
one. The untouched tail consists entirely of zeroes.

The forest keeps at most 255 positive root totals. Zeroes contribute
nothing to either sum. With 255 positive roots the intensity is at least
255 too, so visiting more roots cannot affect either output. A checked
invariant states that every stored root is positive. A forest with late
nonzero values can require visiting every root.

Review `equivalence` in each emitted `learn.json`. The two executable
digests differ. `core-fusion-v1` reconstructs one two-loop fusion with
two accumulators, and the claim includes equal owned results for
matching allocation outcomes. Output allocation and emission are
shared. This comparison proves equality relative to the full model.
The recursive visitor, root compaction, destination truncation and allocation strategy
are common code, so the comparison does not independently certify those
algorithms against another teacher. For a direct check of the
two-channel pruning rule see [the joint visitor](../learn-verified-boxed/README.md).

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-verified-fusion
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

for kind in graph tree; do
    kamotsu --package "$out/lib" learn --compare \
        --item "model::${kind}_full" --as "model::${kind}_fast" \
        --prove-equivalent all --out "$out/$kind"
    kamotsu --package "$out/$kind" learn --check-equivalence
done

b="$out/lib/bench"
bin="$b/target/release/strictbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The [benchmark](bench/src/main.mkt) first checks every byte at budgets
zero, the timed budget, and just below, at and above the natural stop.
It constructs the graphs and boxed forests outside the clock and
includes result allocation and release in the timings. The eight-edge
case touches low destinations. The nine-edge case touches the last
destination, so the scan must cover all 4,096 sites. The 4,095-root
case has a single positive leaf at the end. Each shape runs
16 pairs with alternating order. Use the median of the paired
`full_ms / fast_ms` ratios. The one-site paths are shared controls.

## Check a rejection

In a disposable copy, change only the `one_pass` activity threshold
from `x[i] > 0` to `x[i] > 1`. Repeat the comparisons using fresh output
paths. Both must fail with `K0603` even though the ordinary source
examples pass. Separately, change `accumulators` from 2 to 3 in a copy
of a valid report. Replay must reject the changed claim.

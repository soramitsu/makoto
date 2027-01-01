# Learn a three-channel handoff

The [teacher](src/handoff.mkt) adds each sender’s reading to the bonus on
its edge, sums the messages and clips the total to 255. That total is the
length of the sequence and the initial value in the first channel. The
other two channels start at zero.

On each turn the first two channels exchange their previous values. The
third channel takes the previous first value plus the new turn number,
clipped to 255. A single self-edge from a vertex reading 1 with a bonus
of 2 gives the following result.

| Turn | First | Second | Third |
| ---: | ---: | ---: | ---: |
| 0 | 3 | 0 | 0 |
| 1 | 0 | 3 | 4 |
| 2 | 3 | 0 | 2 |

The [training file](inputs.json) supplies eleven graphs. The teacher
provides the lengths and 780 rows of supervision. In particular, two
graphs have the same reading of 2 and different edge bonuses. An encoder
that ignores the edge feature cannot fit both.

## Train and replay

Run from the repository root with Clang, jq and the Makoto toolchain.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
pkg=examples/learn-sequence-switch
"$tools/kamotsu" --package "$pkg" learn \
    --item handoff::play --as handoff::preview --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length sequence --max-error 0 --selection native \
    --prove-equivalent "$pkg/domain.json" --out "$out/model"
"$tools/kamotsu" --package "$out/model" learn --check-equivalence
"$tools/kamotsu" --package "$out/model" test --native
cat "$out/model/learn.json"
```

In `model.decoder.transition`, the five coefficients address the graph
context, the previous three bytes and the new turn number, in that order.
The third head has weights `[0, 1, 0, 0, 1]` and zero bias. Applying the
first head in place would erase the value needed by the third.

The [proof domain](domain.json) contains every directed graph with one
or two vertices, zero to two ordered edges and all vertex readings and
edge bonuses in `[0, 3]`. Of the 306 graphs, 305 are absent from training.
The finite proof checks 1,692 rows under successful allocation. It covers
only that domain. For an all-input proof across different scalar expressions,
see the [graph countdown](../learn-sequence-graph/README.md) and
[tree decoder](../learn-sequence-tree/README.md).

## Native optimization

When the learned channel exchange repeats after two turns and the
position-dependent value never feeds back, the optimizer can calculate
both rows of a pair directly. It checks that the first row matches the
even-turn formula, clips the position sum and handles an odd final row.
Native selection times this version with fused pooling alongside the
ordinary recurrence. Very short sequences may see little benefit.

## Native benchmark

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/switch.json"
```

The [driver](benchmark.sh) checks both compiled functions against a
closed-form calculation for every pairing of a byte-valued vertex and
a self-edge bonus. It then times the entire proof domain and four output
sizes using 16 randomized pairs per workload. Timing includes allocation,
length checks, copying and freeing. The JSON preserves every pair.

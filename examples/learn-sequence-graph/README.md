# Generate a countdown from a graph

A single vertex with reading 8 and a self-loop produces
`[8, 7, 6, 5, 4, 3, 2, 1]`. Removing the edge produces `[]`. With two
edges from vertex 0 to vertex 1 and readings `[2, 9]`, the answer is
`[4, 3, 2, 1]`. Both edges carry the reading 2.

The [teacher](src/flow.mkt) sums messages at each destination, clips each
sum to a byte, then sums the vertex states and clips again. The resulting
byte sets both the sequence length and its first value. Each later value
is the previous value minus one. A graph can generate up to 255 distinct
values regardless of how many vertices it has.

## Learn and replay

Run from the repository root with the Makoto 0.2 toolchain, Clang and jq.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-sequence-graph
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length sequence --max-error 0 --selection native \
    --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [16 training inputs](inputs.json) provide just the graphs. The learner
runs the teacher to obtain 921 output bytes, including three cases that
return empty vectors. In `model.decoder`, the length and initial heads
both select the pooled context. The transition has weights `[0, 1, 0]` on
the context, previous byte and row index, with a bias of −1.

## What the proof covers

The [contract](src/flow.spec.mkt) requires an empty result on empty
input. Replaying `--prove-equivalent all` additionally checks the teacher
against the learned function on every well-typed input with matching
allocation outcomes. The two executable Core digests differ. The
`core-scalar-v1` checker can match both `sum >= 256` and `255 < sum` to
`sum > 255` for these integer sums. It checks the remaining operations
too, including the bounds checks and vector allocation.

To compare implementations with different loops, repeat the fit using
`--prove-equivalent "$pkg/domain.json"` and a fresh output directory. The
[finite domain](domain.json) covers one or two vertices with readings
from `[0, 1, 3, 8]` and up to two ordered directed edges. Self-loops and
repeated edges are included. Among the 348 inputs, 343 are absent from
training. The interpreter checks lengths, order and all 1,764 bytes on
this domain under successful allocation.

One candidate pools nonnegative messages directly, avoiding the array of
4,096 destination totals. This works because clipping a sum of nonnegative
values at 255 gives the same result if each subtotal is clipped first.
The candidate keeps a 32-bit total until the loop ends. Its loop
invariant bounds that total by 255 times the number of edges seen so
far. At most 4,096 edges enter the loop, so no addition can overflow.
The finite proof alone makes no claim outside the enumerated domain.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph.json"
sh "$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph-all.json"
```

The [driver](benchmark.sh) checks all 65,536 combinations of two
byte-valued senders and eight invalid or oversized inputs, including an
invalid destination after saturation. It then times both implementations
on 256 graphs across eight workloads with up to 4,096 vertices and 4,096
edges. An independent calculation checks the length and every output
byte. Each timed batch includes allocation, length checks, copying and
freeing the vectors.

The [Makoto driver](bench/README.md) also checks training lengths and
finite coverage. See the [tree example](../learn-sequence-tree/README.md)
for a decoder with two output channels. The reports include
proof replay time, the selected implementation and 16 randomized timing
pairs per workload. A median teacher-to-candidate time ratio above one
indicates a faster learned function.

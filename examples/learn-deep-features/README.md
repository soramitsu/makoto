# Learn an eight-hop relay with node and edge features

The [relay](src/relays.mkt) combines the four channels from the
[two-hop example](../learn-features/README.md) with eight synchronous
rounds of message passing. Every node starts at `base + 2 × extra`.
Every edge adds `2 × gain − loss` to its sender's previous state.
Each node then sums its incoming messages. The initial value, each
message and each updated state are clipped separately to 0–255.

The first two of the [48 training chains](graphs.json) differ only at
vertex 0. The queried vertex is eight edges away. It returns 40 on one
chain and 136 on the other. A seven-hop model sees identical inputs at
the root. Other chains vary both node readings and place the gain and
loss on different edges.

## Train and test

Run from the repository root with Clang available.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-deep-features learn \
  --item relays::signal --as relays::preview --architecture gnn --hops 8 \
  --max-error 0 --selection native --inputs examples/learn-deep-features/graphs.json \
  --out "$out/fit"
cat "$out/fit/learn.json" "$out/fit/src/relays.mkt"
"$tools/kamotsu" --package "$out/fit" test --native
```

Look for `node_weights` of `[1, 2]`, `edge_weights` of `[2, -1]` and eight
layers that take the sum of incoming messages. The
[specification](src/relays.spec.mkt) includes a self-loop that starts at
21 and gains 4 per round, yielding 53. Another starts at 280, clips to
255 and loses 5 per round, yielding 215. The sealed contract constrains
input handling and leaves the general prediction open.

## Benchmark unseen graphs

The [Makoto workload](../learn-graph/bench/src/main.mkt) generates the input graphs and
reference outputs. The launcher requires a POSIX shell, Clang and `jq`.

```sh
examples/learn-deep-features/benchmark.sh \
  --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
  --report "$out/relays.json"
```

The [benchmark](benchmark.sh) checks the seven-hop rejection, refits
eight layers and verifies the selected native timing from the raw pairs.
Native selection times a standard implementation and a version that
accumulates directly into alternating byte buffers. The latter is valid
because the clipped messages are nonnegative and every intermediate
update is a simple sum. Look for `saturating-scatter` in the report.
It checks the seven examples, 12 invalid inputs and 160 unseen graphs.
These include cycles, parallel edges, self-loops and chords on 9, 64, 65,
256 and 4,096 vertices. The [timing harness](../learn-graph/bench/timer.c)
checks both compiled functions against the reference bytes after each
batch, outside the timed interval.

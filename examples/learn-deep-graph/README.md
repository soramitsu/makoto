# Learn a function of eight-edge walks

The [teacher](src/walks.mkt) adds the starting readings of every walk of
length seven or eight ending at a chosen vertex. The result saturates at
255. Walks can revisit vertices, and parallel edges count separately.

In the first two [training graphs](graphs.json), vertex 8 is the root of
a directed chain from 0 to 8. Vertex 1 stores 28 and vertex 0 stores
either 7 or 103. The answers are 35 and 131. With at most seven rounds
the root sees identical readings in both graphs. An eighth round brings
the reading from vertex 0 into range.

## Train and inspect the layers

Run from the repository root with Clang available.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-deep-graph learn \
    --item walks::signal --as walks::preview --max-error 0 \
    --inputs examples/learn-deep-graph/graphs.json \
    --architecture gnn --hops 8 --selection native --out "$out/fit"
cat "$out/fit/learn.json" "$out/fit/src/walks.mkt"
"$tools/kamotsu" --package "$out/fit" test --native
```

For these 24 graphs, the learned network sums incoming values at each
vertex for seven rounds. Its final layer adds the vertex's previous
value to the incoming sum. Every round reads the same previous state
and clips results to a byte. Since all contributions are nonnegative,
clipping earlier gives the same answer as clipping the final total.
The fitter uses the root labels alone. During search it traverses edges
backwards once to find the vertices that can affect each root. This
saves work for each candidate, especially on sparse graphs.

The [sealed specification](src/walks.spec.mkt) covers invalid roots,
mismatched lengths, oversized graphs and empty edge lists. The generated
code also delegates invalid endpoints to the teacher. Exact agreement
on general walks is checked empirically by the benchmark.

## Store two distances per vertex

Repeat the training command with `--hidden-width 2` and a fresh
`--out "$out/two"`. The same single input reading now initializes
two hidden values, `[reading, 0]`. Each round sums incoming first
values into the first channel. The second channel copies the previous
first value at that vertex. The learned matrices are

```text
own      = [[0, 0], [1, 0]]
incoming = [[1, 0], [0, 0]]
readout  = [1, 1]
```

After eight rounds, the first channel holds the contribution from
eight-edge walks and the second holds the contribution from seven-edge
walks. Summing and clipping gives the same answer as the scalar model.
The [supply example](../learn-hidden/README.md) shows a task where
the scalar model misses the requested error budget.

## Compare all widths under a loose error budget

For a stress test of native selection, let every trained model pass
the observation error filter. This is deliberately too loose to
establish accuracy. The contract still requires a zero result when the
edge list is empty.

```sh
"$tools/kamotsu" --package examples/learn-deep-graph learn \
    --item walks::signal --as walks::preview --max-error 255 \
    --inputs examples/learn-deep-graph/graphs.json \
    --architecture auto --hops 8 --hidden-width auto \
    --selection native --out "$out/compare"
cat "$out/compare/learn.json"
```

Compare `model.trials` with `attempts` using the trial rank.
The 16 verification attempts include the lowest-error fit at each
width, even when many cheaper proposals qualify. Only verified
implementations receive native timings. Use the zero-error command
above for the accuracy benchmark.

## Check and benchmark unseen graphs

The [Makoto workload](../learn-graph/bench/src/main.mkt) generates the input graphs and
reference outputs. The launcher requires a POSIX shell, Clang and `jq`.

```sh
examples/learn-deep-graph/benchmark.sh \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
    --report "$out/walks.json"
```

The [driver](benchmark.sh) requires a seven-hop fit to fail the zero-error
budget, trains both eight-hop networks and recomputes each selected timing
from the raw native pairs. It checks the seven contract examples, including
four unseen preview answers, before comparing both compiled functions with
an independent walk count. This calculation starts at the root, counts
walks backwards and multiplies the counts by the starting readings.
All terms are nonnegative, so clipping the counts at 255 preserves
the final byte. The report stores the width-two fit
and timing pairs under `two_channels`. For width one, selection also
times `saturating-scatter`, which computes each intermediate byte state
as the messages arrive and skips a separate update loop.

Each size from 9 to 4,096 vertices uses 32 unseen graphs, including
permuted rings, parallel edges, extra branches and roots without incoming
edges. The benchmark shares a [batch harness](../learn-graph/bench.c)
with the two-hop example. The default run balances execution order
across 16 timed pairs. The report includes learning and verification
time separately from native inference. The teacher clears a 4,096-byte
array each round, while the preview uses smaller buffers on graphs with
at most 64 vertices. This difference matters most on small inputs.

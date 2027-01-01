# Keep two hidden values at each vertex

The [supply example](src/balance.mkt) follows deliveries and requests over
two rounds of a directed graph. A vertex begins with a pair of bytes,
`[supply, demand]`. Each edge adds its `[delivery, request]` to its
sender's previous pair. A receiver sums all incoming pairs. Each message
and each sum is clipped independently to 0–255 in each channel. The final
answer is the remaining supply at the root, floored at zero.

Why keep two values until the last step? Consider the third and fourth
[training graphs](graphs.json). Both start with 20 units of spare supply.
Both edges see identical deliveries and requests across the two graphs.

| Initial supply and demand | After adding [30, 5] | After adding [20, 2] | Final surplus |
| --- | --- | --- | ---: |
| [40, 20] | [70, 25] | [90, 27] | 63 |
| [240, 220] | [255, 225] | [255, 227] | 28 |

An early subtraction loses the information needed to tell when supply
reaches 255. The learner sees just the final surplus for each graph.

## Train

Run from the repository root with Clang available.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-hidden learn \
    --item balance::signal --as balance::preview --architecture gnn \
    --hops 2 --hidden-width 2 --selection native --max-error 0 \
    --inputs examples/learn-hidden/graphs.json --out "$out/balance"
cat "$out/balance/learn.json" "$out/balance/src/balance.mkt"
"$tools/kamotsu" --package "$out/balance" test --native
```

Inspect the model in `learn.json`. At width two, both projections and the
incoming matrix in each layer are the identity. The self matrices are
zero. The readout weights `[1, -1]` perform subtraction at the end.
The [specification](src/balance.spec.mkt) constrains invalid shapes and
empty edge lists. Check ordinary predictions independently.

For another training run, choose a fresh output path. Set `--hidden-width 1`
to see the scalar fit fail the zero-error budget. Omit the option to widen
when necessary, or use `--hidden-width auto` to try all four widths and
benchmark those that meet the budget. The [walk counter](../learn-deep-graph/README.md)
shows how a second hidden channel can also help with a single input channel.

## Benchmark

The [Makoto workload](../learn-graph/bench/src/main.mkt) generates the input graphs and
reference outputs. The launcher requires a POSIX shell, Clang and `jq`.

```sh
examples/learn-hidden/benchmark.sh \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
    --report "$out/balance.json"
```

The [driver](benchmark.sh) checks scalar rejection and learns widths two,
three and four. It recomputes the winner from raw native timing pairs.
For each width it times a standard implementation and one that handles
short edge lists by gathering the needed messages directly. The winner
can vary by machine and workload.

The driver then checks all seven contract examples, 12 malformed or
oversized inputs and 224 unseen graphs against an independent Makoto
calculation. It varies vertex count from 8 to 4,096 and covers both sides
of the 16-edge and 64-vertex thresholds. The [C harness](../learn-features/bench.c)
shares the same slice layout as the attributed graph example. Result
comparison and fixture construction are outside the timed batches.

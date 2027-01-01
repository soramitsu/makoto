# Learn several outputs from the same graph

The [flow package](src/flow.mkt) propagates supply and demand along directed
edges for two rounds. Each edge adds a delivery and a request. Each round
uses the states from the previous round, sums incoming messages and clips
the two totals independently to 255.

Try the third graph in [nodes.json](nodes.json). Vertex 0 starts with
`[40, 20]`. Edge 0 → 1 adds `[30, 5]` and edge 1 → 2 adds `[20, 2]`.
After two rounds, vertex 2 has `[90, 27]`. The same computation also gives
`[0, 0]` at vertex 0 and `[30, 5]` at vertex 1.

| Teacher | Target | Result |
| --- | --- | --- |
| `flow::at` | `flow::preview` | `[u8; 2]` for a supplied root |
| `flow::nodes` | `flow::all` | [Totals](src/flow.spec.mkt) with arrays `have` and `want` for all vertices |
| `flow::incoming` | `flow::amounts` | One array of incoming supply totals after a single round without edge features |

The per-node functions omit the root argument. Vertex indices select
array positions. A graph may have 1 to 64 vertices in this example.
Unused slots must be zero. All output channels share one traversal
per round. The [learning guide](../../docs/learn.md#predict-multiple-values-or-every-vertex)
covers the input formats and supported return types.

## Fit and verify all three functions

Run from the repository root. Each fit writes a separate package.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
pkg=examples/learn-outputs

"$tools/kamotsu" --package "$pkg" learn --item flow::at --as flow::preview \
    --architecture gnn --hops 2 --inputs examples/learn-hidden/graphs.json \
    --selection native --max-error 0 --out "$out/root"
"$tools/kamotsu" --package "$pkg" learn --item flow::nodes --as flow::all \
    --architecture gnn --hops 2 --inputs "$pkg/nodes.json" \
    --selection native --max-error 0 --out "$out/nodes"
"$tools/kamotsu" --package "$pkg" learn --item flow::incoming --as flow::amounts \
    --architecture gnn --hops 1 --samples 32 \
    --selection native --max-error 0 --out "$out/incoming"
for fit in root nodes incoming; do
    "$tools/kamotsu" --package "$out/$fit" test --native || break
done
cat "$out/nodes/src/flow.mkt" "$out/nodes/learn.json"
```

Look for `output_scope`, `output_channels` and the readout matrix under
`model`. Check `validation.exact_coordinates` for the number of matching
active bytes. Zero training error is a sample result. Proof replay checks
the [sealed contracts](src/flow.spec.mkt).

## Benchmark

The [Makoto workload](../learn-graph/bench/src/main.mkt) generates the input graphs and
reference outputs. The launcher requires a POSIX shell, Clang and `jq`.

The extra checks below use the [bootstrap compiler](../../README.md#rebuilding-a-compiler-in-makoto)
at `target/toolchain/makoto-seed`.

```sh
"$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/outputs.json"
sh toolchain/learn/hidden-check.sh target/toolchain/makoto-seed
```

The [driver](benchmark.sh) fits all three models, runs native tests,
checks 23 fallback cases and compares every byte against an independent
calculation on 640 held-out graphs. The 20 workloads vary graph size
and density, including empty edge lists and 4,096 edges. The report
records 16 timing pairs per workload. Compare `small-graph-gather` or
`direct-output-scatter` with the standard candidate under `attempts`
to separate the effect of the optimization from the comparison with
the original teacher.

The [self-hosted benchmark](../../toolchain/learn/structured_outputs.mkt)
fits three readouts on 32 rings and checks the root and every vertex of
a held-out ring with 4,096 vertices.

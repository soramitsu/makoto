# Return one output row for each graph vertex

This [graph package](src/flow.mkt) returns owned vectors. The number of
vertices controls the result length. The two signatures share the same
graph encoders as the [fixed-array example](../learn-outputs/README.md).

| Teacher | Target | Result |
| --- | --- | --- |
| `flow::nodes` | `flow::all` | `Vec<[u8; 2]>` containing supply and demand after two rounds |
| `flow::incoming` | `flow::amounts` | `Vec<u8>` containing incoming supply after one round |

For example, in the third graph from [nodes.json](../learn-outputs/nodes.json),
vertex 0 has readings 40 and 20. The first edge adds 30 and 5, the second
adds 20 and 2. The final result in vertex order is exactly
`[[0, 0], [30, 5], [90, 27]]`. Vertices with no incoming messages still
get a row. A graph without edges produces one zero row per vertex.

## Fit and verify

Run from the repository root.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
pkg=examples/learn-variable-graph
"$tools/kamotsu" --package "$pkg" learn --item flow::nodes --as flow::all \
    --architecture gnn --hops 2 --inputs examples/learn-outputs/nodes.json \
    --selection native --max-error 0 --out "$out/all"
"$tools/kamotsu" --package "$pkg" learn --item flow::incoming --as flow::amounts \
    --architecture gnn --hops 1 --samples 32 \
    --selection native --max-error 0 --out "$out/amounts"
"$tools/kamotsu" --package "$out/all" test --native
"$tools/kamotsu" --package "$out/amounts" test --native
cat "$out/all/learn.json"
```

A training row has 1 to 4,096 vertices and up to 4,096 directed edges.
Omit the root index. Training checks every coordinate and rejects a
teacher that returns a different number of rows. At inference, malformed
inputs and sizes outside the model's limits go to the original function.
In this package malformed inputs and allocation failures return an empty
vector. The [manifest](Kamotsu.toml) enables allocation and the
[contracts](src/flow.spec.mkt) declare `uses alloc`.

Check `model.variable_length`, `model.output_channels` and
`validation.exact_coordinates`. Native selection measures the standard
implementation and a variant with smaller work arrays for up to 64
vertices. For eligible sums it writes directly into byte buffers and
can copy a single active prefix into the result.

## Benchmark

The [Makoto workload](../learn-graph/bench/src/main.mkt) generates the input graphs and
reference outputs. The launcher requires a POSIX shell, Clang and `jq`.

The extra checks below use the [bootstrap compiler](../../README.md#rebuilding-a-compiler-in-makoto)
at `target/toolchain/makoto-seed`.

```sh
"$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/variable-graph.json"
sh toolchain/learn/training/output_checks/check.sh target/toolchain/makoto-seed \
    "$tools/kamotsu" owned-nodes owned-incoming fallible root each both record
sh toolchain/learn/training/families-check.sh target/toolchain/makoto-seed "$tools/kamotsu"
```

The [driver](benchmark.sh) checks the length and contents against an
independent calculation, including graphs with no edges, mixed sizes,
parallel edges, self-loops and 4,096 vertices. It records 16 native
timing pairs per workload. Each call constructs an owned result which
the [C harness](bench.c) consumes and frees.

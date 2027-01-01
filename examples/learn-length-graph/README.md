# Learn which graph vertices emit a result

The [teacher](src/flow.mkt) adds the readings on all incoming edges and
clips each total to 255. A vertex emits its total only when its **own**
reading is at least five. The result is a `Vec<u8>` in vertex order.

For readings `[4, 5, 9]`, two edges from 0 to 1 and one from 2 to 0
produce `[8, 0]`. Vertex 0 sends its reading twice but emits no row.
Vertex 2 emits a zero because it has no incoming edges. Changing the
readings to `[4, 4, 0]` produces `[]` with exactly the same graph shape.

## Fit and check

Run from the repository root with Clang available.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-length-graph
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length learned --max-error 0 --selection native \
    --prove-equivalent "$pkg/domain.json" --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [16 training graphs](inputs.json) have 53 vertices and 32 output rows.
The training file contains no lengths or per-vertex labels. Look for
`model.emission` in the report. It selects feature 0, with zero rows
below five and one row at or above five.

The [equivalence domain](domain.json) includes every graph with one
through three vertices, readings drawn from `[0, 4, 5, 9]`, and zero or
one directed edge, including self-loops. That gives 8 + 80 + 640 = 728
inputs. The check compares individual vector lengths, row order and values
during ordinary interpreter execution. The conclusion is limited to this
domain and excludes allocation failures. The [source contract](src/flow.spec.mkt)
also requires an empty result on empty input.

## Check all well-typed inputs

Repeat the learn command with `--prove-equivalent all` and a fresh output
directory. This requires exact equality of the canonical executable Core,
including the helper bodies, vector operations and control flow. Local
names and source locations may differ. Both executions must have the
same allocation outcomes. A faster implementation can fail this stricter
check even when it matches every input in the finite domain.

## Native benchmark

The [Makoto workload](../learn-graph/bench/src/main.mkt) generates the input graphs and
reference outputs. The launcher requires a POSIX shell, Clang and `jq`.

```sh
"$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph.json"
"$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph-all.json"
```

The [driver](benchmark.sh) checks the fit, replays the proof and times
both release implementations against a separate calculation. The nine
workloads include 288 graphs with mixed output lengths, duplicate edges,
saturation and up to 4,096 vertices and 4,096 edges. Seven additional
cases exercise empty, malformed or oversized inputs. Each timing includes
constructing, checking the length of, copying and freeing the vector.
The report keeps all 16 timing pairs per workload and records proof
replay time separately.

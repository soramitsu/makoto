# Stop at a full-width position

For a single node with value 1 and a self-loop, a budget of 259
produces **258 copies of 1**. The decoder continues at position 2
and stops at position 258. Both positions have the same low byte, and
the row and context are identical. A predicate that sees just those
three bytes cannot tell the two positions apart.

Supply a pure function in the [teacher's module](src/flow.mkt) to
make this decision. The generated code calls it before emitting each
row, passing the current byte, the pooled graph context and the full
zero-based position in that order.

```makoto
fn halt(a: u8, context: u8, k: usize) -> bool {
    k >= (context as usize) + 257usize || a == 0
}
```

One message-passing step adds sender values at each destination.
The encoder clips each sum to 255, adds the vertex states and clips
again to get `context`. When `context` is positive, the result contains
`min(steps, 257 + context)` copies of that value. For example, two edges
from node 0 to node 1 with readings `[5, 2]` give a context of 10.
Three steps produce `[10, 10, 10]` and 600 steps produce 267 copies of
10. A zero context, an invalid graph or a failed reservation returns
an empty vector.

## Train and replay

Run from the repository root with Clang available.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-custom-stop
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length predicate --stop-predicate flow::halt \
    --max-error 0 --selection native --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [16 training inputs](inputs.json) yield 2,404 bytes and three empty
vectors. In the report, `model.predicate.function` names the supplied
stopping rule and `model.predicate.index` records `usize`. The learned
decoder in `model.decoder` initializes the row from the context, then
copies its previous output at each step. The caller's `steps` remains
a hard limit even if the predicate always returns false.

The [contract](src/flow.spec.mkt) bounds the output length by `steps`.
The separate strict proof checks executable Core identity, including
the predicate call, for all well-typed inputs with the same allocation
outcomes. The fit report records this as `core-identity-v1`.

For an exhaustive interpreter comparison, replace `--prove-equivalent all`
with `--prove-equivalent "$pkg/domain.json"` and use a fresh output directory.
The [domain](domain.json) covers 51 graphs with one or two vertices,
readings in `[0, 2, 255]` and at most one directed edge. Budgets of
0, 3, 259 and 520 give 204 cases, all absent from training. The interpreter
compares lengths and all 16,835 output bytes. This proof only covers those
cases with successful allocation.

## Native benchmarks

Use jq and the Makoto tools built from this checkout. The POSIX launcher
links the [Makoto driver](../learn-function-table/bench/src/main.mkt) to
the newly fitted library in a temporary directory.

```sh
"$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph.json"
"$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph-all.json"
```

The [launcher](benchmark.sh) replays the proof. The driver checks both functions
against an independent formula that sums all senders and clips once.
It checks 65,536 sender pairs, 768 cases around the stopping boundary and
eight malformed or oversized inputs. The [native bridge](../learn-stream-graph/bench.c)
checks each vector length before copying its bytes and freeing it.

Eight workloads cover 128 graphs with budgets through 131,073 steps and
results up to 512 bytes. The JSON reports include 16 timing pairs per
workload with randomized call order. A teacher-to-candidate time ratio
above one favors the fitted function.

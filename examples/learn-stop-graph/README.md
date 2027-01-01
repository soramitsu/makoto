# Learn when to stop a graph countdown

With readings `[3, 7]` and two edges from vertex 0 to 1, both edges carry
the value 3. The starting signal is 6. A step budget of 9 yields
`[6, 5, 4]`. Reducing it to 2 yields `[6, 5]`. A starting signal at or
below three produces `[]` even with a large budget.

The [teacher](src/flow.mkt) sums incoming messages at each vertex and
clips each sum to 255. It adds the vertex totals and clips again. Starting
from this byte, the decoder tests whether to stop **before** each emission.
Each emitted value decreases by one for the next step. The `steps: usize`
argument caps the amount of work. If the decoder stops early, the vector
contains only the values emitted so far. These examples can emit up to
252 bytes. An invalid graph or allocation failure yields an empty vector.

## Train and replay

Run from the repository root with the Makoto 0.2 toolchain, Clang and jq.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-stop-graph
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length stop --max-error 0 --selection native \
    --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [20 training cases](inputs.json) contain only graphs and step budgets.
They include a signal of 15 at several budgets, both sides of the stopping
threshold and messages that saturate the sum. The teacher produces 603
bytes in total, including six empty results.

Inspect `model.stop` in the report. It compares output channel 0 to the
constant 3 using `<=`. The transition in `model.decoder` selects the previous
byte and adds −1. A truncated result such as `[15, 14]` for a two-step
budget demonstrates the transition. It provides no evidence that the
decoder should stop when it next reaches 13.

## What the proof covers

The [contract](src/flow.spec.mkt) bounds the result by `steps`. The
all-input check separately compares the learned function with the teacher.
The teacher can emit two values per loop iteration, checking the budget
again before the second copy of the body. The generated loop takes one
step at a time. The `core-loop-v1` checker validates the guarded copy,
including its early returns, vector allocation and updates, before
comparing the loops. This covers all well-typed inputs with matching
allocation outcomes. Look for `teacher_unrolls` equal to 1 in the report.

To let native selection consider an implementation that computes the row
count directly, replace `--prove-equivalent all` with
`--prove-equivalent "$pkg/domain.json"` and choose a fresh output directory.
The [finite domain](domain.json) includes all 348 graphs with one or two
vertices, readings from `[0, 3, 4, 130]` and at most two ordered directed
edges, including loops and duplicates. Each graph is checked at step
limits 0, 1 and 257. All 1,044 combinations are absent from training.
The interpreter compares lengths, order and all 19,361 bytes under
successful allocation. This proof only covers the enumerated inputs.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph.json"
sh "$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph-all.json"
```

The [driver](benchmark.sh) checks every pair of byte-valued senders at
a limit of 257 and eight malformed or oversized graphs. It times 128
graphs across eight workloads, with up to 4,096 vertices, 4,096 edges
and step limits up to 131,073. An independent calculation sums in
full precision and takes the requested prefix of the descending range
ending at four.

The [shared checks](../learn-sequence-graph/bench/run.sh) verify native selection and replay the
proof. Each report preserves 16 randomized pairs of timings per workload,
including allocation, length checks, copying and freeing the vectors.
Ratios above one favor the fitted code. See the
[tree example](../learn-stop-tree/README.md) for a rule comparing two
output channels.

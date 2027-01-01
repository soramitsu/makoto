# Infer a graph stopping function beyond position 255

A self-loop with reading 1 emits a run of ones. With a budget of 257 the
run uses every step. Increasing the budget to 258 and then 259 gives two
runs of exactly 258 bytes. These three observations distinguish a step
limit from a stop at position 258. At positions 2 and 258 the current byte,
context and low byte of the position all agree, yet the stopping decisions
differ.

The [teacher](src/flow.mkt) sends each source reading to its destination,
sums incoming messages at each vertex and pools the vertex totals. Each
sum clips to 255. Call the resulting byte `C`. When `C` is zero the output
is empty. Otherwise the teacher emits `min(steps, C + 257)` copies of
`C`. For example, readings `[5, 2]` and two edges from 0 to 1 give 267
copies of 10 with a budget of 600. Malformed graphs and failed allocations
produce an empty vector.

## Fit the encoder, decoder and stop rule

Run from the repository root with Clang available.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-function-graph
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length function --max-error 0 --selection native \
    --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [16 training inputs](inputs.json) contain graphs and budgets. Running
the teacher yields 2,404 bytes and three empty results. Each emitted byte
records a decision to continue. A result shorter than its budget also
records a stop before the next emission.

The learned rule in `model.function.tree` tests whether the current byte
is zero or the full `usize` position has reached the context plus 257.
The fitted decoder takes the first byte from the context, then copies the
previous byte. The [supplied-function example](../learn-custom-stop/README.md)
uses the same inputs and expected outputs with an explicit Makoto
callback. This example infers the rule from observed sequences.

## Check unseen inputs

The [contract](src/flow.spec.mkt) enforces the budget. The separate
`core-identity-v1` proof checks identical executable Core on all
well-typed inputs with the same allocation outcomes.

To compare over a finite domain, replace `--prove-equivalent all` with
`--prove-equivalent "$pkg/domain.json"` and choose a new output directory.
The [domain](domain.json) covers 51 graphs of one or two nodes with
readings from `[0, 2, 255]` and at most one directed edge. Budgets of
0, 3, 259 and 520 yield 204 inputs, all absent from training. The
interpreter compares lengths and 16,835 output bytes. This proof is
limited to the enumerated inputs with successful allocation.

## Native benchmarks

Use jq and the Makoto tools built from this checkout. The POSIX launcher
builds a temporary release of the benchmark with the fitted library.

```sh
"$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph.json"
"$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph-all.json"
```

The [Makoto driver](../learn-function-table/bench/src/main.mkt) verifies the
learned thresholds and transitions after proof replay. It shares the
[oracle](../learn-function-table/bench/src/oracle.mkt) and
[workloads](../learn-function-table/bench/src/workload.mkt)
with the supplied-function example. Both implementations are checked on
65,536 sender pairs, 768 stopping boundaries and eight invalid graphs.
Eight workloads cover 128 graphs with budgets up to 131,073. The reports
include 16 timing pairs per workload in randomized order. A time ratio
above one favors the fitted function.

Inspect `fit.attempts` in each benchmark report to see which candidates
passed verification and reached native timing. Because the row never
changes, an optimized loop can compute the first stopping position up
front and reserve exactly that many bytes. This changes the allocation
schedule, so a finite proof and a strict proof can admit different
implementations.

See the [tree example](../learn-function-tree/README.md) for two learned
thresholds that depend on different channels.

## Check allocation failures

The [failure domain](failures.json) uses one node and budgets of 0, 2,
5 and 260. It covers 24 inputs, 23 unseen in training, and 56 reachable
paths. The teacher returns an empty vector if a growth request fails.
One large reservation can avoid a later failure, changing this result.
The checker rejects that candidate before native timing. Use
`--prove-equivalent "$pkg/failures.json"` in the learn command or run

```sh
"$pkg/benchmark.sh" --failures --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph-failures.json"
```

The proof explores allocator answers in the interpreter. The timing
workloads use normal native allocation. The
[retry benchmark](../learn-allocations/README.md) also injects failures
into the native allocator.

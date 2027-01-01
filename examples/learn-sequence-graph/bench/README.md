# Native graph and reduction benchmarks

Run this short benchmark from the repository root with Clang and `jq`.
Use `kamotsu` and `makotoc` from the same [installation](../../../README.md#build-from-source).
For a [local build](../../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
sh examples/learn-stop-graph/benchmark.sh --trials 2 \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc"
```

The [launcher](run.sh) fits a model or compares two implementations in a
temporary package. It replays the proof and runs the package’s native
examples before timing. The [shared utilities](../../../tools/bench/run.sh)
compile the Makoto driver and provide the paired trial order and statistics.
The [source generator](src/variant.mkt) changes only the temporary package
when a comparison needs a different loop structure or reserve request.

For graph fits, jq expands the [finite domain](domain.jq). Makoto
[recomputes the expected lengths](src/coverage.mkt) and evaluates the
learned predicates on all 256 or 65,536 channel combinations. The
[graph generator](src/graphs.mkt) and [reduction generator](src/reductions.mkt)
produce inputs and independent reference bytes, including every single-byte
pair. The generators use the same seeded MT19937 draws on each run.

The [C bridge](bridge.c) reads a private stream of counted batches. A
zero repeat count marks an untimed check. The bridge passes each batch
to the original C entry points in the release translation unit. Each
entry checks lengths and allocation outcomes before copying the result.
The clock stops before the bridge compares the output with the Makoto
reference. Four alternating warmups precede the balanced trial order.

Short forced failures can finish within a single clock tick. When a
failed reduction batch has fewer than 512 calls, a sample times enough
identical batches to reach at least 512 calls. In these workloads,
`clock_batches` counts those invocations and `paired_batch_ns` gives
the elapsed time divided by that count, rounded to the nearest nanosecond.
The reported `items` still counts one batch.

To run the driver’s contract examples and compare interpreter and native
results, use a disposable package from the repository root.

```sh
tmp=$(mktemp -d)
cp tools/bench/Kamotsu.toml "$tmp/"
cp -R examples/learn-sequence-graph/bench/src "$tmp/"
"$tools/kamotsu" --package "$tmp" test --native
```

# Prove that two graph reductions can share one loop

Each vertex has a supply byte and a demand byte. The [teacher](src/flow.mkt)
sums incoming messages, clipping each channel at 255. It then visits the
vertices twice, first to total supply and then to total demand. The fitted
graph network updates both totals in one pass.

Starting at totals `[7, 6]`, the decoder returns `[[7,6],[6,7],[5,8]]`
when allowed at least three rows. It decrements supply, increments demand
and stops **before** supply reaches 2 or less or demand reaches 9 or more.
A zero budget always gives an empty vector.

## Train and check the fused loop

Run from the repository root with Clang and `jq`.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-fusion
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 2 --inputs "$pkg/inputs.json" \
    --output-length predicate --max-error 0 --selection native \
    --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [training file](inputs.json) contains 28 inputs, including 11 empty
outputs. Matching all 64 returned pairs is a training check. The separate
`core-fusion-v1` proof compares the two checked programs for every
well-typed input with matching allocation outcomes.

In the report, `equivalence.teacher_fusions` records the two reductions
starting at loop 1, counting from zero. They read the same length, write
distinct private accumulators and can only reach the same fixed-array
boundary at index 4,096. Each channel preserves the order of its
additions. The [checker](../../toolchain/learn/compare_command/lcmp_fusion.mkt)
checks these conditions before comparing the rest of the code. A
dependency between the two sums or a possible arithmetic overflow can
prevent the proof. The learned loop needs no rewrite.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/strict.json"
sh "$pkg/benchmark.sh" --all-success --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/success.json"
sh "$pkg/benchmark.sh" --finite --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/finite.json"
```

The default run uses the strict proof. With `--all-success` the driver
adds an initial eight-row reservation to a temporary copy of the teacher.
The proof now combines fusion with a change in reservation schedule.
It establishes equal returned values when **all reservations succeed in
both executions**. It excludes failures and spare capacity. The strict
check refuses this change.

With `--finite`, selection may also time an implementation that sums
senders directly and reserves the computed output length once. The
[domain](domain.json) covers 1,269 inputs absent from training, with
925 pairs and 1,850 bytes. This comparison only covers those inputs.

The [driver](benchmark.sh) replays each proof and checks native results
on 65,536 single-node self-loops and ten malformed or oversized graphs.
The [C bridge](bench.c) checks lengths, copies the returned bytes and
frees each vector. The reports retain 16 timing pairs per workload across
eight graph shapes. Ratios above one favor the learned function.

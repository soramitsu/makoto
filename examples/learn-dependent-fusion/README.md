# Prove a producer and consumer can share one loop

In [pairs.mkt](src/pairs.mkt), `pairs::split` fills a scratch array with
the wrapped sum of each input byte and a row offset. A second pass
XORs each scratch byte with 173 and adds it to a wrapping accumulator.
`pairs::joined` reads each element immediately after writing it. Both
repeat the computation for each offset in `y`.

For `x = [3]` and `y = [5]`, the writer computes 8. The reader computes
`8 ^ 173 = 165`. The result contains that byte and its complement,
`[165, 90]`. Empty dimensions give `[0, 255]`. An input `x` longer than
4,096 bytes or a failed allocation gives an empty vector.

## Compare the implementations

Run from the repository root with Clang and `jq`.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
pkg=examples/learn-dependent-fusion
"$tools/kamotsu" --package "$pkg" learn --compare \
    --item pairs::split --as pairs::joined --prove-equivalent all \
    --out "$out/checked"
"$tools/kamotsu" --package "$out/checked" learn --check-equivalence
"$tools/kamotsu" --package "$out/checked" test --native
cat "$out/checked/learn.json"
```

The [contract](src/pairs.spec.mkt) bounds the output length.
`core-dependent-fusion-v1` separately proves that the two supplied
implementations agree for every well-typed input under matching
allocation outcomes. The checker establishes that `tmp[i]` is written
before it is read. Later iterations write different elements and the
producer never reads the accumulator. Each row therefore preserves
the original sequence of accumulator updates, even when either loop
is empty. The scratch array is private to this pair of loops.

Inspect `equivalence.teacher_fusions`. The proof records two loops at
depth two, one scalar accumulator, one producer-consumer dependency,
three bounds checks and a fixed-array limit of 4,096. Replay derives
these fields again from the checked code. The checker rejects shifted
or indirect indexing, feedback into the producer, uses of the scratch
array outside the pair and fusing whole nests that reuse one row of
storage. See the [proof rules](../../docs/learn.md#check-all-well-typed-inputs).

## Native benchmarks

```sh
measure_fusion() {
    report="$1"
    shift
    sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$report.json" "$@"
}
measure_fusion nested
measure_fusion flat --flat
measure_fusion nested-fail --failures
measure_fusion flat-fail --flat --failures
```

Each [benchmark](benchmark.sh) replays a fresh comparison, runs the
native examples and checks all 65,536 single-byte pairs per allocation
schedule against a direct Makoto sum. Eight timing workloads cover
empty inputs through the maximum scratch length. Each has 16 randomized
timing pairs. A split-to-joined ratio above one favors fusion.

* `--flat` makes a temporary variant with a single offset, using zero if
  `y` is empty. This tests fusion outside a shared outer loop.
* `--failures` adds a redundant one-slot reservation to the split
  implementation after a successful two-slot reservation. Both versions
  still need the first reservation. The driver times success and forced
  failure separately. The checker must account for two redundant
  reservations on the split side and one on the joined side.
  The [shared timer](../learn-sequence-graph/bench/README.md) records
  `clock_batches` when it groups short failed batches in one measurement.

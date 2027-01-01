# Check a fused pair of nested reductions

For every pair of bytes `v` from `x` and `w` from `y`, compute two results.
The first adds `v ^ w` with byte wrapping. The second takes the XOR of
the wrapped sums `v +% w`. With `x = [3]` and `y = [5]` the two bytes
are `[6, 8]`. An empty input slice gives `[0, 0]`. A failed allocation
gives an empty vector.

Both implementations live in [pairs.mkt](src/pairs.mkt).
`pairs::split` reads each element of `x` once and makes two passes
over `y` per outer iteration. `pairs::joined` updates both accumulators
in one inner pass. Each update depends only on its own accumulator,
the current outer byte and the current inner byte. Fusion preserves
the order of updates for each accumulator.

## Compare and replay

Run from the repository root with the Makoto 0.2 toolchain, Clang and jq.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-nested-fusion
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn --compare \
    --item pairs::split --as pairs::joined --prove-equivalent all \
    --out "$out/checked"
"$tools/kamotsu" --package "$out/checked" learn --check-equivalence
"$tools/kamotsu" --package "$out/checked" test --native
cat "$out/checked/learn.json"
```

The command compares the two supplied implementations and writes a
checked package with unchanged sources. The [contract](src/pairs.spec.mkt)
limits the result to zero or two bytes. The separate `core-nested-fusion-v1`
proof checks equivalence on all well-typed inputs with matching allocation
outcomes. Inspect `equivalence.teacher_fusions` for the depth, number of
loops and independent accumulators.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/nested.json"
sh "$pkg/benchmark.sh" --failures --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/failures.json"
```

The [driver](benchmark.sh) verifies that comparison preserves both
source files, replays the proof and checks every one of the 65,536
single-byte input pairs. An independent Makoto oracle computes both
reductions in 64-bit words and takes the low bytes at the end.
Nine timing workloads cover empty dimensions, narrow rectangles and
squares. Reports preserve 16 timing pairs per workload in randomized
order. A split-to-joined ratio above one favors the fused implementation.

### Fuse both levels

The `--perfect` option constructs two complete loop nests in a temporary
copy of `pairs::split`. Each traversal now has its own outer and inner
counter. Both implementations read `x` and `y` inside the inner loop,
so a zero-width rectangle reads neither slice. The proof must match both
pairs of counters and account for four indexed reads. Look for
`levels = 2` in the recorded fusion site.

```sh
sh "$pkg/benchmark.sh" --perfect --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/perfect.json"
sh "$pkg/benchmark.sh" --perfect --failures --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/perfect-failures.json"
```

### Exercise allocation failure

Both functions reserve two bytes before pushing the first result, then
ask for one more free byte before pushing the second. That second request
already fits. With `--failures`, the driver adds another request for
one free byte immediately before the first push in a temporary copy of
`pairs::split`. The proof still uses strict `all`. It can discard the
two redundant requests in `split` and the single redundant request in
`joined` because they cannot allocate or fail.

The [allocator hook](failure.h) counts actual allocation attempts for
each [native call](bench.c). In one schedule it fails the first attempt
and checks that both functions return an empty vector. In the other it
would fail the second attempt, and the driver checks that each function
makes exactly one allocation and returns both bytes. The report includes
nine workloads under each schedule. Compare timings within the same run
because the instrumented builds also count allocations.
For short failed batches, the [shared timer](../learn-sequence-graph/bench/README.md)
reports the number of batches per measurement in `clock_batches`.

### Isolate redundant reservations

To test only the allocation proof, give both functions the same
joined traversal and retain the extra reservation on the first side.
This variant requires `core-allocation-v1`, no fusion records, and
the same elision counts as the combined proof. The driver checks both
allocator schedules.

```sh
sh "$pkg/benchmark.sh" --reserve-only --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/reserve-only.json"
```

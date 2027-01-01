# Learn how long to run from a tree

Each node adds a duration to a clock. A weight of 1 lasts two ticks.
The [teacher](src/tree.mkt) emits the reading at tick zero and every
tick through the end, keeping the low byte of each reading. For a chain
with weights 2 and 1 the seven readings are `[0, 1, 2, 3, 4, 5, 6]`.
Weight 128 alone gives 257 readings, ending in `[254, 255, 0]`.

The only input is the tree. The [six inputs](inputs.json) give 2,168
teacher rows, with the longest output containing 1,025 rows. The
learner infers `2 * sum(weight) + 1` and learns to emit the position.
The sum uses the original payloads before byte clipping. Overflow or
a failed allocation returns an empty vector. Every successful length
is odd, so the [contract](src/tree.spec.mkt) rules out a two-row answer.

## Fit and check

Run from the repository root with Clang, `jq` and the Makoto 0.2 toolchain.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
pkg=examples/learn-stream-count
"$tools/kamotsu" --package "$pkg" learn \
    --item tree::exact --as tree::preview --architecture fold \
    --hidden-width 1 --inputs "$pkg/inputs.json" --output-length sequence \
    --selection native --max-error 0 --prove-equivalent "$pkg/domain.json" \
    --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
```

Because training crosses 255 rows, `sequence` promotes the fit to
`stream`. In `learn.json`, inspect `model.count` for feature 0, scale 2
and bias 1. The transition weights `[0, 0, 1]` select the low byte of
the position. Both candidates omit the hidden-state traversal because
those values cannot affect any reading. Each walks the tree once to
compute the count. The native benchmark checks that no third recursive
helper remains alongside the teacher and the learned count.

The [finite domain](domain.json) includes all chains of one to three
nodes with each weight independently 0 or 130. The checker compares all
4,434 bytes across 14 chains, 13 outside training. Deeper inputs are
covered by tests. For an all-input proof with a caller-supplied length,
see [the two-channel tree model](../learn-stream-tree/README.md).

## Native benchmark

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/count.json"
```

The [driver](benchmark.sh) compares both functions with independently
calculated readings, including a 262,144-node chain generating 524,289
rows on a 64 KiB worker stack. It also tests a long chain where only the
deepest node contributes. It records 16 paired timings per workload
including allocation, length checks, copying and freeing the output.

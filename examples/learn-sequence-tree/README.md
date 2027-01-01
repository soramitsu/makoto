# Generate a sequence of pairs from a tree

The [teacher](src/tree.mkt) adds the supply and demand of all nodes,
clipping each total to 255. It emits pairs until supply runs out. At
each step supply decreases by one and demand increases by one, stopping
at 255. The result is a `Vec<[u8; 2]>`.

For example, a root with readings `[0, 2]` and a single child with
`[3, 252]` produces `[[3, 254], [2, 255], [1, 255]]`. Removing the child
gives an empty sequence. A single leaf with supply 255 emits 255 pairs.

## Learn and replay

Run from the repository root with the Makoto 0.2 toolchain, Clang and `jq`.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-sequence-tree
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item tree::labels --as tree::both --architecture fold \
    --hidden-width 2 --inputs "$pkg/inputs.json" \
    --output-length sequence --max-error 0 --selection native \
    --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [16 training trees](inputs.json) produce 759 pairs. The learner only
observes the final sequences. The two hidden channels carry subtree totals
to the root. In `model.decoder`, the length selects the first root channel
and the initial row selects both. Each transition reads the previous row
and applies biases of −1 and +1 to its two channels. The decoder clips
each result to a byte before the next step.

## What the proof covers

The [contract](src/tree.spec.mkt) caps the output at 255 pairs and
requires an empty vector for a zero-supply leaf. The all-input proof
checks equivalence to the teacher on every well-typed tree with matching
allocation outcomes. The executable Core digests differ. The
`core-scalar-v1` checker matches equivalent scalar comparisons in the
recursive helpers. It matches `255 < a` to `a > 255` and `b >= 256` to
`b > 255` for these integer totals. The check covers the full call graph,
including the decoding loop.

To test a candidate that computes rows directly from their indices,
repeat the fit with `--prove-equivalent "$pkg/domain.json"` and a fresh
output directory. For this recurrence, each channel moves in only one
direction, so the candidate can clip once after adding the accumulated
change. The [finite domain](domain.json) covers all ordered binary trees
of one to three nodes with supply and demand independently drawn from
`[0, 5]`. This gives 4 singletons, 32 two-node trees and 320 three-node
trees. Of these 356 inputs, 354 are absent from training. The interpreter
compares lengths, order and contents for all 2,570 pairs. This proof only
covers the enumerated domain under successful allocation.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree.json"
sh "$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree-all.json"
```

The [driver](benchmark.sh) checks all 65,536 possible leaves, covering
every starting pair and all 256 output lengths. Six timing workloads
include 124 trees, from single leaves to zigzag chains of depth 262,144.
Both implementations also run on a 64 KiB worker stack. The independent
calculation clips the totals once and computes each pair directly.

The [Makoto validator](../learn-fold/bench/src/validation.mkt) checks
the decoder and proof scope. The launcher also verifies native selection
and replays the proof. Reports preserve 16 randomized timing
pairs per workload, including allocation, length checks, copying and
freeing the result. A median teacher-to-candidate time ratio above one
indicates a faster learned function.

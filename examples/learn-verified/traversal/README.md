# Compare a recursive tree model with a stack-safe scan

[The reference model](src/traversal.mkt) visits both children of every
node, then counts output rows by testing the stop rule one position
at a time. The optimized model visits preorder payloads in a loop.
Once both totals reach 255 it can skip the entire remaining forest.
It computes the stop position directly.

Supply and demand are parallel byte slices. A third slice gives the
number of nodes in the left subtree at each preorder position. For
example, `[1,0,0]` encodes a root with two leaves. `[2,1,0]` encodes a
left chain, while `[0,0,0]` encodes a right chain. Any binary tree has
such an encoding. An oversized count assigns all remaining nodes in the
current subtree to the left child. The split is clamped before adding it
to the start index, so even `usize::MAX` is safe. Empty or unequal-length
inputs yield the all-zero run.

For values `[1,2,3]` and `[0,3,5]` all three shapes yield a supply
of 6 and demand of 8. The natural stop is `263 + 3*6 + 2*8 = 297`.
A caller with a budget of ten gets ten identical rows.

## Proof

The key invariant for a recursive call over `[lo, hi)` is that its
incoming carry equals the two clipped totals over `[0, lo)`. Its
postcondition gives the totals over `[0, hi)`. The left child returns
exactly the carry required by the right child. The proof decreases
`hi - lo`, so it makes no assumption about depth or balance.

[The equivalence contract](src/traversal.spec.mkt) has no input
precondition. It covers both output bytes and the exact stopping
length for every budget. The iterative implementation reuses
[the proved scan](../src/forest.mkt) and needs no stack proportional
to tree depth. Use that path for deep trees. A proof of the recursive
reference's mathematical result does not bound the machine stack
needed to run it.

This proof takes the preorder encoding as input. For a separate
comparison on actual boxed trees, see
[recursive forest readout](../../learn-verified-fusion/README.md).

## Reproduce

Use Makoto 0.2 tools from the repository root. These commands copy the
parent, library and benchmark so the local release and its locks are
disposable.

```sh
set -e
out="$(mktemp -d)"
parent=examples/learn-verified
for part in . traversal traversal/bench; do
    mkdir -p "$out/$part"
    cp -R "$parent/$part/Kamotsu.toml" "$parent/$part/src" "$out/$part/"
done
lib="$out/traversal"
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native
b="$lib/bench"
bin="$b/target/release/traversalbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/traversal.csv"
cat "$out/traversal.csv"
```

The [benchmark](bench/src/main.mkt) covers balanced and right-leaning
trees of 1,023 nodes, with both sparse and dense readings. It checks
a known prediction, changes the root and budget, and consumes both
bytes and length on every timed call. Compute the median of the 16
paired `full_ms / fast_ms` ratios for each shape and density.
The measurement includes prediction in the lossless run format.
[Owned output timings](../owned/README.md) cover the writer separately.

To test the proof, pass `demand` instead of `after_left[1]` to the right
child in a scratch copy. The source checker must reject that call with
`K0201` because the left child's contribution is missing.

# Learn a vector at the root or one row per tree node

The [tree package](src/tree.mkt) adds supply and demand separately, saturating
each subtotal at 255. The [teachers](src/tree.spec.mkt) expose three views
of that computation.

| Teacher | Target | Output |
| --- | --- | --- |
| `tree::totals` | `tree::root` | A pair of totals at the root, `[u8; 2]` |
| `tree::scores` | `tree::each` | The positive part of supply minus demand at each node, `Vec<u8>` |
| `tree::labels` | `tree::both` | The two subtotals at each node, `Vec<[u8; 2]>` |

Per-node outputs use postorder. Visit the left subtree, then the right
subtree, then the node itself. A missing child contributes no row.
For a leaf with readings 240 and 220 under a parent with readings 30
and 5, the three results are `[255, 225]`, `[20, 30]` and
`[[240, 220], [255, 225]]`. In the scalar score example the child
score alone cannot tell the parent when one total will saturate.
The learner can retain both numbers internally.

For per-node outputs, native selection compares growing the vector on
demand with `reserve-tree-output`, which requests four rows up front for
this training set. Both versions can grow beyond the initial size. A
failed reservation falls back to ordinary growth. If a row cannot be
appended, these examples return an empty vector and discard partial results.

## Learn and run

Run from the repository root with the Makoto 0.2 toolchain, Clang and `jq`.

```sh
export CARGO_TARGET_DIR="$PWD/target/learn-demo"
cargo build --locked --release -p kamotsu -p makotoc
tools="$CARGO_TARGET_DIR/release"
out="$(mktemp -d)"
pkg=examples/learn-tree-outputs
for pair in totals/root scores/each labels/both; do
    teacher=${pair%/*}
    target=${pair#*/}
    "$tools/kamotsu" --package "$pkg" learn \
        --item "tree::$teacher" --as "tree::$target" \
        --architecture fold --hidden-width auto --selection native \
        --inputs examples/learn-hidden-fold/trees.json \
        --max-error 0 --out "$out/$target" || break
    "$tools/kamotsu" --package "$out/$target" test --native || break
done
cat "$out/both/src/tree.mkt" "$out/both/learn.json"
```

The root teacher supplies labels for every subtree. Each per-node teacher
returns the labels for a whole tree in one call. The [40 inputs](../learn-hidden-fold/trees.json)
contain 146 nodes. The two-channel per-node fit checks 292 byte coordinates.
Inspect `model.output_scope`, `model.output_order`, `model.child_weights`
and `model.readout`. Zero observed error is a statement about these inputs.
The compiler separately verifies the sealed contracts.

The vector functions declare `uses alloc`. An empty result signals allocation
failure for a nonempty input. The recursive helper passes one output vector
down both branches and appends after both children return. Its pending work
can grow on the heap with tree depth.

## Benchmark

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree-outputs.json"
sh toolchain/learn/hidden-check.sh target/toolchain/makoto-seed
cargo test --locked --release -p kamotsu --test learn owned_outputs
```

The [native driver](benchmark.sh) compares both functions with an independent
calculation on two balanced shapes and three alternating chains per fit.
Each workload includes a 64 KiB stack check, up to depth 262,144. Timed
batches include constructing and freeing owned results.
The [self-hosted benchmark](../../toolchain/learn/hidden_fold/study.mkt)
separates fitting, root prediction and postorder prediction for widths
one through four and up to eight output channels.

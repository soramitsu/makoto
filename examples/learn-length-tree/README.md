# Learn how many rows each tree node emits

The [teacher](src/tree.mkt) computes two subtree totals, supply and
demand, each clipped to 255. It visits the left subtree, then the right
subtree, then the parent. It emits the pair twice if the node's **own**
supply is at least five. Otherwise the node emits nothing. Every node
still contributes to its parent's totals.

A root with readings `[5, 3]` and a left leaf with readings `[4, 8]`
produces `[[9, 11], [9, 11]]`. Changing the leaf's supply to five
produces `[[5, 8], [5, 8], [10, 11], [10, 11]]`. If both supplies
are four, the result is empty even though their sum exceeds five.

## Fit and check

Run from the repository root with the Makoto 0.2 toolchain, Clang and `jq`.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-length-tree
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item tree::labels --as tree::both --architecture fold \
    --hidden-width 2 --inputs "$pkg/inputs.json" \
    --output-length learned --max-error 0 --selection native \
    --prove-equivalent "$pkg/domain.json" --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [16 training trees](inputs.json) contain 38 nodes and produce 48
pairs. The training file contains neither output lengths nor node labels.
The learner infers a threshold of five on feature 0 and learns the two
output values. Inspect `model.emission` and `model.readout` in the report.

The [equivalence domain](domain.json) includes every ordered binary tree
with one through three nodes and both readings independently drawn from
`[0, 5]`. There are 4 one-node trees, 32 two-node trees and 320 three-node
trees. The proof compares returned row counts, order and contents during
ordinary interpreter execution on those 356 inputs. It excludes allocation
failures and larger trees. The [source contract](src/tree.spec.mkt)
separately limits leaf results to at most two rows.

## Check all well-typed inputs

Repeat the learn command with `--prove-equivalent all` and a fresh output
directory. This requires exact equality of the canonical executable Core,
including the helper bodies, vector operations and control flow. Local
names and source locations may differ. Both executions must have the
same allocation outcomes. A faster implementation can fail this stricter
check even when it matches every input in the finite domain.

## Native benchmark

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree.json"
sh "$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree-all.json"
```

The [driver](benchmark.sh) checks native selection, replays the proof
and independently calculates all rows for 92 trees across five workloads.
Each workload runs both implementations on a 64 KiB worker stack before
timing. The deepest alternating chain has 262,144 nodes and can return
524,288 pairs. Timed batches include construction, length checks,
copying and release of each vector. The report keeps all 16 timing
pairs per workload and records proof replay time separately.

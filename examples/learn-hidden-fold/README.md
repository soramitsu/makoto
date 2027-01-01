# Learn two hidden totals in one tree traversal

The [teacher](src/tree.mkt) walks the tree twice. It totals supply and
demand separately, caps each total at 255 and returns the positive part
of their difference. Only that final byte is visible to the learner.

The first four [training trees](trees.json) show why one score per
child is insufficient.

| Child supply and demand | Child score | Parent supply and demand | Parent score |
| --- | ---: | --- | ---: |
| 40 and 20 | 20 | 30 and 5 | 45 |
| 240 and 220 | 20 | 30 and 5 | 30 |

The second parent reaches the supply cap. Both parents see a child
score of 20, so a rule using only that score and the local payload
cannot reproduce both answers. The learned fold carries two bytes up
the tree and subtracts the totals at the root. It visits each child
once and packs its channels into a single integer.

## Fit and verify

Run from the repository root with Clang available.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
pkg=examples/learn-hidden-fold

"$tools/kamotsu" --package "$pkg" learn --item tree::score --as tree::preview \
    --architecture fold --hidden-width auto --inputs "$pkg/trees.json" \
    --max-error 0 --selection native --out "$out/fit"
cat "$out/fit/src/tree.mkt" "$out/fit/learn.json"
"$tools/kamotsu" --package "$out/fit" test --native
```

Native selection compares the eligible widths using the same inputs.
Width 1 cannot meet the zero-error budget here. Widths 2, 3 and 4
can fit all 40 roots and 146 subtree observations. Inspect
`model.child_weights`, `model.readout` and `model.subtree_max_error`.
The [guide](../../docs/learn.md#carry-multiple-hidden-values-through-a-tree)
explains the recurrence, training limits and stack use.

## Benchmark

The [shared Makoto driver](../learn-fold/bench/src/main.mkt) generates
the trees and expected scores. The launcher also needs Clang and `jq`.

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/hidden-fold.json"
```

For the self-hosted checks, [bootstrap the seed](../../toolchain/README.md#start-without-rust)
once if it is missing.

```sh
sh toolchain/learn/hidden-check.sh target/toolchain/makoto-seed
sh toolchain/learn/training/output_checks/check.sh target/toolchain/makoto-seed "$tools/kamotsu" hidden
```

The [native benchmark](benchmark.sh) checks both implementations against
an independent calculation on 272 trees across five workloads. It records
16 timing pairs per workload. A separate worker traverses 262,144 levels
on a 64 KiB stack with a nonzero score only at the deepest input node.
Pending calls can use heap memory proportional to depth.
The [self-hosted benchmark](../../toolchain/learn/structured_outputs.mkt)
measures iterative inference at widths 2 through 4. The
[integration test](../../toolchain/learn/training/output_checks/check.sh)
requires the width-one fit to fail without publishing a package. It then
runs the automatically selected model on a 16,385-level tree with contract
checks enabled and requires the result to be 130.

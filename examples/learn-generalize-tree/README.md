# Learn a stopping position from two tree totals

A root with supply 5 and demand 119 emits **516 copies of `[5, 119]`**
when given a budget of 1,600. Adding one child with supply 119 and
demand 5 raises both totals to 124. The same budget now produces
883 copies of `[124, 124]`. Neither pair occurs in training.

The [teacher](src/tree.mkt) folds supply and demand over an ordered
binary tree, clipping each total to a byte. Write the totals as `[x, y]`.
It repeats the pair until the caller's budget runs out or the full
zero-based position reaches `3*x + 2*y + 263`. The longest result has
1,538 pairs. A failed reservation gives an empty vector.

## Fit and replay

Run from the repository root with Clang and `jq`.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-generalize-tree
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item tree::labels --as tree::both --architecture fold \
    --hidden-width 2 --inputs "$pkg/inputs.json" \
    --output-length generalize --max-error 0 --selection native \
    --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [20 training inputs](inputs.json) yield 19 distinct pairs of even
totals and 10,107 output pairs. Three of the uncapped runs show how
the two coefficients can be distinguished.

| Totals | Output pairs | Change from zero totals |
| --- | ---: | ---: |
| `[0, 0]` | 263 | 0 |
| `[2, 0]` | 269 | 6 |
| `[0, 2]` | 267 | 4 |

A trajectory that reaches its budget provides no evidence of a stop
at that position. For example, a budget of zero gives an empty result
even for a tree that could emit hundreds of rows.

The `generalize` setting requires a symbolic rule and excludes terminal
lookup tables. Inspect `model.function.tree` for the learned context
coefficients `[3, 2]`, row coefficients `[0, 0]` and offset 263. The
decoder initializes both channels from the root state, then repeats
the previous pair. A symbolic rule can still be wrong on unseen trees.

## Check unseen trees

The [contract](src/tree.spec.mkt) bounds output length. The separate
`core-identity-v1` proof checks identical executable Core on all
well-typed inputs with matching allocation outcomes.

For a finite proof, replace `--prove-equivalent all` with
`--prove-equivalent "$pkg/domain.json"` and choose a fresh output directory.
The [domain](domain.json) covers all 36 ordered trees with one or two
nodes and readings drawn independently from `[5, 119]`. Even the
individual totals in the resulting 13 pairs are absent from training.
Budgets of 0, 2, 400 and 1,600 yield 144 cases and 44,734 output pairs.
This interpreter proof only covers these cases with successful allocation.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree.json"
sh "$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree-all.json"
```

The [driver](benchmark.sh) verifies the rule and replays the proof. It
checks every one of the 65,536 possible leaves at a budget of 1,600,
plus 768 cases just before, at and after the stopping position. Of these
leaf contexts, 65,517 are absent from training and **65,504 are absent
from both training and the finite proof domain**. The
[Makoto oracle](../learn-fold/bench/src/main.mkt) scans the input bytes,
saturates each channel at 255 and repeats the pair up to the expected
stopping position.

Ten timing workloads cover 184 trees whose totals never occur in
training. Both implementations also run on a 64 KiB worker stack
with trees up to 262,144 levels deep. Reports preserve 16 randomized
timing pairs per workload. Ratios above one favor the fitted function.
See `fit.attempts` for native selection and proof rejections.

### When can the fold skip a subtree?

Once both totals reach 255, further nonnegative readings cannot change
the output. Two workloads measure how early the fold can finish.

| Pattern | Inputs | Earliest opportunity to skip work |
| --- | --- | --- |
| `dense` | Eight balanced trees with 16,383 nodes each | Moderate positive readings in the left subtree saturate both channels, so the root can skip its right subtree. |
| `early` | Four alternating chains with 131,072 nodes each | The third node has both readings at 255, so the remaining tail cannot change either result. |

The oracle still sums every node. The driver also checks **1,530
three-node trees** where only one channel reaches 255 before the right
child. For example, a root with `[128, 0]` and left child with
`[127, 8]` already has supply 255. A right child with `[1, 1]` still
changes demand from 8 to 9 and increases the expected length by two.
The checks swap channels and cover saturation at the root, in the
left child alone and after combining both readings.

### Measure the traversal separately

```sh
sh "$pkg/benchmark.sh" --isolate-fold --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/fold.json"
```

This variant gives the full traversal and the short-circuiting traversal
the **same generated decoder**, including the reservation schedule.
The driver builds a temporary comparison package and checks it again
on all 144 cases. It replays that proof, runs the native contracts and
repeats the independent oracle and small-stack checks before timing
both traversals. The report keeps the original fit under `fit` and the
separate proof under `comparison`. Compare ratios by `pattern` to see
the cost of checking for saturation on sparse trees.

The [graph example](../learn-generalize-graph/README.md) adds a periodic
test before its learned position threshold.

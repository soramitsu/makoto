# Prove a pruning step on boxed binary trees

The [joint visitor](src/paired.mkt) carries two pairs of supply and
demand bytes. A full calculation always incorporates a child's result.
A pruned calculation can ignore a child when **both** current totals
are already 255. Both calculations use the same depth budget. Zero
returns zeroes and one visits the root alone.

Call `paired::visit(&root, u64::MAX, true)` to audit a prediction. At
a skipped child the full calculation still calls `paired::teacher`.
The optimized calculation retains its previous totals. With `audit`
set to `false` the visitor omits that child altogether. The optimized
result is in `fast_supply` and `fast_demand`.

The [source proof](src/paired.spec.mkt) is by induction on the depth
budget. It establishes equal projections in the joint execution for
all boxed inputs and all budgets.

* `merge` computes a clipped sum once. Its contract proves it is the
  appropriate sum for each observer given equal incoming projections.
* `skipped` accepts **any** two bytes from the omitted subtree. A
  saturated accumulator stays saturated. The reference child values
  may therefore be replaced with zeroes during ordinary inference.
* `visit` can only invoke `skipped` after proving both saturation
  preconditions. For example, a root with `[255,0]` and children
  contributing 7 and 8 to demand must still produce `[255,15]`.

The certified relation is between the projections of `visit`. The
standalone teacher and the two settings of `audit` are also compared
on real trees by the benchmark. There is no separate automatic Core
proof between these calls. This recursive implementation can use one
stack frame per level. For stack-safe inference and a proof between
separate entry points, use [the preorder model](../learn-verified/traversal/README.md).

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-verified-boxed
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/boxedbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The [benchmark](bench/src/main.mkt) builds a full tree of 255 nodes
before timing. All non-root nodes contribute one unit per channel.
It checks the standalone teacher and both visitor modes at depth
budgets 0, 1, 7, 8 and `u64::MAX`. Timed calls alternate 7 and
`u64::MAX`. Inputs vary from no pruning to skipping both children
at the root. For each pair of root bytes take the median of the 16
`full_ms / fast_ms` ratios. The extra control flow can cost more
than it saves when no child is skipped.

To check a failure, change the right-child guard from `&&` to `||`
in a temporary copy. The checker must reject the call to `skipped`
with `K0201`.

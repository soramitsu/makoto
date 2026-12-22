# Verify pruning across independently implemented visits

The [full visitor](src/branch.mkt) reads all nodes within four levels
including the root. The fast visitor skips children if supply and demand
are both 255. It can also skip the right subtree after combining the root
with the left child. With only one saturated byte, the other byte can
still change and the visit must continue.

[Both postconditions](src/branch.spec.mkt) use the same mathematical
clipped sums. The contract of `branch::agree` calls for equality of
both outputs for **every boxed input**. It invokes `full` and `fast`
separately. The depth limit belongs to the model. A five-level tree is
a legal input and nodes below level four do not affect either result.
There is a regression case for this boundary.

For independent pruning at every depth, including reversed child order,
see [induction on boxed trees](../learn-boxed-induction/README.md).
For an all-budget comparison under a common child-selection policy see
[recursive visitors](../learn-visitors/README.md). For unrestricted
preorder encodings with separate full traversal and early stopping see
[stack-safe traversal](../learn-verified/traversal/README.md).

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-branch-visitors
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/branchbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The [timing driver](bench/src/main.mkt) builds two 15-node trees with
different channel values. It checks expected results before timing
and varies which tree is visited. Each workload has 16 balanced pairs.
The median `full_ms / fast_ms` ratio above one favors pruning.

| Root bytes | Purpose |
| --- | --- |
| 0, 0 | Visit all children |
| 255, 0 | Keep reading demand after supply saturates |
| 248, 248 | Skip the right subtree after the left one saturates both totals |
| 255, 255 | Stop at the root |

As a negative control change the first `&&` in `fast` to `||`. The
checker must leave the fast visitor's postconditions open.

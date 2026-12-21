# Prove pruning in an indexed tree

Store a binary tree as a slice of `walk::Node` records. The child
fields are indices. Any index outside the slice denotes an empty
subtree. Each visit consumes one level of the `u64` budget. A shared
node contributes once per path, and a cycle is unfolded only to the
specified depth. An invalid root or a zero budget returns `[0, 0]`.

The [recursive specification](src/walk.spec.mkt) includes both
subtrees at each occupied node. It models independent, saturating
supply and demand bytes. [`walk::full` and `walk::fast`](src/walk.mkt)
each prove that they return the specified pair. The latter skips calls
on missing links and skips unobserved subtrees once both channels
have reached 255. The [empty-link lemma](src/walk.proof.mkt) accounts
for the calls removed on missing children. `walk::equivalent` compares
both outputs with `ensures result` for all arrays, roots and budgets.

For a root with `[0, 11]` and two links to a leaf with `[200, 10]`,
the result at depth two is `[255, 31]`. Deduplicating the
two links would incorrectly yield `[200, 21]`. Preserve both edge
occurrences even when they share an index.

Use a small finite budget for cyclic inputs. Runtime can grow
exponentially with the number of paths. The source proof concerns the
returned values, and actual recursion still needs stack space.
For a stack-safe implementation of this same specification with both
child orders, see [iterative visitors](../learn-stack-visitors/README.md).
For independently boxed nodes and both traversal orders see
[boxed induction](../learn-boxed-induction/README.md).

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-inductive-visitors
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/visitorbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

[The native benchmark](bench/src/main.mkt) checks a shared child,
a bounded cycle, missing links, one-channel saturation, a root cutoff,
an exact cutoff after the left subtree and a 513-node alternating chain.
It compares 16 alternating pairs per timed case with matching checksums.
Take the median of `full_ms / fast_ms` per shape.

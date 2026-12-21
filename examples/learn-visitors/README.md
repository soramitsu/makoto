# Compare two separate recursive boxed-tree visitors

[The two entry points](src/walk.mkt) each recursively call themselves
on a `Tree` containing two byte readings and two optional boxed children.
They have no shared recursive visitor. Each returns a word with supply
in the low byte and demand in the next byte. Both clip each channel to
255 and skip further children only after both have saturated.

The teacher extracts demand, adds and clips it, then shifts it back.
The candidate keeps demand in the high byte and caps its sum at 65,280.
Clamping to that value is equivalent to clamping the unshifted sum at
255. Adding 255 and 1 in one channel must not alter the other.

`fuel` is a depth budget. Zero returns zero and one reads the root alone.
The proof covers every `u64` fuel value and every well-typed input
including asymmetric trees, missing children and arbitrary byte values.

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-visitors
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

kamotsu --package "$out/lib" learn --compare \
    --item walk::teacher --as walk::packed \
    --prove-equivalent all --out "$out/equal"
kamotsu --package "$out/equal" learn --check-equivalence

b="$out/lib/bench"
bin="$b/target/release/visitorbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

Inspect `equivalence` in `$out/equal/learn.json`. The digests of the
two functions differ. `core-control-v1` checks the changed scalar
region including overflow and branch decisions. Its conclusion applies
at every recursive invocation. The two visitors follow the same
child-selection policy. See [induction on boxed trees](../learn-boxed-induction/README.md)
for independently pruned calls in either order at arbitrary depth.

The [driver](bench/src/main.mkt) checks both functions at five budgets
against expected results on 255-node trees. Timing alternates depth 7
and `u64::MAX`. Each workload uses 16 paired observations with alternating
execution order. Compare the median `full_ms / fast_ms` ratio for each
combination of root bytes. The already-saturated root is a shared
control path. Small differences are sensitive to host scheduling.

For a negative control add `if y == 43264u64 { return 0; }` before the
high-byte clamp in `wide` in a scratch copy. The source examples miss
this value. A fresh all-input comparison rejects it with `K0603`.
Changing the recorded decision-node count must also fail replay.

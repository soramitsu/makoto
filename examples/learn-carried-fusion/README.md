# Fuse a producer with a consumer that reads the previous cell

[Three native Makoto implementations](src/pairs.mkt) have the same
observable effect on a mutable output slice. For input `[1,3,9]` the
producer first makes `[2,4,10]`. The consumer leaves the first cell
alone and sums each subsequent cell with its original predecessor,
giving `[2,6,14]`. Carrying the already combined 6 would give 16 in the
last position.

* `split` keeps the unconsumed transformed suffix in the output buffer.
* `joined` fuses the loops. Its invariant states that the carried
  scalar equals `x[i-1] + 1` before each iteration.
* `window` reads that value directly from the immutable input. This
  removes the recurrence and gives the native compiler an opportunity
  to vectorize.

The [contracts](src/pairs.spec.mkt) specify every cell, including the
singleton and empty cases. A mismatched length preserves the entire
output. `pairs::equivalent` calls all three functions on separate
buffers of equal length and proves equality of their final contents.
On a mismatch the buffers must start equal. With matching lengths,
their initial contents are unrestricted. All additions fit in `u16`.

The proof uses native source invariants and ordinary `kamotsu check`.
The automatic independent-reduction rule cannot infer this shifted
read. For a carry depending on a whole prefix, see
[the prefix scan](../learn-prefix-fusion/README.md).

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-carried-fusion
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/carriedbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The [driver](bench/src/main.mkt) tests all 65,536 byte pairs as
`[a,b,a]` against an independent oracle before timing. It then varies
inputs using feedback and compares each candidate against `split` on
the same seed. For each length, take the median of 16 alternating
`split_ms / candidate_ms` ratios. A ratio below one favors `split`.

Try changing `cell + previous` in the fused assignment to
`if i == 17 { cell + cell } else { cell + previous }` in the temporary
copy. The short examples miss this fault. The universal prefix
invariant in `joined` fails with `K0201`. Using `x[i]` in place of
`x[i - 1]` in the direct-window version likewise fails its invariant.

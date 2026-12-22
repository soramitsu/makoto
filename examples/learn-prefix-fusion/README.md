# Fuse a producer with a running prefix sum

The [scan library](src/scan.mkt) handles a genuine feedback dependency.
First double each input byte in `u16`, then compute the inclusive sum
capped at 255. For `[127,0,1,9]` the result is `[254,254,255,255]`.
Every earlier input can affect the next result until the sum saturates.

`split` materializes the doubled cells and then scans them. `joined`
computes and consumes each transformed cell in the same iteration.
`fast` switches to filling 255s once it reaches saturation. It stops
reading the input but still writes the entire output.

[The recursive specification](src/scan.spec.mkt) defines the exact
value of each prefix. The loop proof relates the carry to that
specification and quantifies over every completed output cell.
In the fill loop the next contribution is nonnegative, so a saturated
prefix stays saturated. `scan::equivalent` proves equality of three
separate output buffers of equal length. A length mismatch preserves
their contents, in which case they must agree initially. There is no
bound on the number of iterations in the proof.

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-prefix-fusion
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/prefixbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The [native benchmark](bench/src/main.mkt) checks all 65,536 inputs of
the form `[a,b,a]` against a wide unscaled accumulator. It then compares
`joined` and `fast` separately against `split` at lengths 17, 256 and
4,096. Sparse inputs stay below the cap and dense inputs reach it early
when long enough. Each batch changes the first reading and samples a
rotating output cell. Use the median of the 16 alternating
`split_ms / candidate_ms` ratios for each case.

In a scratch copy change the scan guard in `fast` to `carry < 254`.
The source checker must reject the handoff to the fill loop. A sum
of 254 can still be followed by a zero, which leaves it at 254.
For a dependence on just one prior cell see
[adjacent-cell fusion](../learn-carried-fusion/README.md).

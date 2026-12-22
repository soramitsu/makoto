# Discover cubic and quartic loop invariants

The [`power` library](src/power.mkt) learns a polynomial for the
running state of this family of loops. The input to discovery includes
a description of the loop and a trace of consecutive states beginning
at count zero.

```text
state(0)   = base
state(i+1) = state(i) + cubic*i³ + square*i² + linear*i + bias
```

For example, take `base = 0` and the increment `3*i² + 3*i + 1`.
The first five states are `[0, 1, 8, 27, 64]`. The fitted state
polynomial is `i³`. The [quartic example](../learn-loop-infer/higher/src/quartic.mkt)
starts at −7 and adds `-i³ + i² + 4*i - 8`. The fitted relation is

```text
12 * state(i) = -3*i⁴ + 10*i³ + 15*i² - 118*i - 84
```

For automatic annotation of a Makoto source file, see
[`carrycli`](../learn-loop-infer/README.md). For a trace already
available in memory, call `power::discover` with a `power::Loop`
and a slice of `i128` values.

## Discovery and verification

1. Take the first five states and form their first through fourth
   forward differences. Expand the Newton interpolant in powers of
   the index. Multiplying by 12 keeps every coefficient integral for
   this update family. An odd fourth difference is rejected.
2. Replay the entire trace against the proposed polynomial, including
   points after the five used for fitting. The proposal code has no
   access to the loop coefficients.
3. Check the initial value and the four coefficients of the forward
   difference against the supplied loop. [`power::advance`](src/power.proof.mkt)
   propagates this equality one Horner multiplication at a time.
   Together with initialization, this proves the relation at every
   count, including counts outside the trace.

The loop coefficients and seed use `i16`. The index is `u16`, so
discovery accepts traces of 5 through 65,536 states. The learned
coefficients use `i32` and the accumulation uses `i128`. The fitter
checks bounds before narrowing. Unsupported or inconsistent traces
return `None`.

`power::direct` evaluates a rule in a fixed number of operations.
For arbitrary hand-built rules the signed quotient truncates toward
zero. [`power::equivalent`](src/power.spec.mkt) checks the rule and
proves that accepted rules give an exact quotient equal to the
original loop result for every `u16` count.

## Repeated short predictions

[`short::prepare`](cache/src/short.mkt) precomputes the first eight
values in a fixed array. `short::predict` reads that array at counts
0–7 and uses the polynomial for every other count. The
[contract](cache/src/short.spec.mkt) covers the whole input domain,
including the transition from 7 to 8. Store the prepared model when
short counts recur. For a single prediction or mostly longer counts,
call `power::direct` without paying construction and lookup overhead.

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-higher
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/higherbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The [first driver](bench/src/main.mkt) compares refitting with reusing
a rule, then compares iteration with direct evaluation at counts 0–7,
32–39 and 128–135. The refit baseline uses existing traces. Each case
alternates order over 16 pairs and requires identical checksums.

Continue in the same shell to exercise the short-count cache.

```sh
cache="$out/lib/cache"
mkdir -p "$cache/bench"
cp -R "$pkg/cache/Kamotsu.toml" "$pkg/cache/src" "$cache/"
cp -R "$pkg/cache/bench/Kamotsu.toml" "$pkg/cache/bench/src" "$cache/bench/"
kamotsu --package "$cache" check --strict-dependencies
kamotsu --package "$cache" proof-coverage --report "$out/cache.json"
kamotsu --package "$cache" test --native
b="$cache/bench"
bin="$b/target/release/cachebench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/cache-policy.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$out/cache-policy.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/cache-timings.txt"
cat "$out/cache-timings.txt"
```

The [cache driver](cache/bench/src/main.mkt) checks all 65,536 counts
against independent closed forms for a cubic and a quartic before
timing. Its workloads cover short, long and alternating requests,
plus construction with a fresh seed on every call. Take the median of
the paired baseline time divided by candidate time for each workload.

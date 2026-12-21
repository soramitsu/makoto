# Infer a loop invariant from state transitions

[This Makoto library](src/carry.mkt) learns a rule for a loop with an
immutable input `x`, zero-based counter `i` and signed carry `c`.

```text
initial    c = seed*x + base
update     c = feedback*c + clock*i + input*x + bias
candidate  c = slope*i + weight*x + offset
```

[The source analyzer](../learn-loop-infer/README.md) uses this library to
turn a loop into an annotated Makoto function. To fit a rule from a trace
directly, give `carry::discover` the loop and a slice of `Transition`
records. Each record has `i`, `x`, `before` and `after`.

## Why a candidate is safe to use

Take an initial state of `5*x + 7` and an update of
`2*c - 3*i - 5*x - 4`. The first two observations might be

| i | x | Before | After |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 7 | 10 |
| 0 | 1 | 12 | 15 |

The change in one step gives a slope of 3. Subtract the counter term
from two states at different inputs to get weight 5 and offset 7.
The fit must explain **every** observed transition exactly. It must
also agree with initialization and satisfy three coefficient identities.

```text
feedback*slope  + clock = slope
feedback*weight + input = weight
feedback*offset + bias  = offset + slope
```

Changing the clock coefficient to −4 leaves both samples unchanged.
[The checker](src/carry.spec.mkt) rejects that fit. The
[induction lemma](src/carry.proof.mkt) proves those identities imply
the next carry has the proposed form at every reachable step.
`carry::iterate` and `carry::direct` then have the same result on the
entire `u32` parameter and count domain for a certified rule.

Loop and rule coefficients are `i16`. Trace indices and parameters use
`u16` and trace values use `i32`. The implementation uses wider integer
intermediates. Fewer than two distinct inputs, a fractional or out-of-range
fit, inconsistent observations, or failed induction yield `None`.
Keep the returned rule with the loop that certified it. Recheck with
`proves` if the loop changes. `direct` by itself just evaluates a rule.

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-invariants
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/invariantbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The [benchmark](bench/src/main.mkt) checks extreme inputs and compares
a cached direct evaluation with fitting again and with iterating 1, 8
and 64 steps. Use the median of the 16 alternating
`baseline_ms / direct_ms` ratios per workload. The refit case includes
generating the trace.

For negative controls, remove either `replay` or `proves` from the
acceptance condition in a scratch copy. In each case `check` must
reject the corresponding postcondition of `discover`.

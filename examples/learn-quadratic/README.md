# Learn a quadratic loop invariant from transitions

[`quad::discover`](src/quad.mkt) accepts a loop description and
observations `(i, x, before, after)`. The counter starts at zero.
One execution holds the input `x` fixed and increments the counter by
one per step.

```text
c(0, x)     = seed*x + base
c(i+1, x)   = c(i, x) + clock*i + input*x + bias
```

The learned relation includes both a quadratic term and a product of
the loop index and input.

```text
c(i, x) = curve*i*(i-1)/2 + mixed*i*x + slope*i + weight*x + offset
```

## How discovery and proof work

1. Pick three observations with non-collinear `(i, x)` coordinates.
   The differences `after - before` form a plane. Solve for its two
   slopes and intercept using signed `i128` intermediates.
2. Subtract accumulated increments from the observed values at two
   distinct inputs. Fit the weight and offset of the starting value.
   The proposal step has no access to the teacher coefficients.
3. Replay **every** before and after value. This rejects deviations
   in unused rows and fractional solutions rounded by integer division.
   Reject rank-deficient data and coefficients outside `i16`.
4. Independently check the proposed initial state and its forward
   difference against the loop. The [contracts](src/quad.spec.mkt)
   require both checks whenever discovery returns `Some`. `None`
   indicates that no certified rule was found by this procedure.

The [induction lemma](src/quad.proof.mkt) expands the polynomial at
`i + 1`. Both `quad::iterate` and `quad::direct` prove the same
identity for twice the result, avoiding division in the contracts.
The direct evaluation halves the even factor before multiplying.
The loop uses the teacher coefficients and the proved rule as a
witness. Its transition does not read the rule. The proof covers all
`u16` inputs and counts, including zero, for the supported signed
`i16` coefficients. Values and observations use `i64`.

## Example

For `seed = -2`, `base = 11`, `clock = 3`, `input = 5` and `bias = -7`,
three transitions suffice.

| i | x | Before | After |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 11 | 4 |
| 1 | 0 | 4 | 0 |
| 0 | 1 | 9 | 7 |

The recovered function is `3*i*(i-1)/2 + 5*i*x - 7*i - 2*x + 11`.
At the unseen point `(i=2, x=3)` the value is 24. Changing the initial
offset in the teacher invalidates this rule even if the three rows
still fit. More executable examples cover off-origin rows, repeated
points, collinearity, held-out contradictions and extreme endpoints.

To infer the relation from a Makoto function, use
[`carrycli`](../learn-loop-infer/README.md). Its
[generated examples](../learn-loop-infer/polynomial/src) include
constant-time evaluations checked against the annotated loops.

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-quadratic
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/quadbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

[The native benchmark](bench/src/main.mkt) compares repeated fitting
with a cached rule, then measures iteration versus direct evaluation
at counts 1, 17 and 256. Each case checks outputs before timing and
compares checksums on identical pseudorandom inputs for 16 alternating
pairs. The `refit` baseline includes trace generation and certification.
For each group take the median of `baseline_ms / direct_ms`.

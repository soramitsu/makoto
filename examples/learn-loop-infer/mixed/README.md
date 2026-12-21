# Multivariate loop invariants

[carrycli](../README.md#try-it) recognizes a loop over two independent
parameters and a count. It reads the seed and increment expressions and
collects signed products into three polynomials. It emits an annotated
copy of the source. The executable loop remains intact.

| Input | Inferred property | Checked output |
| --- | --- | --- |
| [Cross products](inputs/cross.mkt.in) | `4*y*i*x - x*y*i` contributes `3*x*y` to the index coefficient. | [cross::gain](src/cross.mkt) |
| [Squared inputs](inputs/squares.mkt.in) | Curvature changes sign with `right² - left² - 3`. | [squares::spread](src/squares.mkt) |

## Reading the result

For a seed `A(x,y)` and an increment `B(x,y) + i*C(x,y)`, summing the
first `n` updates gives `A + n*B + n*(n-1)*C/2`. For `gain` the analyzer
recovers

```text
A = 7 - 3*x + 5*x*y
B = 9 + 4*x - 2*x*y
C = 2 - y + 3*x*y
```

At `x = 1` and `y = 2`, the initial value is 14. The increments start
at 9 and increase by 6 per step. After two steps the result is 38.

The generated invariant uses twice the carry to keep the equality
integral. [mixed::advance](src/mixed.proof.mkt) proves preservation by
one update for symbolic coefficients. The emitted call also proves the
actual increment matches the recovered polynomial. A separate bound of
`2^80 * (i + 1)` on the carry leaves room for the signed `i128` update.
Each term has at most three factors below `2^16` and a multiplier of
magnitude at most `2^15`. Even the loose bound of one term per source
byte fits under the CLI's 16 KiB input limit.

The [direct functions](src/direct.mkt) reuse the recovered coefficients
and share repeated products. [mixed::evaluate](src/mixed.mkt) halves the
even member of `n` and `n - 1` before multiplying, then widens the final
expression to `i128`. The work per query is independent of `n`.
[direct::equivalent](src/direct.spec.mkt) calls both loops and both
optimized functions, with an unconditional `ensures result` across all
three `u16` arguments. The direct wrappers are written explicitly.
The CLI generates the loop annotations only.

## Supported source

Follow either input's declarations and update order. Give distinct
names to the parameters, counter, carry and temporary. Each of the six
terms `1, x, y, x², xy, y²` may appear repeatedly with either sign in
the seed or the update. The update can also multiply any of them by the
counter once. Cast each factor as `(name as i128)`, use any factor order
and put an optional decimal multiplier last. Every partial coefficient
sum must fit `i16`. The analyzer rejects a squared counter, a third
parameter factor, a count-dependent increment, a non-unit stride or
multiplication by the incoming carry.

Discovery here is symbolic and requires the recurrence source. For a
model trained from a grid of observations see the [multivariate fitter](../../learn-multivariate/README.md).
A proposed invariant still requires independent replay against the
function's contract. For a new source, copy the `mixed` module alongside
the generated file and use the [manifest](Kamotsu.toml) as a template.
Writing the contract in the displayed coefficient order helps the
proof checker match high-degree products.

## Reproduction

The [parent walkthrough](../README.md#try-it) regenerates both sources
and compares their bytes. The following runs just this package and its
[native benchmark](bench/src/main.mkt) from the repository root with
Makoto 0.2 on your path.

```sh
set -e
out="$(mktemp -d)"
mixed="$out/mixed"
mkdir -p "$mixed/bench"
cp -R examples/learn-loop-infer/mixed/Kamotsu.toml examples/learn-loop-infer/mixed/src "$mixed/"
cp -R examples/learn-loop-infer/mixed/bench/Kamotsu.toml examples/learn-loop-infer/mixed/bench/src "$mixed/bench/"
kamotsu --package "$mixed" check
kamotsu --package "$mixed" proof-coverage --report "$out/coverage.json"
kamotsu --package "$mixed" test --native
kamotsu --package "$mixed/bench" build --release --native-proofs --unreviewed
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timing.toml"
bin="$mixed/bench/target/release/mixedbench"
kamotsu --package "$mixed/bench" verify --policy "$out/timing.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$mixed/bench" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/mixed.txt"
cat "$out/mixed.txt"
```

The library replayed 228 of 228 goals and all 26 tests and examples
agreed between native execution and the interpreter. The release
benchmark replayed 311 goals and its locked rebuild was byte-identical.
In a scratch copy, replacing the first `4` multiplier in the `gain`
increment with `5` still produced an annotation, but `kamotsu check`
rejected the original postcondition. Repeating the counter factor
instead of `x` in the same term made the CLI exit with status 1 and
write no output.

## Native measurements

The driver checks a separately regrouped formula on 304 input triples
before timing. It combines all pairs from `0, 1, 17, 65535` with each
measured count and the counts `0, 1, 65535`. Both paths receive the same
changing inputs and counts, and the driver requires matching rolling
checksums. Each row covers 16 alternating pairs of 2,097,152 calls per
half.

| Function | Counts | Median loop / direct | Direct wins |
| --- | --- | ---: | ---: |
| `gain` | 25–32 | 13.13× | 16/16 |
| `gain` | 249–256 | 90.90× | 16/16 |
| `spread` | 25–32 | 28.33× | 16/16 |
| `spread` | 249–256 | 286.90× | 16/16 |

These are paired medians of `generated_ms / optimized_ms` from one
macOS Arm64 release run. The fastest direct batches took 5 ms and system
load varied. Treat the ratios as local measurements. The separate
[source benchmark](../README.md#native-measurements) reports discovery
time as family 9.

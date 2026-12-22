# Proving a loop with two changing values

Both examples start with `x = 2` and `y = -5`. On each step, `x`
decreases by three and `y` accumulates the same polynomial in `x`
and the counter `i`. Moving the read of `x` changes the first result.

| Read of `x` | First increment | State after one step | State after two steps |
| --- | ---: | --- | --- |
| [Before the update](inputs/before.mkt.in) | 7 | `[-1, 2]` | `[-4, 11]` |
| [After the update](inputs/after.mkt.in) | 13 | `[-1, 8]` | `[-4, 50]` |

In [the first loop](src/before.mkt), the temporary captures the old
position. The assignment to `x` occurs before the assignment to `y`,
but both operands of `x*x` still come from the old state. In [the
second loop](src/after.mkt), the same temporary reads the new position.
The [source analyzer](../src/discover.mkt) locates that read and emits
invariants for both states. The executable statements stay in place.

## How discovery works

For an initial position `x0` and stride `s`, the loop head satisfies
`x = x0 + s*i`. Substitute `r + s*i` at the point of the read, with
`r = x0` for an old value and `r = x0 + s` for a new one. Both inputs
use the increment

```text
2*x*x + 3*x*i - 4*x + i*i - 2*i + 7
```

Collecting powers of the counter gives `a*i² + b*i + c`.
The sum over the first `n` steps has the exact integer representation

```text
6*y = ((2*a*n + 3*(b-a))*n + (a-3*b+6*c))*n + 6*y0
```

| Read | Increment after substitution | Six times the second state |
| --- | --- | --- |
| Before | `10*i² - 8*i + 7` | `20*n³ - 54*n² + 76*n - 30` |
| After | `10*i² + 19*i + 13` | `20*n³ + 27*n² + 31*n - 30` |

The analyzer computes signed coefficients directly from the expression.
[The induction lemma](src/coupled.proof.mkt) checks an actual step
against the substituted increment and proves preservation of the cubic.
Changing the placement of the update while retaining the old contract
leaves the postcondition for `result[1]` open. The first component
alone cannot detect that change.

The [general evaluator](src/coupled.mkt) accepts signed `i64` numerator
coefficients and uses `i128` for intermediate products. A supplied rule
uses division by six with truncation toward zero. For these verified
loops, the numerator is exactly divisible by six even for negative
totals. The [specialized evaluator](src/direct.mkt) uses `i64`
arithmetic throughout the cubic calculation. The smaller coefficients
in the two examples make this safe. [direct::equivalent](src/direct.spec.mkt)
proves both implementations equal both components of their respective
teachers for every `u16` count, including zero and 65,535. The CLI emits
proof annotations. The evaluator wrappers are explicit Makoto functions
using the inferred coefficients.

## Supported source

Use a public function taking one `u16` count and returning `[i128; 2]`.
Declare two mutable `i128` states initialized with signed decimal
literals, then a `u16` counter starting at zero. Keep the bindings distinct.
The first state advances by one nonzero constant using `x = x + k`
or `x = x - k`. The second adds a named local `delta` computed as a
signed sum of products in `1, x, i, x*x, x*i, i*i`. Cast each occurrence
of the counter as `(i as i128)` and put a decimal multiplier last.
Repeated terms and either product order are accepted. Initial values,
stride and each partial coefficient sum must fit `i16`.

The three accepted statement orders are

| Family | Statements in order |
| --- | --- |
| 10 | Compute `delta`, update `y`, update `x` |
| 10 | Compute `delta`, update `x`, update `y` |
| 11 | Update `x`, compute `delta`, update `y` |

Finish the loop with a unit counter increment, then return `[x, y]`.
Keep the `coupled` module in the package for proof replay. An update
that depends on the second state, an extra write, a term of degree
above two, or cancellation of all terms involving `x` is outside this
grammar. These are triangular dependencies. Arbitrary mutually recursive
polynomial systems require additional analysis.

The CLI accepts up to 16 KiB of source. Over the `u16` domain the first
state's magnitude is at most `2^31`. A product of two such values and a
signed `i16` multiplier has magnitude at most `2^77`. Even allowing one
such term per source byte leaves room under the generated per-step
bound of `2^96`. Multiplying that bound by `i + 1` is safe in `i128`.
The checker verifies the bounds in the actual program.

## Reproduction

The [parent walkthrough](../README.md#try-it) builds the native CLI
and compares regenerated sources byte for byte. Its
[measurement commands](../README.md#native-measurements) include
both classification and execution. To check just this package with
Makoto 0.2 on the path, start at the repository root.

```sh
set -e
out="$(mktemp -d)"
paired="$out/coupled"
mkdir -p "$paired/bench"
cp -R examples/learn-loop-infer/coupled/Kamotsu.toml examples/learn-loop-infer/coupled/src "$paired/"
cp -R examples/learn-loop-infer/coupled/bench/Kamotsu.toml examples/learn-loop-infer/coupled/bench/src "$paired/bench/"
kamotsu --package "$paired" check
kamotsu --package "$paired" proof-coverage --report "$out/coupled.json"
kamotsu --package "$paired" test --native --sanitize
kamotsu --package "$paired/bench" build --release --native-proofs --unreviewed
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timing.toml"
bin="$paired/bench/target/release/coupledbench"
kamotsu --package "$paired/bench" verify --policy "$out/timing.toml" --unreviewed "$bin.ofuda" "$bin"
cp "$bin" "$out/first"
kamotsu --package "$paired/bench" build --release --locked --native-proofs --unreviewed
cmp "$out/first" "$bin"
"$bin" > "$out/coupled.txt"
cat "$out/coupled.txt"
```

The library replayed 246 of 246 goals. All 29 tests and examples agreed
with the interpreter in regular native, AddressSanitizer and ThreadSanitizer
runs. The benchmark replayed 328 goals, passed release verification and
rebuilt identically under `--locked`. The analyzer replayed 1,511 goals
and all 143 tests and examples passed the same three native checks.
All twelve earlier example annotations regenerated byte for byte.

## Negative control

After the [parent walkthrough](../README.md#try-it), move the position
update across the read in a new copy. Leave the output contract alone.
The CLI still recognizes a valid loop. Its inferred second component
changes to the formula for the later read, so `kamotsu check` must fail
on the old second postcondition.

```sh
set -e
changed="$(mktemp -d)"
cp -R "$paired/Kamotsu.toml" "$paired/src" "$changed/"
sed -e '/^        x = x - 3;/d' -e '/^        let delta = /i\
        x = x - 3;
' examples/learn-loop-infer/coupled/inputs/before.mkt.in > "$changed/moved.mkt.in"
"$tool" "$changed/moved.mkt.in" > "$changed/src/before.mkt"
if kamotsu --package "$changed" check > "$changed/check.log" 2>&1; then
    exit 1
fi
grep 'before::original.*postcondition.2' "$changed/check.log"
```

On the checked version this left one of 246 obligations open. Changing
the same increment to depend on the accumulator itself made the CLI
exit with status 1 and write no bytes.

## Native measurements

The [driver](bench/src/main.mkt) first checks both output components
against independent sums of integers and squares at every measured
count and at 0, 1 and 65,535. Each trial runs the three paths on the
same stream of 4,194,304 changing counts. The driver compares rolling
checksums that include both components. The order column uses `0` for
the generated loop, `1` for the general evaluator and `2` for the
specialization. Each of the six orders runs three times. The full
benchmark makes 905,969,664 timed calls and can take several minutes.

| Read | Counts | Loop / general | Loop / specialized | Specialized wins over general |
| --- | --- | ---: | ---: | ---: |
| Before | 25–32 | 98.74× | 108.27× | 8/18 |
| Before | 249–256 | 410.56× | 228.20× | 8/18 |
| After | 25–32 | 79.80× | 33.90× | 5/18 |
| After | 249–256 | 270.09× | 307.41× | 8/18 |

These are medians of per-trial `generated_ms / wide_ms` and
`generated_ms / optimized_ms` from a macOS Arm64 release run. Each direct
path beat the loop in all 72 trials. The machine was heavily loaded and
direct batches ranged from 9 to 433 ms. The measured ratios are sensitive
to scheduling. Narrower arithmetic gave no consistent advantage here.
Use the general evaluator by default unless measurements on your target
justify specializing the coefficients.

[Source classification](../README.md#native-measurements) took a median
of 4.76 µs per old-state input and 4.88 µs per updated-state input. Those
times include reading tokens and deriving coefficients. File I/O, text
output and proof replay happen separately.

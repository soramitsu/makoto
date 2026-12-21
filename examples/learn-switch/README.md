# Learning feedback that changes sign

The `alternating` package discovers two integer gaps from consecutive
observations of a scalar state. Each step branches on the current value.

```text
x > 0     ⇒  x' = −a − x
x ≤ 0     ⇒  x' =  b − x
```

Both gaps must be strictly positive. The two affine pieces have different
intercepts, so one global affine map cannot describe the update. Each
nonzero value changes sign, and zero maps to b. The magnitude grows
without bound over mathematical integers. Starting at 1 with gaps 2 and
3 gives `1, −3, 6, −8, 11, −13, …`.

The [native library](src/flip.mkt) learns the gaps once and forecasts in
constant time. [Contracts](src/flip.spec.mkt) and a [proof](src/flip.proof.mkt)
cover arbitrary starting states, all nonnegative counts and runtime
overflow. No training history is needed to answer a query.

## Example

In a caller returning `bool`, fit from a positive start and query a
previously unseen negative start. The independent teacher specifies
signed intercepts for positive inputs and all other inputs.

```makoto
let t = flip::Teacher { positive: -2, other: 3 };
let trace = [1i128, -3, 6, -8, 11];
let model = match flip::discover(t, &trace) {
    Some(m) => m,
    None => { return false; },
};
flip::certified(t, model, -4, 7) == Some(22)
```

- `learn` uses the first two transitions to infer the gaps. Each adjacent
  sum equals the active intercept. Sign alternation supplies one sample
  from each branch. All points are replayed, with at least one observation
  excluded from fitting.
- `proves` checks both intercepts against the independently supplied
  teacher. `discover` combines learning and certification. A trace by
  itself certifies agreement only with the observations.
- `run` executes each teacher step. `forecast` evaluates the supplied
  model directly. `certified` rechecks the model and returns the forecast
  with a postcondition against the teacher.

## All-input equivalence

Let h be the number of complete pairs of steps and let d = h(a+b).
After a pair the input belongs to the same sign class. Positive inputs
increase by a+b and nonpositive inputs decrease by a+b. Induction on h
therefore gives the following formula.

| Initial state | After 2h steps | After 2h+1 steps |
| --- | --- | --- |
| x > 0 | x + d | −a − d − x |
| x ≤ 0 | x − d | b + d − x |

The proof holds for every mathematical integer x and every nonnegative
integer count. The `lost` lemma also proves that an out-of-range state can
never reenter the signed 128-bit interval. This matters because the
negative limit has one extra magnitude. The tests include a first step
from `i128::MAX` to exactly `i128::MIN`, followed by overflow.

For a valid teacher and model, both evaluators return `Some` of the
mathematical answer if it fits and `None` otherwise. They also reject
invalid inputs to their respective APIs. Executable counts use `usize`
and states use `i128`. Model gaps are positive `u32` values, so even the
largest pair offset plus one gap fits within `i128`. The teacher uses
signed `i64` intercepts. Only teachers with the specified signs and
representable gaps can receive a certificate. Other thresholds, slopes
and update families are outside this model.


## Reproduction

Run from the repository root with Makoto 0.2 tools on your path.
The temporary directory keeps build artifacts and generated locks out
of the source tree.

```sh
set -e
export KAMOTSU_EVIDENCE_CACHE=off
out="$(mktemp -d)"
b="$out/bench"
mkdir -p "$b"
cp -R examples/learn-switch/Kamotsu.toml examples/learn-switch/src "$out/"
cp -R examples/learn-switch/bench/Kamotsu.toml examples/learn-switch/bench/src "$b/"
kamotsu --package "$out" check
kamotsu --package "$out" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out" test --native --sanitize --coverage-report "$out/tests.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/flipbench"
cp "$bin" "$out/first"
cp "$bin.ofuda" "$out/first.ofuda"
kamotsu --package "$b" build --release --native-proofs --locked --unreviewed
cmp "$out/first" "$bin"
cmp "$out/first.ofuda" "$bin.ofuda"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
kamotsu --package "$b" verify --unreviewed --policy "$out/Kotowari.toml" "$bin.ofuda" "$bin"
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

All 159 library obligations replayed. The interpreter, checked native,
ASan and TSan runs each passed all 22 tests and examples, with 60 of 60
executable lines covered. Independent S0 verification accepted all 202
release obligations. The locked rebuild reproduced the binary and Ofuda
byte for byte. The local `--unreviewed` rehearsal trusts the native backend
and does not provide independent approval of the specification.

Four scratch mutations were rejected with K0201. The mutations changed
which branch handles zero, reversed the parity test, omitted a teacher
intercept check, and dropped the last validation point.

## Native measurements

The [driver](bench/src/main.mkt) learns gaps 2 and 3 from eight
observations starting at 1. Before timing, it rejects a bad holdout
and compares all three paths with an independent stepping oracle on 64
starting values from −32 through 31 and every count through 127. It
checks overflow. The closed form also predicts 46,116,860,184,273,879,038
from zero at `usize::MAX` on the 64-bit host.

The two methods receive identical pseudorandom starting values and
counts, and their checksums must agree.
The benchmark alternates which side runs first across 16 pairs. Teacher
executes the loop from the queried input. Refit selects one of four
overlapping five-observation windows per query, repeating fitting, replay
and certification before predicting. Verify repeats just the teacher
check before predicting. The closed form reuses the previously checked
model. Times are median batch durations in milliseconds on macOS arm64.

| Baseline | Counts | Calls per method | Baseline ms | Closed form ms | Closed form faster |
| --- | --- | ---: | ---: | ---: | ---: |
| Teacher | 0–7 | 4,194,304 | 321.5 | 7 | 15/16 |
| Teacher | 120–127 | 1,048,576 | 1,709.5 | 2 | 16/16 |
| Refit | 120–127 | 4,194,304 | 534 | 8 | 16/16 |
| Verify | 120–127 | 4,194,304 | 7.5 | 11 | 4/16 |

Checksums matched in all 64 pairs. The closed form was faster
than direct stepping in 31 of 32 comparisons. The process received
about 17% of one CPU and some batches measured as little as one
millisecond. Treat the speed ratios as noisy. Rechecking a fixed teacher
can be optimized out of the inner loop, and these measurements do not
show a reliable benefit from skipping that check.

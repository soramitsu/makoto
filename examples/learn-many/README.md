# Learning a vector of polynomial trajectories

`manybody` is a native Makoto library. It learns one polynomial per state
channel from consecutive observations of a loop, then checks the complete
vector against a supplied polynomial update. The number of channels,
polynomial degree, number of terms and choice of dependencies are runtime
inputs.

## Three changing channels

Let the initial state be `[0, 1, 2]` and count from zero. Read all operands
from the previous state before replacing any channel.

```text
x' = (y − x)²
y' = (z − y)² + n + 2
z' = (y − x)² + 2n + 4
```

Channel j follows `n² + j(n+1)`. Each squared difference equals `(n+1)²`
along this trajectory. The [executable example](src/many.mkt) called
`three_changing_channels` expands the squares, fits three states, reserves
the next two and predicts all three entries at count one billion. It also
checks rejection of a changed coefficient and a corrupted holdout.

### Encode the teacher

The module `many` exposes an instruction `Op { tag, dest, coefficient }`.
Each tag-zero instruction starts a monomial, giving its zero-based output
and signed `i128` coefficient. A following tag of 1 multiplies by the count
and a tag of `2 + j` multiplies by old channel j. Set the other two fields
of each factor to zero. Repeating factors builds higher powers. Monomials
for any output can occur anywhere in the program. They add together and
an omitted output is zero.

For example, this monomial contributes `−2xy` to the first output.

```makoto
let cross = [
    many::Op { tag: 0, dest: 0, coefficient: -2 },
    many::Op { tag: 2, dest: 0, coefficient: 0 },
    many::Op { tag: 3, dest: 0, coefficient: 0 },
];
```

### Fit once, then query

Given the full `code` in the example, a caller uses the following buffers.

```makoto
let initial = [0i128, 1, 2];
let obs = [0i128,1,4,9,16, 1,3,7,13,21, 2,5,10,17,26];
let mut coeff = [0i128; 9];
let mut state = [0i128; 3];
let mut row = [0i128; 3];
let mut work = [0i128; 3];
let ok = many::discover(&initial, &code, &obs, 2, &mut coeff,
                        &mut state, &mut row, &mut work);
if !ok { return false; }
let predicted = many::forecast(&coeff, 1000000000, &mut state, &mut row, &mut work);
if !predicted { return false; }
```

For C channels, W training observations and H holdouts per channel,
provide C entries for each state, C × (W + H) observations in channel
order, C × W coefficients and W entries each for `row` and `work`.
All three sizes C, W and H must be positive. The discovered Newton rows
in the example are `[0,1,2]`, `[1,2,2]` and `[2,3,2]`. Each row stores
successive forward differences at zero, including any trailing zeros.

| Function | Purpose |
| --- | --- |
| `advance` | Evaluate one simultaneous teacher step into a separate output slice. |
| `discover` | Fit each row using [trace inference](../learn-newton/trace/README.md), replay the holdouts and call `proves`. |
| `proves` | Check initial values and every polynomial update independently of fitting. |
| `forecast` | Evaluate the supplied rows at a chosen count. It accepts any correctly shaped table. |

Use the certificate only for the same initial state, code, row width
and unchanged coefficients. Recheck imported or modified tables with
`proves`. Discard mutable outputs after any failure. Malformed programs,
invalid dimensions, insufficient scratch space, inconsistent observations,
failed identities and arithmetic overflow all lead to rejection.

## Why finitely many checks suffice

The [specifications](src/many.spec.mkt) describe both the teacher on
ordinary input states and the laws after substituting the learned
trajectories. Each candidate row has degree below W. A monomial containing
`a` count factors and `b` old-channel factors therefore has degree at most
`a + b(W−1)`. Let B be the maximum of W and one more than each such bound.
The checker compares every candidate at `n+1` with its teacher update at
`n` for each n from 0 through B−1. The three-channel example uses B = 5.

The [proof](src/many.proof.mkt) establishes the vanishing Bth difference
of each residual using the product identity
`Δ(fg) = (Δf)g + f(Δg) + (Δf)(Δg)`. The first B zero residuals imply
zero initial differences, which propagate to all nonnegative counts.
`identity` states this result over mathematical integers. `preserves`
proves that applying the original program to a state matching all rows
gives the next candidate for any requested output. The initial-state check
supplies the induction base.

The proof concerns the trajectory from the specified initial state.
General polynomial updates can generate exponential or irregular
trajectories with no polynomial fit. Runtime counts are `usize` and values
are signed `i128`. All-count mathematical equality does not guarantee
that the teacher and forecast fit machine integers or overflow at the same
intermediate steps. Both routines check arithmetic and can fail even if
cancellation would make the final value fit.

## Performance and reproduction

The teacher and checker interpret the program separately for each output.
One step scans C times the program length. The forecast reads packed
coefficients without interpreting the teacher. For W up to three, it pairs
neighboring rows for the [checked logarithmic evaluator](../learn-coupled/README.md).
The final odd row uses one result of that evaluator. Wider rows use
[Newton scalar evaluation](../learn-newton/README.md), which trims unused
coefficients and may still need work linear in the count.


Use Makoto 0.2 tools on the path and run from the repository root.
This keeps generated locks and release artifacts in the temporary tree.

```sh
set -e
out="$(mktemp -d)"
lib="$out/learn-many"
b="$lib/bench"
for dep in learn-newton learn-newton/trace learn-coupled learn-many learn-many/bench
do
    mkdir -p "$out/$dep"
    cp -R "examples/$dep/Kamotsu.toml" "examples/$dep/src" "$out/$dep/"
done
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/tests.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
cp "$b/target/release/manybench" "$out/first"
cp "$b/target/release/manybench.ofuda" "$out/first.ofuda"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
bin="$b/target/release/manybench"
cmp "$out/first" "$bin"
cmp "$out/first.ofuda" "$bin.ofuda"
kamotsu --package "$b" verify --unreviewed --policy "$out/Kotowari.toml" "$bin.ofuda" "$bin"
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The interpreter checks contracts during execution. For performance
measurements use the release binary. The `--unreviewed` commands request
a local S0 rehearsal without independent approval of the specification.

All 98 tests and examples passed in the interpreter and agreed in the
checked native, ASan and TSan builds. Line coverage for
`src/many.mkt` reached 228 of 230 lines. The tests include swapping
seventh powers between the first and eighth channels, rejecting the
zero trajectory under the law `n(n−1)`, and checked overflow.

Proof coverage replayed 1,644 library obligations including dependencies,
597 of them in `many`. Verification independently replayed all 1,815
release obligations. A locked rebuild reproduced both the executable
and its Ofuda byte for byte. In separate scratch copies S0 rejected three
mutations with K0201. These assigned zero degree to old-channel inputs,
inverted the update equality test, and allowed a one-past-end factor
in the prefix proof.

## Native measurements

The [benchmark](bench/src/main.mkt) constructs a nonlinear ring for
three and eight channels, taking squared differences between channels
j and j+1 and using the first two channels for the final row. Each law
adds `jn + 2j`. The program contains twelve operations per output.
The benchmark rejects a corrupted final holdout and checks each output
against `n² + j(n+1)` for counts 0 through 15. It additionally checks the
direct forecast at one billion.

Each row below summarizes 16 alternating pairs. Both methods receive the
same pseudorandom sequence of counts from 8 through 15 and checksum every
output. The teacher starts at the initial state for each query. Refit
repeats fitting, replay, certification and forecasting per query.
The forecast column reuses the original checked table. Values are median
batch durations in milliseconds from the native steady clock.

| Baseline | Channels | Calls per method | Baseline ms | Forecast ms | Forecast faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| Teacher | 3 | 65,536 | 2,877.5 | 6.5 | 16/16 |
| Teacher | 8 | 32,768 | 5,857.5 | 7 | 16/16 |
| Refit | 3 | 65,536 | 1,243 | 46.5 | 16/16 |
| Refit | 8 | 32,768 | 2,551.5 | 6 | 16/16 |

All 64 checksum pairs matched on the macOS arm64 run. Contention was
severe. The benchmark received about 12% of one CPU and individual
forecast batches ranged from 6 to 271 ms. The three-channel forecast
executes the same work in both comparisons, so the two different medians
show how much scheduling affected these measurements. Rerun on an idle
machine before estimating speedups. The teacher here interprets the
runtime monomials. A hand-optimized closed form can have different costs.

# Polynomial laws with nonlinear feedback

The native Makoto package `nonlinear` learns two polynomial trajectories
from observed states and checks them against independent update laws.
Both laws can use arbitrary integer polynomial combinations of the two
old carries and the current count. A successful certificate proves that
**both trajectories agree with the loop at every nonnegative count**.

For signed trajectories that repeat, [check a cycle](../learn-feedback/periodic/README.md). For arbitrary deterministic updates on a finite domain, [learn the transition table](../learn-feedback/README.md).

For a runtime number of simultaneous states, see [the vector polynomial learner](../learn-many/README.md).

## A two-way example

Start at `(0, 1)`. Let d be the difference `y − x` at the start of each
iteration, then assign both new values simultaneously.

```text
x_next = d²
y_next = d² + d + 1
```

Both laws contain the terms x², xy and y². The new difference equals
`d + 1`, so the loop has the simple closed forms `x(n) = n²` and
`y(n) = n² + n + 1`. The following example gives the learner three
training pairs and reserves the next two. It supplies the original
expanded laws to the checker.

```makoto
let one = law::Op { tag: 0, coefficient: 1 };
let minus_one = law::Op { tag: 0, coefficient: -1 };
let minus_two = law::Op { tag: 0, coefficient: -2 };
let x = law::Op { tag: 1, coefficient: 0 };
let y = law::Op { tag: 2, coefficient: 0 };
let left = [one, y, y, minus_two, x, y, one, x, x];
let right = [one, y, y, minus_two, x, y, one, x, x,
             one, y, minus_one, x, one];
let initial = system::State { x: 0, y: 1 };
let xs = [0i128, 1, 4, 9, 16];
let ys = [1i128, 3, 7, 13, 21];
let mut a = [0i128; 3];
let mut b = [0i128; 3];
let mut wx = [0i128; 3];
let mut wy = [0i128; 3];
let ok = law::discover(initial, &left, &right, &xs, &ys, 2,
                       &mut a, &mut b, &mut wx, &mut wy);
if ok {
    let future = law::forecast(initial, &left, &right, &a, &b, 10, &mut wx);
    // Some(system::State { x: 100, y: 111 })
}
```

The [trajectory fitter](../learn-coupled/README.md) returns Newton
coefficients `[0, 1, 2]` and `[1, 2, 2]`. Index k multiplies `C(n,k)`.
Each law in this example requires five consecutive checks, including
the transition to count five, beyond the supplied observations.

## Write a law

Each slice encodes one complete **next value**. A coefficient starts
a monomial. Subsequent factor instructions multiply that term. The
next coefficient finishes it and starts another term. All completed
terms and the final term are added.

| Tag | Meaning | Coefficient field |
| ---: | --- | --- |
| 0 | Start a term, possibly a constant | Any signed 128-bit integer |
| 1 | Multiply by old x | Zero |
| 2 | Multiply by old y | Zero |
| 3 | Multiply by current count n | Zero |

Repeat factors for powers and use signed coefficients for subtraction.
For example, the instruction sequence `−2, x, y, n, 3` means
`−2xyn + 3`. Every law must begin with a coefficient. Empty and malformed
programs are rejected. The runtime representation imposes no fixed
degree or term-count cap. The laws must already be supplied as sums of
monomials. Callers supply the laws and the learner infers the
trajectories.

| Entry point | Use |
| --- | --- |
| `law::bound` | Check the encoding and compute the number of required transitions for a coefficient width. |
| `law::run` | Execute the two simultaneous laws directly, starting at count zero. |
| `law::proves` | Check a proposed pair of coefficient tables against the initial state and both laws. |
| `law::discover` | Fit from paired observations, check all held-out pairs and call the all-count checker. |
| `law::forecast` | Reuse proved tables with the same initial state and laws. Its preconditions carry the certificate. |

Provide equal numbers of consecutive observations from count zero.
Choose positive training width W and holdout length H so each trace has
W + H entries. Allocate two W-cell coefficient slices and two W-cell
workspaces. Only use the learned tables after a successful check. The
Newton and coupled packages are public dependencies so callers can
also use their row and window APIs.

## Why finite checking suffices

Write A and B for the candidate polynomials. For the left law F the
residual is `A(n+1) − F(A(n), B(n), n)`. The right law uses B as its
target. The [checker](src/law.mkt) computes a separate bound for each
residual. Each occurrence of x or y contributes W−1 to its monomial
degree bound. Each n contributes one. The number of checks is the
maximum of W and one plus the largest monomial degree bound.

The [Makoto proof](src/law.proof.mkt) establishes the product rule for
the forward difference Δ.

```text
Δ(fg) = (Δf)g + f(Δg) + (Δf)(Δg)
```

Every further difference increases at least one factor's difference
order. Induction on program prefixes and orders proves that a sufficiently
high difference vanishes for every term and their sum. Therefore the
residual's difference of order K vanishes everywhere, where K is the
computed bound. Checking zero residual at counts 0 through K−1 supplies
all the lower initial differences. The Newton update then propagates
zero residual to every count. Finally `law::induction` advances both
channels from the same prior pair.

A short observed trace can miss a false law. For instance, `1 + n(n−1)`
agrees with a constant-one candidate at counts zero and one. The checker
requires a third transition and rejects it. This is an executable
[negative example](src/law.spec.mkt).

## Performance and limits

* The checker advances the two candidate rows in place through the
  required transitions. It needs no array proportional to the number
  of checks. The proof is discharged at build time. A successful call
  to `discover` or `proves` supplies the preconditions for later forecasts.
* A row of effective degree at most two uses binary doubling after a
  scan for trailing zeros. Higher degrees use the [Newton scalar
  evaluator](../learn-newton/README.md), with worst-case O(W n) work
  for count n. The two channels may have different effective degrees.
* Coefficients, samples and runtime values are signed 128-bit integers.
  Counts and program lengths are `usize`. Overflow in differences,
  checked multiplication, term accumulation, row updates or bound
  computation rejects the operation. An intermediate can exceed the
  machine range even if the mathematical answer would fit. Discard
  mutable results on failure.
* The all-count result concerns mathematical integers. Returned values
  are proved equal to the mathematical teacher. Direct and accelerated
  evaluation can encounter different machine overflows. General
  polynomial feedback can also produce trajectories with no polynomial
  invariant in the count. Such a system will not pass the certificate.

## Reproduce

Use Makoto 0.2 tools on the path and run from the repository root.
This keeps generated locks and release artifacts in the temporary tree.

```sh
set -e
out="$(mktemp -d)"
lib="$out/learn-nonlinear"
b="$lib/bench"
for dep in learn-newton learn-newton/trace learn-coupled learn-nonlinear learn-nonlinear/bench
do
    mkdir -p "$out/$dep"
    cp -R "examples/$dep/Kamotsu.toml" "examples/$dep/src" "$out/$dep/"
done
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/tests.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
bin="$b/target/release/polybench"
kamotsu --package "$b" verify --unreviewed --policy "$out/Kotowari.toml" "$bin.ofuda" "$bin"
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

All 106 tests and examples agreed across interpreter, checked native,
ASan and TSan execution. Line coverage was 95/95 in `src/law.mkt`.
The coverage check replayed all 1,487 library obligations, including
dependencies. The locked release reproduced the executable and Ofuda
byte for byte. Independent verification replayed all 1,602 benchmark
obligations without proof search or cache hits. These local stage S0
checks use the trusted native backend without specification approval.

Six individual mutations in a scratch copy failed with K0201. They
removed the mixed term from the product rule, assigned zero degree
to x and y, dropped the final required transition, omitted the second
law check, read the already updated x in the teacher, and broke the
checked multiplier's doubling step.

## Native measurements

The [benchmark](bench/src/main.mkt) expands the following laws into
signed monomials of degrees D = 2, 3 and 4.

```text
x_next = (y − x)^D + n + 1
y_next = (y − x)^D + n + y − x + 2
```

Starting from `(0, 1)`, independent closed forms give
`x(n) = n^D + n` and `y(n) = n^D + 2n + 1`. The benchmark uses D+1
training states and two holdouts. It rejects a corrupted second holdout,
checks that the certificate uses D²+1 transitions per row and compares
every timed count with the closed forms. The quadratic case also checks
a certified forecast at one billion.

The teacher baseline executes the two laws from the initial state.
The check baseline rechecks the coefficient tables before every
forecast. The refit baseline repeats fitting, replay, holdout validation
and certification before each forecast. The forecast column reuses
the proved tables. Times are median batch durations in milliseconds
on macOS arm64. Each pair uses the same pseudorandom query sequence
and checksums both channels. Each method runs first eight times.

| Baseline | Degree | Counts | Calls per side | Baseline ms | Forecast ms | Forecast faster |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| Teacher | 2 | 8–15 | 131,072 | 610.5 | 8.5 | 16/16 |
| Teacher | 3 | 16–23 | 16,384 | 401.5 | 7.5 | 16/16 |
| Teacher | 4 | 16–23 | 8,192 | 318 | 4.5 | 16/16 |
| Check | 2 | 8–15 | 131,072 | 202 | 9 | 16/16 |
| Refit | 2 | 8–15 | 131,072 | 270 | 8.5 | 16/16 |

All 80 checksum pairs agreed. CPU contention was substantial, and the
timer resolves whole milliseconds. The fourth-degree forecasts took
3–26 ms per batch. Treat the medians as local measurements and retest
on the target workload before estimating savings.

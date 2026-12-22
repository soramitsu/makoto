# Coupled polynomial invariants

The native Makoto library `coupled` learns two polynomial trajectories
from consecutive observed states. It can then check them against an
independently supplied simultaneous loop and prove that **both carries
agree at every nonnegative count**.

For example, start at `(1, 2)` and update the two carries together.

```text
x_next = x + 2x + 2y + 1
y_next = y − 2x − 2y
```

Both updates read the old pair. After one step the result is `(8, −4)`.
Reading the already updated x in the second row would give `(8, −18)`.
Here x+y grows by one per step. The individual trajectories are
`x(n) = 1 + 6n + n²` and `y(n) = 2 − 5n − n²`.

For arbitrary-degree terms involving both old carries, see [nonlinear feedback](../learn-nonlinear/README.md).

## Learn and certify

```makoto
let xs = [1i128, 8, 17, 28, 41];
let ys = [2i128, -4, -12, -22, -34];
let mut x = [0i128; 3];
let mut y = [0i128; 3];
let mut work = [0i128; 3];
let fit = system::discover(&xs, &ys, 2, &mut x, &mut y, &mut work);
if fit {
    let t = system::Loop { x0: 1, y0: 2, xx: 2, xy: 2, yx: -2, yy: -2 };
    let p = [1i128, 0, 0];
    let q = [0i128, 0, 0];
    let future = system::certified(t, &p, &q, &x, &y, 10, &mut work);
    // Some(system::State { x: 161, y: -148 })
}
```

The [fitter](../learn-newton/trace/README.md) sees counts zero through
two. Both channels must replay the training samples and the two reserved
pairs at counts three and four. The returned coefficient tables are
`[1, 7, 2]` and `[2, −6, −2]`. Index k multiplies the binomial coefficient
`C(n,k)`. In particular `1 + 7n + 2 C(n,2)` is the first quadratic above.

| Entry point | Behavior |
| --- | --- |
| `system::discover` | Fit both channels with the same positive holdout count. No teacher is needed. |
| `system::proves` | Check the independent initial pair and both polynomial update identities. |
| `system::run` | Execute the supplied loop with simultaneous checked updates. No learned tables are read. |
| `system::forecast` | Evaluate one learned pair at a requested count. |
| `system::certified` | Recheck both identities and return an answer proved equal to the teacher. |
| `system::window` | Produce a contiguous sequence by evolving the two learned rows in place. |

## What the theorem means

For signed 8-bit rates a, b, c and d, the loop adds

```text
Δx(n) = a x(n) + b y(n) + P(n)
Δy(n) = c x(n) + d y(n) + Q(n)
```

The fields `xx`, `xy`, `yx` and `yy` encode these rates in that order.
P and Q are independent polynomials in the step count supplied as
signed 128-bit Newton coefficients. Each row can use both old values.
The library handles constant linear feedback and polynomial forcing.
Products of the carries, changing rate matrices and more than two
simultaneous carries are outside this teacher family.

Let X and Y be the fitted tables, indexed from zero. The
[coefficient checker](src/system.mkt) compares the initial pair and
checks every k in the supplied width.

```text
X[k+1] = a X[k] + b Y[k] + P[k]
Y[k+1] = c X[k] + d Y[k] + Q[k]
```

The entries just beyond the stored tables are implicitly zero. Checking
the final order matters. In the example, changing P from `[1, 0, 0]` to
`[1, 0, 1]` preserves the first three states but violates the last
coefficient identity.

The [proof](src/system.proof.mkt) shows that scaling distributes over
addition, then lifts each identity through any number of Newton row
updates. `system::induction` uses both lifted rows at the same previous
count. Its premises do not mention observations. Successful certification
therefore covers arbitrary mathematical nonnegative counts for the
specified loop. A successful fit alone establishes agreement on the
observed pairs. It cannot identify an arbitrary hidden teacher.

## Evaluation and limits

* Choose width W equal to the number of training pairs. Both traces must
  have the same length W + H with W and H positive. Supply W cells each
  for X and Y, plus a reusable work buffer of at least W cells.
* Pad P and Q with zeros to W cells for `proves` and `certified`.
  `run` accepts shorter nonempty forcing rows and requires a matching
  workspace for each. The benchmark uses this to omit padded work.
* The two trajectory degrees can differ. For each row, all coefficients
  above order two are inspected. When they vanish, `forecast` uses
  logarithmically many steps in the count. A row with value v, first
  difference d and second difference q changes to `(v, 2d+q, 4q)` when
  the sampling interval doubles. An odd remaining count is shortened by
  one ordinary step before doubling. Proofs justify both transitions.
* Higher degrees use the [general Newton evaluator](../learn-newton/README.md)
  with O(W n) worst-case work per scalar. A window starting at S with
  length L costs O(W (S + L)) and needs a W-cell workspace per channel.
  Both output slices must have length L. Use single forecasts for
  isolated distant quadratic queries.
* Counts are `usize`. The implementation checks arithmetic with signed
  128-bit storage. A required intermediate can overflow even when the
  final pair fits. A failed fit or identity check returns `false`, and
  single-pair arithmetic failure returns `None`. A window returns
  `false` if any pair fails or its count range overflows. Discard
  mutable outputs after failure. The theorem equates successful answers
  with the mathematical recurrence. It does not equate machine overflow
  behavior, runtime or allocation schedules.

## Reproduce

Run with Makoto 0.2 tools on the path from the repository root.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-coupled
lib="$out/learn-coupled"
b="$lib/bench"
mkdir -p "$out/learn-newton/trace" "$b"
cp -R examples/learn-newton/Kamotsu.toml examples/learn-newton/src "$out/learn-newton/"
cp -R examples/learn-newton/trace/Kamotsu.toml examples/learn-newton/trace/src "$out/learn-newton/trace/"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$b/"
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/tests.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
bin="$b/target/release/pairbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first"
kamotsu --package "$b" verify --unreviewed --policy "$out/Kotowari.toml" "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first"
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The checker replayed 1,047 of 1,047 library obligations, including
dependencies. All 84 tests and examples agreed across the interpreter,
native checked execution, ASan and TSan. The coverage report showed
132/132 executable lines in `src/system.mkt`. The locked release
reproduced the executable and Ofuda byte for byte. The independent S0
verification replayed 1,220/1,220 benchmark obligations without proof
search or cache hits. This is a local stage S0 build using the trusted
native backend without specification approval.

Five single changes in separate scratch checks left open obligations
(K0201). These changed the second update to read the new x, skipped
the top coefficient, tripled the second difference when doubling the
step, removed the certificate check and wrote x to both window channels.

## Native measurements

The [benchmark](bench/src/main.mkt) uses the same feedback matrix
throughout. For degree D it sets `P(n) = C(n,D−2)` and `Q(n) = 0`.
Independent formulas supply the training observations, both holdouts
and expected outputs.

```text
x(n) = 1 + 6n + C(n,D−1) + 2 C(n,D)
y(n) = 2 − 6n − 2 C(n,D)
```

Before timing, each case rejects a corrupted holdout, validates the
coefficient identities, checks every query against those formulas and
checks all 16 values of each window. The quadratic cases additionally
check the certified answer at count one billion. Every pair uses the
same pseudorandom queries and compares checksums of both channels.

The table gives median batch durations in milliseconds on macOS arm64.
Each comparison ran 16 times, alternating the method executed first.
Each call returns one pair except in the last row, where both methods
compute 16 consecutive pairs from the selected start.

| Baseline | Candidate | D | Starts | Calls per side | Baseline ms | Candidate ms | Candidate faster |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: |
| Teacher | Forecast | 2 | 0–7 | 262,144 | 77.5 | 7 | 16/16 |
| Teacher | Forecast | 2 | 64–71 | 65,536 | 409 | 5.5 | 16/16 |
| Generic Newton | Forecast | 2 | 256–263 | 65,536 | 803.5 | 9 | 16/16 |
| Refit and check | Forecast | 2 | 8–15 | 131,072 | 42 | 7.5 | 16/16 |
| Certified | Forecast | 2 | 8–15 | 131,072 | 46.5 | 7.5 | 16/16 |
| Teacher | Forecast | 4 | 32–39 | 16,384 | 53.5 | 26 | 13/16 |
| Individual forecasts | Window | 8 | 32–39 | 8,192 | 824.5 | 14.5 | 16/16 |

The generic baseline evaluates both channels with `basis::scalar`. The
refit baseline repeats discovery and the coefficient check before each
forecast. The certified baseline repeats only the coefficient check
and forecast. Reusing a certificate requires keeping the rule and both
tables unchanged. The proof itself runs at build time.

All 112 checksum pairs agreed. These local runs had substantial CPU
contention. For example, the window batches took 10–123 ms, and the
quartic forecast lost three comparisons. Rerun the benchmark on the
target machine before choosing a strategy.

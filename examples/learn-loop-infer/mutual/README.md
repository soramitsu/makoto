# Nonlinear feedback between two states

The [growing example](inputs/lift.mkt.in) starts at `[0,0]` and
computes both next values from the old pair. In ordinary notation,

```text
u = x² - 2xy + y² - 2x + 2y + 1
v = x² - 2xy + y² - 3x + 3y + 2
[x,y] = [u,v]
```

The first three states are `[0,0]`, `[1,2]` and `[4,6]`. The analyzer
fits a quadratic to each component, then tests the proposed trajectories
against every coefficient of the two transition equations. Its emitted
invariants recover both outputs at any count.

| Input | First state at count `n` | Second state at count `n` | Checked output |
| --- | --- | --- | --- |
| [Growing](inputs/lift.mkt.in) | `n²` | `n²+n` | [lift::rise](src/lift.mkt) |
| [Decreasing](inputs/fall.mkt.in) | `2-n(n+1)/2` | `7-n(n-1)/2` | [fall::descend](src/fall.mkt) |

## How the proof works

For the growing example, `y-x=i` at the loop head. Both homogeneous
quadratics equal `(y-x)²`. Substitution gives `u=(i+1)²` and
`v=(i+1)²+(i+1)`. The [source analyzer](../src/discover.mkt) finds
a corresponding linear expression for general coefficients.

Let `2x=A(i)=a*i²+b*i+c` and `2y=B(i)=d*i²+e*i+f`. Doubling avoids
fractions. The first and second differences of the sampled states
determine the coefficients. The linear expression

```text
P = 2*(a*y - d*x) = (a*e - d*b)*i + (a*f - d*c)
```

cancels the quadratic term. For each signed map row
`F(x,y)=k+u*x+v*y+r*x²+s*x*y+h*y²`, the analyzer checks
`a²*r=h*d²` and `a*s=-2*h*d`. With `S=4*a²` this gives

```text
S*F(x,y) = h*P² + S*(k + u*x + v*y)
```

It then compares all three coefficients of
`2*h*P² + S*(2*k + u*A(i) + v*B(i))` to those of `S*A(i+1)` for
the first update and `S*B(i+1)` for the second. The generated code
applies [mutual::advance](src/mutual.proof.mkt) to the actual
right-hand sides. The checker verifies the identities, cancels the
positive scale and re-establishes both bounds at the next step.
Every declared input is included in the proof.

## Supported source

Use one public function from `u16` to `[i128; 2]`. Initialize two mutable
`i128` states with signed decimal literals and a `u16` counter with
zero. Compute two locals from the old states, write both states in
declaration order, increment the counter by one and return the pair.
Follow the [input examples](inputs/lift.mkt.in) and keep all bindings
distinct. Use signed sums of `1, x, y, x*x, x*y, y*y`. Product order
can vary. Optional numeric factors go last. Keep the `mutual` module
alongside the generated file for proof replay.

- Initial values and each partial coefficient sum must fit `i16`. The
  doubled trajectories have signed `i16` coefficients `a,b,d,e` and
  constants twice the initial values. A candidate exceeding these
  bounds is rejected. All intermediate state products in the checked
  loops use `i128`.
- The accepted trajectories have `a≠0`, `d≠0` and `a*e-d*b≠0`. Both map
  rows must have `h≠0` and pass the factorization and shift identities.
  This family handles genuinely nonlinear simultaneous updates whose
  two trajectories are nondegenerate quadratics.
- Sequential writes, higher-degree expressions, collinear trajectories
  and other unsupported systems return no candidate. A failed search
  says nothing about whether another invariant exists.

## A misleading prefix

Replace the first update in the growing loop with
`8*x² - 8*x*y + y² + 15*x - 4*y + 1`. The added polynomial is
`7*x² - 6*x*y + 17*x - 6*y`. On the original trajectory it equals
`i*(i-1)*(i-2)*(i-3)`. Both states still agree through step four.
At step five the new first state is 49 instead of 25.

The [classifier tests](../src/discover.spec.mkt) reject this mutation
on either component. The CLI returned status 1 and zero bytes for
the changed update and for a write inserted before the second read.
Forcing the polynomial change into a copy of the checked loop left
one of 297 obligations open and `kamotsu check` rejected the first
transition at its `mutual::advance` call.

## Direct evaluation

The [general evaluator](src/mutual.mkt) shares one `i64` square
between both states. The comparison path evaluates the two original
Horner forms separately at `i128` width. Both use signed division by
two. Raw curves truncate toward zero. For the verified rules each
numerator equals twice the corresponding loop result, so division is
exact. [direct::equivalent](src/direct.spec.mkt) proves both output
components of both wrappers agree with their loops for every `u16`
count and either implementation. The CLI emits the proof annotations.
The [wrappers](src/direct.mkt) explicitly use the inferred coefficients.

## Reproduction

The [parent walkthrough](../README.md#try-it) builds the CLI and compares
all generated sources. To run just the checked examples and the benchmark,
start in the repository root with Makoto 0.2 on your path.

```sh
set -e
out="$(mktemp -d)"
pkg="$out/mutual"
mkdir -p "$pkg/bench"
cp -R examples/learn-loop-infer/mutual/Kamotsu.toml examples/learn-loop-infer/mutual/src "$pkg/"
cp -R examples/learn-loop-infer/mutual/bench/Kamotsu.toml examples/learn-loop-infer/mutual/bench/src "$pkg/bench/"
kamotsu --package "$pkg" check
kamotsu --package "$pkg" proof-coverage --report "$out/coverage.json"
kamotsu --package "$pkg" test --native --sanitize
kamotsu --package "$pkg/bench" build --release --native-proofs --unreviewed
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timing.toml"
bin="$pkg/bench/target/release/mutualbench"
kamotsu --package "$pkg/bench" verify --policy "$out/timing.toml" --unreviewed "$bin.ofuda" "$bin"
cp "$bin" "$out/first"
kamotsu --package "$pkg/bench" build --release --locked --native-proofs --unreviewed
cmp "$out/first" "$bin"
for run in 1 2 3; do
    "$bin" > "$out/mutual.$run"
done
wc -l "$out"/mutual.*
```

All 297 library and 371 benchmark goals replayed. The 28 tests and
examples agreed with the interpreter in normal native, AddressSanitizer
and ThreadSanitizer builds. The analyzer replayed 1,707 goals and its
155 examples and tests passed the same native checks. The CLI regenerated
all fourteen prior annotations without changes.

## Native measurements

The [benchmark](bench/src/main.mkt) prechecks both outputs at all
measured counts, zero, one and 65,535. It compares direct formulas
based on squares and triangular numbers. In each trial the original
loop runs 131,072 calls and each direct path runs 32 passes of 131,072
calls. An odd increment cycles through all low 16-bit states, so each
pass visits all eight counts equally often. Passes vary the traversal
order and compare a checksum of both results. The six execution orders
occur twice each per run, with `0` for the generated loop, `1` for Horner and
`2` for the shared square.

| Input | Counts | Loop / Horner | Loop / shared | Horner / shared | Shared wins over Horner |
| --- | --- | ---: | ---: | ---: | ---: |
| Growing | 25–32 | 106.41× | 108.68× | 0.94× | 16/36 |
| Growing | 249–256 | 1,130.29× | 1,309.71× | 1.17× | 22/36 |
| Decreasing | 25–32 | 31.73× | 107.05× | 5.13× | 32/36 |
| Decreasing | 249–256 | 343.27× | 1,384.91× | 3.06× | 33/36 |

These are medians of per-trial ratios over three macOS Arm64 runs.
Multiply `generated_ms` by `repeats` before comparing it to either
direct time. The two direct paths run the same number of calls.
Both won all 144 comparisons against the loops. The shared square
improved both decreasing workloads. For short growing trajectories,
Horner had a small median advantage. The machine was heavily
contended and the direct batches ranged from 6 to 244 ms. Treat the
ratios as local measurements and repeat them on the intended host.
[Classifier timing](../README.md#native-measurements) is separate.

# Multivariate polynomial invariants

The `tensor` library learns a polynomial from a rectangular grid of signed
integer observations. The rank and axis lengths come from slices at runtime.
Use it for exact arithmetic on count-like inputs, such as the value of a
loop carry after `t` iterations with parameters `x` and `y`.

## Fit and check a surface

Consider a loop initialized to `1 + 2x` that adds `-3 + 4x` per iteration.
Its first two values at x = 0 and 1 give the training grid below. The
first axis varies fastest.

| Count t | x = 0 | x = 1 |
| ---: | ---: | ---: |
| 0 | 1 | 3 |
| 1 | −2 | 4 |

The following Makoto code fits the four corners, replays the grid and
checks an independent value at x = 3 and t = 5. It also compares the
learned coefficients with the independently supplied loop rule.

```makoto
let shape = [2usize, 2];
let train = [1i128, 3, -2, 4];
let heldout = [3usize, 5];
let mut coeff = [0i128; 4];
let mut work = [0i128; 4];
let mut cursor = [0usize; 2];
let ok = grid::infer(&shape, &train, &heldout, 52,
                     &mut coeff, &mut work, &mut cursor);
if ok {
    let rule = [1i128, 2, -3, 4];
    let next = [4usize, 8];
    let answer = grid::certified(&shape, &rule, &coeff, &next, &mut work);
    // Some(113)
}
```

For `[wx, wy, wt]`, the flat index of `(x, y, t)` is
`x + wx * (y + wy * t)`. Coordinates start at zero and are consecutive
on each axis. The [examples](src/grid.spec.mkt) also cover a non-square
grid, a quadratic interaction, the three-way product `x*y*t`, constant
axes, overflow and malformed inputs.

## How it works

`grid::fit` copies the training grid into the coefficient buffer and takes
forward differences along each axis in turn. Each pass reads backwards
to preserve unmodified predecessors. If a complete remaining block is
zero, further differences within that block are already zero. The
coefficient at multi-index k is the mixed forward difference at the
origin. Its term is the coefficient times the product of `C(point[a], k[a])`
across axes. In the example the resulting table is `[1, 2, -3, 4]`, so
the mixed coefficient 4 multiplies `x*t`.

`grid::predict` contracts contiguous rows and stores the resulting
scalars at the front of the same work buffer. After one pass the next
axis is contiguous. Each general row reads only the differences that
can influence the requested scalar. A singleton row ignores its count.
A width-two row adds the slope by binary doubling, taking logarithmic
time in the count. When a doubled slope is out of range, the evaluator
can still add the individual slopes to a signed accumulator. For example,
`i128::MIN + 2 * i128::MAX` fits despite the doubled slope overflowing.
The [implementation](src/grid.mkt) includes `grid::iterative` with the
same scalar contract for comparison.

Width-three rows have increments `b + i*c`. For `n = 2h+1` steps,
opposite increments average to the middle slope `b+h*c`. For `n = 2h`,
the sum uses h copies of each middle slope, `b+(h−1)*c` and `b+h*c`.
[The proof](src/grid.proof.mkt) establishes the doubled sum without
rounding. For coordinates of four or more, `progression` uses at most
four logarithmic jumps and avoids constructing `n*(n−1)`. At smaller
coordinates the ordinary update needs very few additions.

For example, `[0,1,2]` represents the square function. A test evaluates
it at one billion and checks `[0,0,1]` at `usize::MAX`. The
[3 × 3 example](src/grid.spec.mkt) learns `x²*(y²-y+1) - y²`, then
checks the prediction 311 at (4,5).

| API | Use |
| --- | --- |
| `fit` | Learn a table from consecutive samples without a teacher. |
| `infer` | Fit, replay the whole training grid and validate one outside point. |
| `check` | Test another outside point against the table. An in-grid point is rejected. |
| `predict` | Evaluate the learned model at any representable nonnegative coordinates. |
| `agrees` | Compare two nonempty tables entry by entry. Supply the same layout to both. |
| `certified` | Check the independent loop rule and evaluate with an all-count postcondition. |

Use one coefficient and one work cell per training observation, and one
cursor slot per axis. Every width must be positive. Both the shape and
the point have one entry per axis. Operations return `false` or `None`
on invalid dimensions or required arithmetic overflow. Consume a fitted
table only after success. The scratch buffers may change on failure.
A representable final scalar can still fail if a required intermediate
axis result is outside signed 128-bit range.

## What the proof covers

Both evaluators prove every returned scalar equals the mathematical
Newton evaluation of the supplied table. The learning pass checks signed
subtraction and each difference update. Training replay is an executable
check of the observations. The `infer` contract additionally proves the
held-out point lies outside the training box and that the model returns
its expected value there. Finite observations alone cannot guarantee
what an unknown function will do at every future input.

For an independent all-count argument, designate the last axis as time.
Write down the teacher's initial parameter surface as the first slab.
Follow it with the Newton coefficients of the **increment** over time,
one parameter surface per time difference, padding with zeros to the
same shape as the learned model. In the example the initial surface
uses `[1, 2]`, and the increment uses `[-3, 4]`.

The [induction proof](src/grid.proof.mkt) takes equality of these
coefficients as its premise. At count zero the learned value agrees
with the first slab. The next value is the previous value plus the
first forward difference, which is exactly the independently supplied
increment at that count. `grid::integral` establishes the recurrence for
every mathematical nonnegative count and arbitrary parameter coordinates.
`grid::certified` checks the premise before using the theorem. This
requires a correct encoding of the teacher's rule. It covers successful
values, with no claim that both computations take the same time or
overflow at the same intermediate step.

The grid has the product of the axis widths in cells. Storage and
training therefore grow quickly with rank. Replay evaluates every
training point. General rows wider than three can still take linear
time in a large requested coordinate.

## Reproduce

Use Makoto 0.2 tools from the repository root. This keeps generated
locks, native binaries and the local verifier policy in a scratch tree.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-multivariate
lib="$out/learn-multivariate"
b="$lib/bench"
mkdir -p "$out/learn-newton" "$b"
cp -R examples/learn-newton/Kamotsu.toml examples/learn-newton/src "$out/learn-newton/"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$b/"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize
kamotsu --package "$b" build --release --native-proofs --unreviewed
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
bin="$b/target/release/tensorbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/tensor.sha"
kamotsu --package "$b" verify --unreviewed --policy "$out/Kotowari.toml" "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/tensor.sha"
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

These are local stage S0 builds using the trusted native backend without
specification approval. The checker rejected four changes in a scratch
copy with K0201. Removing the coefficient comparison broke the induction
precondition. Changing the halving step to `left / 2 + 1` broke the
doubling identity. Subtracting a cell from itself broke the per-cell
difference assertion. Using the right middle slope twice for an even
count broke the progression proof.

The measured library replayed all 1,221 obligations, including its
`newton` dependency. All 74 tests and examples agreed across the interpreter,
checked native execution, ASan and TSan. The [benchmark](bench/src/main.mkt)
replayed 1,338 obligations.

## Native measurements

The benchmark preflights a one-billion-step affine query, rejects a
changed holdout, checks the learned coefficients and compares all eight
queries in each case with independent polynomial formulas. Each batch
uses a pseudorandom ordering of those queries. The two sides use the
same seed, alternate which runs first and must produce identical checksums.

| Case | Shape | Inputs | Independent formula |
| --- | --- | --- | --- |
| 0 | 2 × 2 × 2 | (n, n+1, n+2) | `1 + 2x - 3y + 4xy + (x + 2y - xy)z` |
| 1 | 3 × 2 × 2 | (3, n+1, n+2) | `x² + (2 + x²)y + (xy - 3)z` |
| 2 | 2 × 2 × 2 × 2 | (n, n+1, n+2, n+3) | `3 + xyzt` |
| 3 | 3 × 3 | (n, n+1) | `x²*(y²-y+1) - y²` |

The fast column reuses the fitted coefficients and runs `predict`. The
iterative baseline steps through every count on affine and quadratic
rows. The refit
baseline repeats fitting, whole-grid replay and holdout validation before
each forecast. The certification baseline compares the learned coefficients
with the independent rule on each query before the same fast prediction.
The proof itself is discharged at build time. Each reported time is the
median batch duration in milliseconds across 16 pairs on macOS arm64.

| Case | Baseline | n | Calls per side | Baseline ms | Fast ms | Paired ratio | Fast wins |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| 0 | Iterative | 0–7 | 262,144 | 135.5 | 36 | 3.79× | 15/16 |
| 0 | Iterative | 256–263 | 131,072 | 3,622 | 56.5 | 70.45× | 16/16 |
| 1 | Iterative | 64–71 | 131,072 | 487.5 | 46 | 12.07× | 16/16 |
| 2 | Iterative | 32–39 | 65,536 | 464 | 28.5 | 8.35× | 16/16 |
| 3 | Iterative | 0–7 | 131,072 | 25 | 14 | 1.81× | 12/16 |
| 3 | Iterative | 64–71 | 65,536 | 451.5 | 27 | 15.55× | 16/16 |
| 3 | Iterative | 256–263 | 65,536 | 1,541 | 19 | 58.10× | 16/16 |
| 0 | Refit and predict | 2–9 | 262,144 | 212.5 | 28 | 7.70× | 16/16 |
| 1 | Certify and predict | 2–9 | 131,072 | 16.5 | 15 | 1.18× | 11/16 |

All 144 checksum pairs agreed. Case 3 isolates the change to quadratic
rows because both widths are three. Ratios are medians of individual
`baseline_ms / fast_ms` values. The shortest batch took 8 ms. Host
contention was high, so the timings are indicative. The locked release
reproduced both the executable and Ofuda. Independent verification
replayed all 1,338 selected objects without search or cache hits.

# Learning and proving prime root counts

How many distinct roots does a polynomial have modulo a prime `p`?
The [example](main.mkt) counts roots by trying every integer from zero
through `p − 1`. Two Makoto learners see only the primes and those counts.
They recover known rules in two families chosen for this experiment.
A separate [proof search](produce.mkt) uses the fitted parameters to
construct witnesses for the [all-prime statements](prime.laws).

Run from the repository root with a system C11 compiler.

```sh
sh examples/learn-reciprocity/check.sh
```

The [check](check.sh) uses `target/toolchain/makoto-seed` when available.
Otherwise it verifies the pinned snapshot digest and builds the seed in
a temporary directory. Set `MAKOTO_SEED` to use another self-hosted compiler
or `SANITIZE=1` to run the tests and study with AddressSanitizer and UBSan.

On macOS CI, each job runs `sh examples/learn-reciprocity/check.sh test-part N TOTAL`
with its part number and the matrix size. Run all parts from 1 through
`TOTAL` for complete coverage. Omitting `TOTAL` keeps the four-part split.
Every part replays both valid books. Each independent edit to a derivation
or a required conclusion goes to one part in round-robin order. Part 1
also runs the other controls and the remaining proof and learner tests.
The default command above runs every case in sequence.

## Check both laws for every prime

Run the full [Makoto dependent checker](../../toolchain/reciprocity/native.md)
with the pinned Artin proof data at `target/reciprocity/exports/norm.ndjson`.
Set `MAKOTO_FOUNDATIONS_DIR` to the parent of `exports/` to use another
location. The file is 1,182,060,104 bytes. The offline replay bundle
includes it. It can also be copied from a previous build of the
[foundations](../../toolchain/reciprocity/foundations.md).

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh native
```

This checks two [statements](native/base.proof) for an arbitrary
natural prime `p`, including 2, 3 and 23.

* [SquareForAll](native/quadratic.proof) counts one root of x² − 3
  for 2 and 3, two for p ≡ ±1 modulo 12, and zero otherwise.
* [CubicForAll](native/conclusion.proof) counts one plus the coefficient
  of qᵖ in q ∏_{j≥1}(1 − qʲ)(1 − q²³ʲ) for x³ − x − 1.
  [The proof](native/cubic.md) gives zero, zero and two distinct roots
  at 2, 3 and 23.

Makoto checks every declaration of the Lean-origin proof data and then
checks the [native library](native/) in the same environment. This
includes Euler's pentagonal theorem, the unramified Artin map and its
application to [the explicit number fields and ideals](native/fields.md).
No Lean executable, library installation, learner or network is needed.
`cubic` and `joint` are aliases for `native`.

## Focused checks

The [metatheory replay](../../toolchain/reciprocity/metatheory.md) checks
the soundness of a formal calculus and selected parts of the two
implementations. The full implementation proof remains open. This
command has no dependency on an archive.

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory
```

To check the complete proof once and save its replay input, choose a
new output path and run

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory-book proof.hol
```

This mode checks the generated definitions, derivations and required
conclusions. Use `metatheory` for the unit tests and refusal suite.

The smaller [dependent kernel](../../toolchain/reciprocity/kernel.mkt)
runs these checks with no proof archive.

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh square
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh pentagonal
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh inert
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh dependent
```

The first checks the [quadratic count](native/square.md) for every prime.
The second checks Euler's pentagonal identity and the signed double sum
for the eta product at every degree. The third proves that every prime
where −23 is a nonsquare gives one cubic root and satisfies the
coefficient formula. The last also checks the three exceptional primes,
the [cubic reduction](native/cubic.md) and negative controls.

With the pinned proof archives under `target/reciprocity/exports`, run

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh artin
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh export-euler
```

These isolate the Artin graph and a second, independent proof of Euler's
theorem in `exports/euler.ndjson`. The latter runs the archive and joint
checker mutation tests. The all-prime proof uses the native Euler proof
and only needs the Artin graph.

## Check the two general theorems with the earlier profiles

The proof of Euler's pentagonal theorem is a native
[induction certificate](euler.proof) over arbitrary natural indices.
Every ordinary prime verification first checks this certificate.
The full profile also replays unramified Artin reciprocity, including
its norm-kernel statement, with the Lean 4.36 kernel as a backend.
Makoto reads both theorem types directly from the exports and compares
them with the archived [Artin](norm.type) and [Euler](euler.type) types.
See the [proofs and trust boundary](../../toolchain/reciprocity/foundations.md)
for the statements, evidence format, dependency sizes and pins.

```sh
sh examples/learn-reciprocity/check.sh euler
sh examples/learn-reciprocity/prepare.sh
sh examples/learn-reciprocity/check.sh rebuild
sh examples/learn-reciprocity/check.sh foundations
```

The first command needs only the Makoto bootstrap. The middle two
commands prepare and build the larger proofs once. The last command
replays both exports offline and verifies the prime certificate.

## Earlier specialized prime certificate

The [Makoto checker](../../toolchain/reciprocity/replay.mkt) replays the
[certificate](prime.proof) under `makoto-prime-laws/1`. Use `verify` to
check the archive directly, or `prove` to learn and produce a fresh copy.

```sh
example=examples/learn-reciprocity
sh "$example/check.sh" verify "$example/prime.proof"
work=$(mktemp -d)
sh "$example/check.sh" prove > "$work/prime.proof"
sh "$example/check.sh" verify "$work/prime.proof"
```

* For x² − 3 the checker uses a polynomial identity for Frobenius in a
  quartic quotient. The counts at 2 and 3 are both one.
* For x³ − x − 1 the checker relates Frobenius on three roots to a
  signed count of principal ideals in ℚ(√−23). Euler's pentagonal
  expansion gives the same count from the eta product. Direct checks
  at 2, 3 and 23 give zero, zero and two distinct roots.

The [derivations and trust boundary](../../toolchain/reciprocity/README.md)
explain the universal steps and standard theorems, including unramified
Artin reciprocity. The standalone checker uses no learner code and has
no upper bound on the prime in either conclusion.

## Finite learning results

Training uses the 165 primes below 1,000 other than 2, 3 and 23. This
excludes the primes dividing either polynomial's discriminant. Both fits
are fixed before testing the 1,061 primes from 1,000 through 10,000.

| Polynomial | Rule fitted to the training rows | Correct on larger primes |
| --- | --- | ---: |
| x² − 3 | Two roots for remainders 1 and 11 modulo 12, zero for 5 and 7 | 1,061 / 1,061 |
| x³ − x − 1 | One plus the coefficient of qᵖ in η(z)η(23z) | 1,061 / 1,061 |
| x³ − x − 1 | Always predict the most common training count, one root | 540 / 1,061 |

The cubic illustrates why the choice of family matters. Both 13 and 59
have remainder 13 modulo 23, yet the cubic has zero roots modulo 13 and
three modulo 59. No modulus through 256 passed the learner's support and
consistency tests for the cubic. Only one of 120 coefficient sequences
admitted an exact nonconstant integer affine fit. Neither the pair of
indices nor the slope and intercept were supplied to the search.

These finite comparisons cannot establish a theorem for all primes.
The quadratic rule follows from [quadratic reciprocity, Proposition 17.3.4](https://math-cs.gordon.edu/ntic/ntic2017/section-using-eisen-crit.html).
For the cubic, [Serre, *On a theorem of Jordan*, §5.3](https://www.math.mcgill.ca/goren/SeminarOnCohomology/Serre.pdf#page=6)
gives the root count and the weight-one modular form of level 23.

## Reusing the learners

Both modules accept strictly increasing `u64` indices and a parallel
`u32` label slice of the same length, with at least three rows. The inputs
need not be prime. Each fit returns an optional rule. Each prediction
returns an optional `u32`.

* [`residues::fit(&x, &y, bound)`](../../crates/makoto-learn/native/reciprocity/residues.mkt)
  searches moduli from 1 through `bound` (at most 256). Each occupied
  class must have at least three observations and one consistent value.
  The first passing modulus wins. `residues::predict(&rule, n)` returns
  `None` for a class absent during training.
* [`eta::fit(&x, &y, bound)`](../../crates/makoto-learn/native/reciprocity/eta.mkt)
  considers positive pairs `a ≤ b` with `a + b` a multiple of 24 through
  `bound` (24 to 384). The example sets the bound to 96. The learner
  requires a unique pair and a nonzero integer slope. Ties, constant
  features and mismatches yield no rule. `eta::predict(&rule, n)` returns
  `None` for results outside `u32`. Indices above 1,000,000 are unsupported.

`eta::coefficient(n, a, b)` computes the coefficient of qⁿ in

```text
q^((a+b)/24) ∏_{j≥1} (1 − q^(aj)) (1 − q^(bj)).
```

It walks the two ordered lists of exponents from Euler's pentagonal number
theorem in opposite directions. A separate test multiplies the truncated
factors directly through degree 128 for all 120 pairs. Other checks cover
an ambiguous fit, a negative slope for another pair, an insufficient
search bound and a single altered training answer for each polynomial.

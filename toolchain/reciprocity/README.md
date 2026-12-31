# Proving two prime root counts

See [native dependent replay](native.md) for both unconditional prime
proofs, Euler's identity and independent replay of unramified Artin reciprocity.
The specialized profile described below has a different trust boundary.

[Replay](replay.mkt) checks a pair of universally quantified statements
under the standalone mathematical profile `makoto-prime-laws/1`. The
[example](../../examples/learn-reciprocity/README.md) supplies a separate
[statement](../../examples/learn-reciprocity/prime.laws) and a
[certificate](../../examples/learn-reciprocity/prime.proof). For a rational
prime p, let R(f,p) count **distinct** roots of f in the field Fₚ.

* R(X² − 3,p) is 1 at 2 and 3. Otherwise it is 2 in classes 1 and 11
  modulo 12 and 0 in classes 5 and 7.
* R(X³ − X − 1,p) = 1 + E(p), where
  $E(p) = [q^p]\, q \prod_{j\ge 1}(1-q^j)(1-q^{23j})$.
  This includes p = 23. The product is formal and each coefficient is a
  finite sum.

## Reproduction

From the checkout root, run the following with a POSIX shell and a C11
compiler. The last command runs unit tests, compares a new certificate to
the archive, exercises rejected requests and runs the held-out experiment.

```sh
export PATH=/usr/bin:/bin
example=examples/learn-reciprocity
sh "$example/check.sh" verify "$example/prime.proof"
work=$(mktemp -d)
sh "$example/check.sh" prove > "$work/prime.proof"
sh "$example/check.sh" verify "$work/prime.proof" "$example/prime.laws"
sh "$example/check.sh"
```

`prove` trains the two learners, searches for witnesses, checks the
serialized candidate against the separate goal and only then writes it
to stdout. `verify` builds the native series and prime checkers. It reads no training rows,
search modules or reference certificate. Verification can also use a
different goal file as its last argument. Use the
[foundational replay](foundations.md) for the full Artin proof and a
second independently derived Euler proof.

## What acceptance means

The trusted code includes the Makoto modules here, the compiler and
runtime, C toolchain, and input framing. The mathematical trust boundary
includes the soundness arguments below. The checker implements specialized
inference rules with decidable premises. It uses standard field and Galois
theory, unique ideal factorization and norms in rings of integers,
unramified Artin reciprocity and Euler's pentagonal theorem. The driver
replays Euler's theorem in Makoto before every prime check. The
`foundations` and `rebuild` modes also check the Artin proof using
Lean's empty kernel. In the lightweight mode Artin reciprocity remains
a trusted theorem. The reductions below remain mathematical justifications
for the specialized rules. Neither root-count identity, the class number, nor
a modularity or coefficient formula for this cubic is an input rule.
This profile has no effect on source contracts, Ofuda or release pins.

The [reader](wire.mkt) accepts the requested declaration, one NUL separator
and the certificate, which starts with its own matching declaration. Rows
use one space between tokens and one final LF. Integers are canonical
signed decimal with at most three digits of magnitude. Unknown records,
unsupported parameters, missing rows, mismatched declarations and extra
bytes after `end` leave the goal open.

| Declaration row | Meaning |
| --- | --- |
| `makoto-prime-laws/1` | Select these rules |
| `square d m` | Count roots of X² − d by residue modulo m |
| `counts c₀ … cₘ₋₁` | Exact count for each residue, with −1 reserved for an impossible prime residue |
| `cubic B C` | Count roots of X³ + BX + C |
| `eta a b s t` | Count equals t + s times [qᵖ] of q^((a+b)/24) ∏_{j≥1}(1−q^(aj))(1−q^(bj)) |

The bounds apply to proof data. No variable containing the arbitrary prime
needs a machine representation. Numerical root counts during replay
are confined to the exceptional primes and the irreducibility witness.

## Quadratic derivation

The `monic4` row lists the low coefficients of a monic quartic F in
increasing degree. The `image` row gives a polynomial H of degree at most
three. [Monic division](lift.mkt) checks the following identities over
the integers modulo F.

```text
T^m = 1
H(T)^2 = d
H(T^r) = (c_r − 1) H(T)   for every unit r modulo m, with c_r in {0,2}
```

For this certificate F = T⁴ − T² + 1 and H = 2T − T³. If p does
not divide m, choose any root z of F in an algebraic closure of Fₚ.
Monicity ensures the degree survives reduction. Since both 2 and d divide m,
H(z) and −H(z) are distinct and exhaust the roots of X² − d. Frobenius
sends H(z) to H(zᵖ) = H(zʳ) for r = p mod m. The fixed elements of
Frobenius are exactly Fₚ, by the p roots of Xᵖ − X. Hence both roots
are in Fₚ for sign +1 and neither is for sign −1.

A nonunit remainder for a prime requires p to divide m. Replay enumerates
those prime divisors and evaluates X² − d directly. It requires −1 in all
other nonunit positions. This also handles remainder zero when m is prime.

The profile requires 1 ≤ d ≤ 24 and 2 ≤ m ≤ 24. Coefficients below the
leading term of F have magnitude at most 1 and those of H at most 8.
Before division every coefficient has magnitude at most 280. At most 21
eliminations can each double that bound, well inside signed 64-bit range.

## Cubic derivation

### The splitting field

For f = X³ + BX + C, [the field check](cubic.mkt) recomputes
D = 4B³ + 27C² and requires a prime D > 3 with D ≡ 3 mod 4. The
discriminant is −D. The `irreducible` row supplies a prime at which f
has no root, here 2. A reducible monic cubic over the rationals has an
integer root by Gauss's lemma, which would survive reduction.

Write L for the splitting field over the rationals. Its group acts
faithfully and transitively on the three roots. The product of their
pairwise differences changes by the sign of a permutation and squares
to −D. It cannot be rational, so an odd permutation occurs. The
[action check](action.mkt) enumerates the six permutations of Z/3,
checks their signs and products, and tests all 64 subsets. Only S₃
contains the identity, is closed, transitive and contains an odd element.
The fixed field of its rotations is therefore K = ℚ(√−D). The group of
L/K consists of the rotations i ↦ i + t and is cyclic of order three.

Inertia fixes the reductions of integral elements. Away from D the three
roots reduce distinctly by the discriminant, so inertia is trivial.
At D, the `ramification D r s` row proves f = (X−r)(X−s)² modulo D with
r ≠ s. Here r = 3 and s = 10. In every labeling, neither nonzero
rotation preserves the singleton. Thus inertia in L/K is again trivial.
K is imaginary and has no real places. This proves all the hypotheses
for the unramified cyclic case of Artin reciprocity.
[Inertia and Frobenius](https://math.mit.edu/classes/18.785/2016fa/LectureNotes7.pdf)
and [Artin reciprocity, Corollary 24.12](https://math.mit.edu/classes/18.785/2018fa/LectureNotes24.pdf#page=7)
give the general facts used here.

For p ≠ D, arithmetic Frobenius sends reduced roots to their p-th powers.
Counting its fixed points gives R(f,p). Its restriction to K is determined
by the sign. A reflection means p is inert in K. A rotation means p splits
into two degree-one prime ideals in K. For either such ideal, Frobenius
over K still acts by p-th powers since the residue degree is one.

### Why the ideal classes are exactly the rotations

Put w = (1 + √−D)/2 and h = (D+1)/4. The ring of integers is ℤ[w]
since −D is squarefree and 1 modulo 4. We have

```text
w² − w + h = 0
N(x+yw) = x² + xy + h y²
4N(x+yw) = (2x+y)² + D y².
```

Here D = 23 and h = 6. The units are ±1 since D > 4. An ideal of prime
norm ℓ has quotient Fℓ and is the kernel Pℓ(i) of evaluation w ↦ i at a
root of X² − X + h modulo ℓ. Conversely every such kernel has norm ℓ.
[The ideal check](classes.mkt) counts these roots and verifies that both
2 and 3 split with roots 0 and 1.

For completeness, every ideal class contains an integral ideal J with
3 N(J)² ≤ D. Take an integral ideal I in the inverse class. A nonzero
element α of smallest norm in its lattice is primitive, so it extends to
a basis α,β. In these coordinates N(uα+vβ)/N(I) is an integral form
a u² + b uv + c v². Indeed (γ) ⊆ I implies N(I) divides N(γ) for γ in I,
and evaluating at (1,1) gives integrality of b. The basis determinant
has absolute value N(I), so after division the discriminant remains −D.
Changing β by a multiple of α arranges |b| ≤ a. Minimality gives a ≤ c.
Thus D = 4ac − b² ≥ 3a². Now J = (α) I⁻¹ is integral of norm a in the
desired class. This proves the bound used in `class_bound`.

For D = 23 the possible norms are 1 and 2. The unit ideal and the two
ideals above 2 give an upper bound of three classes. By unramified Artin
reciprocity the multiplicative map taking primes of K to their Frobenius
rotations kills principal ideals, so it factors through the class group.
A prime above 2 has no fixed root and therefore has nonzero image. Its
image generates all three rotations. The upper bound makes this map an
isomorphism. In particular a product of prime ideals is principal exactly
when the sum of its rotation indices is zero modulo three.

Conjugate factors of a rational prime have inverse symbols. The
`principal x y` witness x+yw has norm six. Here (w) = P₂(0) P₃(0), since w
belongs to both and their product has norm six. Replay tries all nine
assignments to P₂(0), P₃(0), imposing the local fixed-point counts and
the witness relation. It requires a nonempty set and excludes a trivial
image. Both (1,2) and (2,1) survive and both must prove the conclusion.

### From the product to a signed norm count

Let p be prime to 6D. The profile requires a = 1, b = D and 24 dividing
1+D in the eta row. Euler's pentagonal theorem gives the formal identity

```text
P(k) = k(3k−1)/2
∏_{j≥1}(1−q^j) = Σ_{k∈ℤ} (−1)^k q^P(k).
```

One proof pairs partitions into distinct parts by Franklin's involution.
For a nonempty partition in decreasing order, let s be the smallest
part and r the length of the initial run of consecutive parts. If s ≤ r,
remove the smallest part and add one to the largest s parts. Otherwise
subtract one from the largest r parts and append a part r. The moves
are inverse and reverse parity of the number of parts whenever defined.
The exceptions have all n parts consecutive with smallest part n or n+1,
giving exponents P(n) and P(−n) and sign (−1)ⁿ. The empty partition gives
P(0). See [Franklin's proof](https://web.stanford.edu/~lindrew/18.212.pdf#page=66).

After multiplying the expansions at q and qᴰ, a contributing pair k,l
satisfies

```text
p = (1+D)/24 + P(k) + D P(l)
24p = (6k−1)² + D (6l−1)².
```

The [pentagonal check](pentagonal.mkt) verifies the affine substitution
in the `pentagonal` row by comparing the three polynomial coefficients.
Give 6k−1 and 6l−1 independent signs and call the results u and v.
They are odd and nonzero. Each pair gives four different elements
x+yw of norm 6p via x = (u−v)/2, y = v.

For the converse, an element of norm 6p satisfies N ≡ 6 or 30 modulo
36 since p ≡ ±1 modulo 6. The residues of x,y modulo 36 determine
this condition, u = 2x+y and v = y modulo 12, and membership in each
P₂(i) and P₃(j). Replay checks all 36² residue pairs. In every admitted
pair, each of u,v has exactly one sign and one parity that can yield it
as ±(6k−1) modulo 12. This lifts uniquely to an integer k for the actual
value, since increasing k by two changes 6k−1 by twelve. Thus the four
elements per pair exhaust the norm equation without overlap.

For each admitted residue pair there is also a unique i,j with
x+iy ≡ 0 modulo 2 and x+jy ≡ 0 modulo 3. Replay checks that (−1)^(k+l)
depends only on i,j, verifying every entry of the row-major `weights`
matrix. Here the rows are (+1,−1) and (−1,+1).

Consequently 4E(p) is the weighted sum over all elements of norm 6p.
Each principal ideal of that norm has two generators, related by −1,
with the same weight. So 4E(p) is twice the signed count of principal
ideals of norm 6p.

### Exhausting the primes

If p is inert, an ideal norm has even p-adic valuation, so the signed
count is zero. If p splits, unique ideal factorization gives one prime
over each of 2, 3 and p in an ideal of norm 6p. The two primes over p
have symbols t and −t. They are distinct even when t = 0. For each
possible assignment above 2 and 3, `signed_ideals` sums over all eight
choices, retaining precisely those with total symbol zero.

| Frobenius on the three roots | Signed ideal count | E(p) | Fixed roots |
| --- | ---: | ---: | ---: |
| Identity | 4 | 2 | 3 |
| Either nonidentity rotation | −2 | −1 | 0 |
| Any reflection | 0 | 0 | 1 |

Replay checks the two multiplicities in 4E(p) = 2 times the signed count,
all six coefficients in `rotations` and `reflections`, and the asserted
affine rule against the fixed-point count of every permutation.

Finally, `exceptional` supplies the distinct root counts for 2, 3 and D.
Replay evaluates f on each field and independently multiplies the formal
product through degree p by descending coefficient updates. Higher-degree
factors leave that coefficient unchanged. For 2, 3 and 23 the root counts
are 0, 0 and 2 and the coefficients are −1, −1 and 1. This completes
the argument for all primes. [Serre, §5.3](https://www.math.mcgill.ca/goren/SeminarOnCohomology/Serre.pdf#page=6)
gives the classical statement for comparison.

## Scope and tests

The cubic checker bounds |B|, |C| by 32 and the irreducibility prime and
D by 61. The splitting, norm and class bound requirements narrow this
profile to a small family. Here 24 divides 1+D, so D is 23 or 47, and
47 already has more than three candidate representatives in the class
bound. Thus the accepted exceptional product has at most 24 factors,
well within signed 64-bit arithmetic. Larger fields, composite norms in
the class bound and other products require additional rules. Exceeding
a limit cannot produce a successful verdict.

[The controls](../../examples/learn-reciprocity/refusals.sh) change both the
requested statement and the embedded claim in false-goal tests. They
also test invalid field data, weights, truncation, extra bytes, profile
changes, the boundary between files, and a valid proof for the wrong
statement. Alternate witnesses for the original claim and a second pair
for X² − 2 and X³ − X + 1 must succeed. The latter substitutes −X into
the cubic and negates its value, preserving the number of distinct roots.

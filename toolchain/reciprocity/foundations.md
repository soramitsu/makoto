# Proofs behind the prime root counts

This page records the earlier external-kernel profile. The independent
[Makoto replay](native.md) uses the same serialized proofs and checks
their dependent terms without an installed Lean toolchain. Use
`sh examples/learn-reciprocity/check.sh artin` for that path.

The combined profile `makoto-prime-foundations/1` checks two general
theorems used in the [cubic derivation](README.md). It then replays the
original [prime certificate](../../examples/learn-reciprocity/prime.proof).
The statement about primes does not serve as a hypothesis of either proof.

| Theorem | What Makoto does | Primitive proof check |
| --- | --- | --- |
| Euler's pentagonal number theorem | Checks a signed linear combination of identities at each induction step | Native natural-number induction and equality of formal coefficients |
| Unramified Artin reciprocity | Constructs the proof, composes equalities, reconstructs the exported theorem type and checks the axiom boundary | Lean 4.36 kernel replay from an empty environment |
| Independent Euler check | Audits a separate Mathlib proof export | Same empty-kernel replay |

Makoto's Artin backend uses the Lean kernel for dependent type checking.
The kernel is an external dependency. The native series checker and the
ordinary learning tests build without Lean. No network, library checkout
or elaboration is needed to replay existing exports with the pinned backend.

## Commands

From the repository root, use these commands for the native Euler proof,
the ordinary tests, and the full proof check on a machine with the
exports already present.

```sh
example=examples/learn-reciprocity
sh "$example/check.sh" euler
sh "$example/check.sh"
sh "$example/check.sh" foundations
```

For a new checkout, or to reproduce the exports from the proof producer,
run the following. The setup downloads the toolchain and mathematics
dependencies. The next command builds and checks both proof closures,
runs negative controls and places the verified exports under
`target/reciprocity/exports`. It checks an existing archive for exact
agreement before reporting success.

```sh
sh examples/learn-reciprocity/prepare.sh
sh examples/learn-reciprocity/check.sh rebuild
sh examples/learn-reciprocity/check.sh foundations
```

The [setup](../../examples/learn-reciprocity/prepare.sh) pins Lean, the NYLL
release, its dependency manifest and five module archives. It requires
Git, jq, curl, SHA-256 and tar with zstd support. The dependencies take
about 13 GiB on Apple Silicon, plus the exports and temporary files.
Set `MAKOTO_FOUNDATIONS_DIR` to put them in a different directory.
For independent verification elsewhere, use `prepare.sh --checker-only`,
copy `exports/euler.ndjson` and `exports/norm.ndjson` under that directory,
then run `check.sh foundations`. The supplied proofs must match the
[reviewable pins](../../examples/learn-reciprocity/foundations.sha256).
Changing a pin changes the statement or proof being qualified and calls
for another review.

The two checked exports below were built on Apple Silicon. Counts are
records in the serialized dependency graph, including the header. The
theorem column counts `thm` declarations, including supporting library
proofs. The three axioms occur once per export.

| Export | Bytes | Records | Theorems | Axioms |
| --- | ---: | ---: | ---: | ---: |
| `euler.ndjson` | 53,907,525 | 1,019,170 | 7,831 | 3 |
| `norm.ndjson` | 1,182,060,104 | 21,789,285 | 91,934 | 3 |

Allow time for full kernel replay. On an Apple Silicon host, `rebuild`
took 21 minutes 18 seconds after a fresh installation. The two exports
matched those from the first installation byte for byte. Checking the
norm export alone took about 24 minutes under heavier load. A truncated
norm archive caused the offline command to fail before prime replay.

## Euler's theorem by formal coefficients

The [proof](../../examples/learn-reciprocity/euler.proof) targets

```text
∏_{j≥1} (1 − q^j) = Σ_{k∈ℤ} (−1)^k q^(k(3k−1)/2).
```

The native proof works at arbitrary precision. Write q = t² so all shifts
are integral polynomials in the indices. A shift by d sends a coefficient
in position i to position i+d. Iterated shifts add their distances and
distribute over integer addition. At precision 2z all coefficients in
higher positions disappear. Substitution q ↦ t² is injective coefficient by
coefficient. No convergence assumption is involved.

### Definitions and target

Let V denote the vector with 1 in position zero and zeros elsewhere.
The only initial equations, rows a through f of
[series.mkt](series.mkt), give the following primitive recursions.

```text
P(x,0)     = V
P(x,y+1)   = P(x,y) − q^(x+y+1) P(x,y)
H(x,y,0)   = 0
H(x,y,z+1) = H(x,y,z) + q^((y+1)z) P(x,z)
C(0)       = V
C(x+1)     = C(x) − (−1)^x (t^(3x²+5x+2) + t^(3x²+7x+4)) V
```

Thus P multiplies y successive factors starting at x+1, H is a finite
weighted sum of products, and C takes the terms indexed by −x through x.
The exponents added to C are exactly k(3k−1) for k = x+1 and k = −x−1.
Each recursion mentions only earlier values in its own sequence.

The checker fixes its conclusion independently of the proof stream.
For **all natural x,y,z**, it requires

```text
P(0,z+x+1) = C(z+y)    through t^(2z).
```

Both cutoffs may grow independently. For each coefficient z in q, this
proves that all sufficiently long partial products and both-sided sums
agree. This is the formal power series identity.

### How the certificate proves it

Rows g through j are exact before any truncation. Row g moves the first
factor of P outside the remaining product by induction on its length.
Rows h and i expand the first and last factors of the summand in H.
Row j telescopes the product.

```text
g   P(x,y+1)   = (1 − q^(x+1)) P(x+1,y)
h   H(x,y,z+1) = V + q^(y+1) (1 − q^(x+1)) H(x+1,y,z)
i   H(x,y,z+1) = V + q^(y+1) H(x,y,z) − q^(x+y+2) H(x,y+1,z)
j   P(0,z)     = V − q H(0,0,z)
```

From k onward work through degree z in q. Row k proves that increasing
the third index of H from z+1 to z+2 contributes zero. Put
B(x) = H(x,x,z+1). Combining h at (x,x) with i at (x+1,x), and using
k for both boundary terms, gives l. Induction on x gives m.

```text
l   B(x)     = (1 + q^(x+1)) V − q^(3x+4) B(x+1)
m   P(0,z+1) = C(x) − (−1)^x t^(3x²+5x+2) B(x)
```

At x = z the remainder in m has shift at least 2z+1. Two more inductions,
n and o, prove stability of P and C after their respective cutoffs.
The last row p combines n, m at z, and o with the independently chosen
sum cutoff. The idea of expanding successive products also appears in
[Euler's original argument](https://arxiv.org/pdf/math/0507201#page=2).

### Replay rules

Each atom in a row has the form `+P,parity,shift,x,y,z`, or a negative
sign and any of P,H,C,V. The atom contributes its sign times
(−1)^parity times t^shift times the indicated sequence. Unused arguments
are zero. A row asserts a zero sum. Each proof lists previously established
rows with their signed shifts and simultaneous substitutions. The checker
subtracts those instances and requires the empty residual. A line
containing just `0` denotes an empty combination.

The symbol `=` selects direct derivation. An induction names x, y or z,
then supplies the zero case and the successor case separately. Only the
successor case may use I, the predecessor hypothesis with unchanged
parameters. A truncated equation cannot change its precision variable z.
No lemma can refer to a later one.

[Indices](indices.mkt) normalizes degree-two integer polynomials in three
variables. [Linear replay](linear.mkt) combines shifts, reduces sign
exponents modulo two and cancels opposite terms. A vanishing term needs
a coefficientwise nonnegative difference from 2z+1. Degree overflow,
coefficients outside ±1,000,000, a full residual buffer or malformed
input cause refusal. These bounds limit proof syntax only. The natural
variables in each induction have no machine bound.

## Artin reciprocity for the ordinary class group

Take number fields K and L with a K-algebra structure on L. Assume L/K
is abelian Galois, every nonzero prime upstairs is unramified over the ring
of integers of K, and all infinite places are unramified. Finiteness
follows from the number field hypotheses. Write Cl(K) for the ordinary
ideal class group, G for Gal(L/K), J(L) for the group of nonzero fractional
ideals upstairs, and c for the class map on fractional ideals of K.

The [Makoto producer](artin.mkt) constructs two declarations.

* `Makoto.unramifiedArtin` gives a surjective homomorphism σ from
  Cl(K) to G. For every nonzero prime p of K and every prime w over p,
  σ([p]) is arithmetic Frobenius at w. Its action on the residue field
  raises an element to the cardinality of the field below.
* `Makoto.unramifiedArtinNorm` retains these properties and proves
  ker σ = (c ∘ N)(J(L)). The norm N sends a prime upstairs to the prime
  below raised to the residue degree and extends multiplicatively.

The second declaration uses the first, so the export at its root
contains both proofs. The conclusion does not assume a class field,
a reciprocity map, a class number or a bound on the extension degree.
The statement uses Mathlib's [abelian Galois hypothesis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Abelian.lean#L23),
[condition at infinite places](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/InfinitePlace/Ramification.lean#L532)
and [arithmetic Frobenius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Frobenius.lean#L261).
The [fractional ideal norm](https://github.com/n-yamaguchi-0729/ClassFieldTheory/blob/dd6dad148c10d51f94b4d1972d89a4fcaff89314/Nyll/ClassFieldTheory/Definitions/ConductorsAndRayClassFields/FractionalIdealNorm.lean#L35)
is defined from prime exponents independently of σ.

### Construction

1. Show that the set of ramified finite primes downstairs is empty.
   Membership supplies a ramified prime upstairs, contradicting the
   finite-place hypothesis. With the infinite-place condition, this
   gives the ordinary class group projection onto the idèle-class norm
   quotient.
2. Compose that projection with the inverse of the arithmetic global
   reciprocity equivalence. Compose the two surjectivity witnesses.
3. For a finite prime use its supported idèle. [Path search](paths.mkt)
   connects its class to the ordinary ideal class, then its image in the
   norm quotient to Frobenius. Reversing one equality requires symmetry.
   The indices guide the search. The generated proof has to establish
   the actual equalities at both ends of every composition.
4. Choose the modulus with empty finite support and no real conditions.
   Transport σ across the ordinary ray-class equivalence. Apply the
   ideal-norm image comparison to that datum and transport both
   inclusions back across the equivalence. Empty support ensures every
   fractional ideal upstairs is in the norm domain.

The proof uses the [NYLL class field theory library](https://github.com/n-yamaguchi-0729/ClassFieldTheory/tree/dd6dad148c10d51f94b4d1972d89a4fcaff89314)
and Mathlib. This includes a formal proof of the general global
reciprocity equivalence. Its proof and transitive dependencies must
pass the same replay as the two final declarations. Treating the
equivalence as an extra axiom fails the audit.

### Evidence and trusted foundations

The [build driver](../../examples/learn-reciprocity/foundations.sh) checks
the emitted statement and proof source, elaborates it, and exports the
dependency graph rooted at the stronger theorem. A separate export checks
[Mathlib's formal-series product theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Pentagonal/PowerSeries.lean#L183).
That independent proof is separate from the native Euler argument.

Replay requires all of the following.

* SHA-256 identities bind the producer output and entire serialized proof
  graphs, including types and definitions. A theorem name alone gives
  no assurance about its meaning. The archive reader works on private
  copies.
* [Makoto's export audit](closure.mkt) checks the first 225 records against
  the pinned output of `leanexport Init -- propext Classical.choice Quot.sound`.
  This fixes the types of the allowed axioms. It refuses further axiom
  or quotient declarations and checks the final theorem by its complete
  hierarchical name. This scanner is for the pinned, canonical export
  format. It is not a general JSON validator.
* [Makoto's type reader](statement.mkt) reconstructs each final theorem
  type directly from its serialized expressions. The result must match
  the reviewed [Artin type](../../examples/learn-reciprocity/norm.type)
  or [Euler type](../../examples/learn-reciprocity/euler.type).
* [Lean's replay backend](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean#L56-L84)
  parses the same bytes, starts with an empty kernel environment and
  rechecks the declarations and quotient primitives. Neither an imported
  module's build status nor a list of axiom names is a proof.

The foundational trusted base includes Lean's dependent type theory and
kernel, its export reader, propositional extensionality, classical choice
and quotient soundness. It also includes the Makoto verification programs,
the native series rules, input handling, the pinned toolchains and the
mapping from the formal statements to the mathematics described here.
The ordinary prime checker still uses the specialized mathematical
reductions in [its soundness argument](README.md). The combined command
checks the two general results it invokes. It does not formalize the
whole prime checker or the correspondence between its implementation
and that argument in dependent type theory.

### Reading the actual statements

The type reader starts at the last theorem's `type` field. It
[walks backwards](backward.mkt) through the graph and follows the needed
expression, universe and name references. It needs no source file,
elaborator, pretty printer or imported module. It keeps only the terms
needed for the statement. The reader refuses an unresolved reference,
an unsupported expression in the type or exhaustion of its 2,048 slots.

In the two `.type` files, `#0` is the innermost bound variable and `#1`
is the next one out. Each `forall` or `fun` introduces one variable in
its body. A reference such as `@24` abbreviates syntax with the same
relative indices at every use. Braces contain universe arguments. The
readout keeps implicit arguments and instances and omits binder names
and hints for elaboration.

For example, in the Artin type, `@24` expands to a `MonoidHom` from
`@25` (the ordinary class group) to `@38` (the K-algebra automorphisms
of L). The existential quantifier binds this map. The three parts of
the conjunction use `Function.Surjective`, equality of `MonoidHom.ker`
and `MonoidHom.range`, and equality with `arithFrobAt`. The type reader
checks which constants and arguments occur. Interpreting the definitions
of those constants still requires mathematical review.

### Refusal tests

[Series controls](../../examples/learn-reciprocity/series-test.sh)
exercise false signs, shifts, induction variables, forward references,
precision changes, invalid degrees, bounds and wire errors. Permuting
independent terms still succeeds. The full rebuild also changes the
Frobenius conclusion to the identity and requires elaboration to fail.
[Export controls](../../examples/learn-reciprocity/closure-test.sh)
test an extra axiom, incomplete and changed foundations, wrong theorem
names, a changed conclusion under the same name and a bad final term
with valid framing. The last case passes both the axiom audit and the
type comparison before failing in the kernel. The smaller
[type reader controls](../../examples/learn-reciprocity/statement-test.sh)
exercise missing and cyclic references, a changed binder and long records
across block boundaries without using Lean.

# Native dependent proof replay

The [two conclusions](../../examples/learn-reciprocity/native/base.proof)
quantify over all natural primes. The functions on both sides are defined
by primitive recursion. The driver selects the required theorem names
and types separately from the proof library. There are no learned tables
or bounds on the prime. Use the system C11 compiler and the Makoto seed
from the repository. A fresh checkout can build the seed from its
digest-checked C11 snapshot.

```sh
export PATH=/usr/bin:/bin
example=examples/learn-reciprocity
sh "$example/check.sh" square
sh "$example/check.sh" pentagonal
sh "$example/check.sh" dependent
sh "$example/check.sh" metatheory
sh "$example/check.sh" artin
sh "$example/check.sh" native
```

The last two commands require `target/reciprocity/exports/norm.ndjson`
or `$MAKOTO_FOUNDATIONS_DIR/exports/norm.ndjson`. Use a copy of the
[pinned archive](../../examples/learn-reciprocity/foundations.sha256).
It contains proof terms originally exported from Lean, Mathlib and NYLL.
The [earlier build](foundations.md) explains how to regenerate it.
Offline verification from those terms needs no Lean toolchain or
external checker. Allow space for a private copy of the 1.18 GB archive.

| Command | Required results |
| --- | --- |
| `square` | `SquareForAll` at every prime |
| `pentagonal` | `EulerForAll` and `EulerEta` at every degree |
| `inert` | The cubic formula and one root whenever −23 is a nonsquare |
| `dependent` | The preceding results, exceptional primes, intermediate reductions and refusal tests |
| `metatheory` | [Semantic typing and consistency](metatheory.md) of the calculus, call models and checks on selected source fragments |
| `artin` | Every declaration in the unramified Artin graph, including the norm kernel |
| `export-euler` | A separate Euler proof from `exports/euler.ndjson`, plus archive and joint controls |
| `native`, `cubic` or `joint` | The Artin graph with both all-prime proofs, the native Euler proof and all reductions |

## Full replay and foundational assumptions

The [driver](../../examples/learn-reciprocity/export-test.sh) runs
`makoto-export/1` on one private copy. A digest identifies the input.
[Closure](closure.mkt) checks the allowed axiom prefix, the
[statement reader](statement.mkt) reconstructs the exported target for
comparison with [the reviewed type](../../examples/learn-reciprocity/norm.type),
and [scope](universe.md) checks binder and universe dependencies.
Each pass must succeed before the driver accepts a proof.

The [term checker](terms.mkt) uses dependent functions, impredicative
Prop, universe polymorphism, proof irrelevance, inductive types and
quotients. The [primitive boundary](boundary.mkt) requires exactly three
axioms with their full signatures, `propext`, `Classical.choice` and
`Quot.sound`. It also checks the four quotient primitives, the types
used in the axiom signatures and the literal types. The
[inductive checks](inductives.md) cover positivity, constructors,
elimination and recursor computation. The term pass checks the types
and bodies of definitions, opaque declarations and theorems in order.
Closed natural arithmetic can use a faster evaluator only after its
open recurrence equations convert by ordinary reduction.

For `native`, [joint.mkt](joint.mkt) appends the source terms and
each requested conclusion to this graph before term checking. An
import such as `@Makoto.unramifiedArtin:0,0` gives the full name and
universe arguments. [imports.proof](../../examples/learn-reciprocity/native/imports.proof)
defines the source primitives using the checked inductives. A `check`
adds a declaration whose type is the requested statement and whose
body is the named theorem. The same checker must accept that body.
The final [cubic theorem](../../examples/learn-reciprocity/native/conclusion.proof)
has no field, ideal or class group premises.

The trusted implementation includes the readers, proof rules,
conversion algorithms, driver, Makoto bootstrap, generated runtime
and system compiler. The statement files and selection of goals
determine what success means. The [independent HOL replay](metatheory.md)
proves soundness for a model of the rules. The proof that all successful
production executions realize that model remains open. These standalone
profiles change no Ofuda profile or pin.

## Smaller archive-free kernel

The [smaller kernel](kernel.mkt) implements `makoto-dependent/1`.
It has an impredicative sort of
propositions, a hierarchy of noncumulative universes and dependent functions.
A product into Prop lives in Prop. Other products use the maximum of the
two levels. Every sort has a strictly higher sort. The input spellings
are `Prop`, `Type`, `Type1` and `Type2`. The additional primitives are

* natural numbers, zero, successor, induction into Prop and recursion
  into Type, with their zero and successor computation rules
* subsets of small types, pairing an element with evidence, point and
  evidence projections and dependent elimination into Prop
* binary products of small types, pairing, both projections and dependent
  elimination into Prop
* proof irrelevance, in the form that every predicate on proofs of one
  proposition transports between any two such proofs.

See `rec_type` and `primitives` for the complete types. The
[base file](../../examples/learn-reciprocity/native/base.proof) defines
falsehood, conjunction, disjunction and existence by quantification over
propositions. Equality is Leibniz substitution. Arithmetic starts with
primitive recursion. No rule recognizes primes, fields, polynomials,
power series, theorems about them or proof digests. There is no declaration
form for a user axiom, opaque definition without a body or proof hole.

## Replaying a term

In `cert` mode the standard input contains three sections separated by
single NUL bytes. The driver supplies the base statements, adding
[lattice definitions](../../examples/learn-reciprocity/native/lattice.proof)
for Euler and the cubic. The next section contains the proof library.
The last section consists only of the caller's checks. A comment or
unfinished term cannot cross a section boundary. A theorem must have a
body and its inferred type must convert to its declaration. A check
requires the name of a previously checked theorem at the requested type.
A definition that aliases an opaque theorem cannot supply that name.
The definitions of auxiliary predicates such as `sqRing` in intermediate
checks belong to the library. Review them together with their proofs.
The unconditional targets use only the first section's vocabulary.

For small experiments, `sh examples/learn-reciprocity/check.sh kernel FILE`
checks an unframed file of declarations. Success means the file itself
type checks. To require a particular result, use the framed driver.

```text
(def Id (Pi A Type (-> A A)) (fn A Type x A x))
(thm keep (Pi P Prop (-> P P)) (fn P Prop h P h))
(check keep (Pi Q Prop (-> Q Q)))
```

`fn` and `Pi` take alternating binder names and types followed by one body.
Arrows associate to the right. Application associates to the left.
`(let x value body)` checks the value even if the body discards it.
The checker uses de Bruijn indices under binders. It opens a body with a
fresh local or a closed argument. Local names in the input may shadow
one another. Interning compares full node keys. Conversion uses beta,
let and primitive computation, with transparent definitions and sealed
theorems. Ill-typed terms, missing goals, unsupported syntax, exhausted
fuel and representation limits all fail. Limits apply to replay work,
including reduction of explicit numerals. Quantified variables have no
machine-word bound.

## Proof dependencies

[The quadratic derivation](../../examples/learn-reciprocity/native/square.md)
uses the six-periodic Pascal identity. Natural arithmetic and Bézout's
identity give an integral domain of representatives less than p. The
field argument proves existence and uniqueness up to sign, or absence.
The transfer proof converts those facts to the same recursive sum of
root indicators used in the statement. The exceptions compute directly.

[Euler's proof](../../examples/learn-reciprocity/native/pentagonal.proof)
works with pairs of natural coefficients. A pair represents the difference
between its positive and negative counts. Equality of a pair (a,b) with
(c,d) means a+d = c+b. A test function V(d) reads the coefficient after
an extra shift d. It can be any function vanishing beyond n. Write QᵏV
for d ↦ V(d+k) and Lₖ for 1 − Qᵏ. In
[series.proof](../../examples/learn-reciprocity/native/series.proof) the
finite recursion H has first term V and successive terms formed by
shifting and multiplying by one more factor. Two expansions, followed by
stability at the cutoff, give the diagonal identity

```text
B(x) = V + Q^(x+1) V − Q^(3x+4) B(x+1).
```

Telescoping expresses the product in terms of B(0). Iterating the diagonal
identity introduces the two pentagonal exponents at each absolute index.
The shift in the remaining term exceeds n. The
[degree proof](../../examples/learn-reciprocity/native/degrees.proof)
identifies the two exponents and signs with the explicit enumeration
0, 1, −1, 2, −2, … in the statement. The
[product proof](../../examples/learn-reciprocity/native/product.proof)
links shifts to finite factor selection.
[The coefficient proof](../../examples/learn-reciprocity/native/eta.proof)
first evaluates at degree n, then applies the same arbitrary-V theorem
twice to account for exponents j and 23j. It proves the signed double
sum for all degrees including zero.

The [cubic reduction](../../examples/learn-reciprocity/native/cubic.proof)
and [bridge](../../examples/learn-reciprocity/native/bridge.proof) use the
proved double sum. They split primes according to whether −23 has a square
root, count fixed points of the three-root permutation, and connect the
split case to signed counts of principal ideals.
[Finite-field lemmas](../../examples/learn-reciprocity/native/extension.proof)
and the [field of eight elements](../../examples/learn-reciprocity/native/eight.proof)
support this construction. The [field and ideal proofs](../../examples/learn-reciprocity/native/fields.md)
construct the extension, identify its fixed ring of integers, prove the
index formula for every nonzero ideal and apply the checked Artin map.
This supplies the hypotheses of the intermediate reductions for every
split prime.

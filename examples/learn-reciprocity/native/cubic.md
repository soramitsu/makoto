# Native cubic reduction

The goal `CubicReciprocity` in [base.proof](base.proof) is universal in
the prime `p`. It counts the residues satisfying `x³ = x + 1` by reducing
both sides modulo `p`. The coefficient comes from the signed product
`q ∏ (1-q^j)(1-q^(23j))`. The equality uses natural numbers on both sides
and reads `1 + positive = negative + roots`.

[cubic.proof](cubic.proof) checks `CbFromArithmetic` with two inputs,
the signed pentagonal coefficient identity at every degree and
`CbFieldTheory`. [bridge.proof](bridge.proof) uses `EulerEta` to supply the
first. The inert case and the three exceptional primes are closed. For
the remaining primes, `CubicFromDegreeOne` reduces the result to ideal
classes, degree-one primes and the relative Artin map. The
[field construction](fields.md) supplies all three. The final term
in [conclusion.proof](conclusion.proof) applies `CubicFromFixedClasses`
to `FoIdealClasses` to prove [the unconditional target](cubic.goal).

## Replay

From the repository root, run

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh dependent
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh cubic
```

The first command checks the listed reductions and runs refusal tests.
The second replays the full Artin graph from the
[pinned proof data](../README.md) and checks the unconditional theorem.
The statements, proof library and required
conclusions are separate kernel inputs. There is no Lean invocation.
The ordinary rules used in the cubic argument include products of
dependent functions, natural induction and recursion, and equality defined
by substitution. All arithmetic and finite cases are proof terms.

## Checked deductions

* `CbAtTwo`, `CbAtThree` and `CbAtTwentyThree` reduce the full definitions
  at the exceptional primes. `CbSplitOrInert` proves that testing residues
  below a variable prime decides whether any integer squares to −23.
* `CbFrobenius` counts the incidences of residue classes with three
  distinct labeled roots in two orders. It turns a field and its
  Frobenius action into the fixed point count. A reflection fixes one
  label. A rotation fixes either all three or none.
* [quadfield.proof](quadfield.proof) handles a field containing a root
  `x` but no root of `Y²+xY+x²=1`. `SpAdjoinPair` constructs pairs
  `a+bY` using `Y²=(1−x²)−xY`. The determinant of multiplication by
  a nonzero pair cannot vanish. If `b=0`, the determinant is `a²`.
  Otherwise its vanishing would make `−a/b` a root in the initial field.
  The two adjugate identities give the absence of zero divisors. The
  first-coordinate projection is a left inverse to the inclusion, which
  preserves characteristic and the initial root. The polynomial identities
  in [qf.proof](qf.proof) can be regenerated from [qf.ring](qf.ring)
  using the [native ring writer](../../../toolchain/reciprocity/ring.md).
* [lattice.proof](lattice.proof) enumerates the signed integers as
  `0,1,−1,2,−2,...`. In each block of four, the coordinates are
  `12q+r` with `r=1,5,7,11`. `CbCoordinateSquare` gives
  `u²=24P(k)+1`. `CbNormIff` turns a degree match into
  `u²+23v²=24p`. `CbIndexBound` proves `k≤2P(k)`, so the finite
  coefficient sum captures every solution. `CbEnumerate` and
  `CbCoordinateInjective` identify precisely the positive integers
  prime to 6, with no repetition.
* For any norm solution, `CbSecondUnit` rules out divisibility of
  `v` by `p`. Otherwise `p` divides both coordinates, hence divides
  24. Taking `u/v` modulo `p` produces a square root of −23.
  `CbInertEmpty` therefore rules out every term at inert primes.
  `CbPrimitive` uses congruences modulo 4, 16, 3 and 9 to prove both
  coordinates prime to 6 even when the starting equation imposes no
  primitivity restriction.
* Orient the sign of `U=±u` so `U=v mod 4`. The side over 3 is
  determined by `U=rv mod 12`, with `r=1` for a positive sign and
  `r=5` for a negative sign. For `d²=−23 mod p` the two choices of
  `t=±d` give the two slopes `U=tv mod p`. `CbWeightSign`,
  `CbReadLattice` and `CbWriteLattice` prove the translations including
  the converse. `CbLatticeValue` uses nonnegative magnitudes, allows
  both signs for `U`, and fixes `v≥0` by simultaneous negation.
* `CbSingleGenerator` proves uniqueness for each pair of slopes. For two
  representatives the cross products `uy` and `xv` are equal or opposite
  with the same choice at 12 and at `p`. Each product is less than
  `6p`, since `23(uy)²≤(24p)²=16(6p)²`. The combined modulus `12p`
  forces equality, and homogeneity of the norm forces both coordinates
  to agree. `CbTwoFibres` then counts the two choices over `p`.
* `CbGauss` reduces a form by swapping and shearing the basis. For
  `|b|≤a≤c` and `4ac=b²+23`, `CbBound` gives `3a²≤23`.
  `CbLeadingDetermines`, `CbClassOne` and `CbClassTwo` reduce the
  possibilities to the forms `(1,1,6)` and `(2,±1,3)` using the
  class data described below. `CbMinimum` and `CbValueOne` derive
  the minimum-one test for being principal from the norm forms.
* `CbClassReduction` derives the identity test and product counts from
  one class model shared across all split primes. `CbOmega` supplies
  the point `(1,1)` for the product over 2 and 3. The Frobenius at 2
  is nontrivial because there are no roots there. The three-class bound
  and inverse products make the kernel of the class character trivial.
  `CbDoubleClass` restores the conjugate prime over 2. `CbRotations`
  and `CbReflections` check all label choices. `CbScalePent` and
  `CbCancel` account for the multiplicities and recover the stated
  signed coefficient formula.
* [roots.proof](roots.proof) supplies `RootsExist` and `RootsInert`.
  The finite field construction and [discriminant.proof](discriminant.proof)
  prove the reflection action at inert primes. `CubicInert` checks both
  the coefficient law and the count of one root there.
* [classmap.proof](classmap.proof) turns the action of relative embeddings
  on the roots into a character. `IxCyclic` in [inertia.proof](inertia.proof)
  identifies a rotation. `CbReadRotation` extracts its label from the
  image of the first root. `CbCharacterHom` derives the addition law from
  composition, and `CbCharacterOnto` proves surjectivity from a moved
  root. `CbMoveAtTwo` supplies that root from a residue map at 2, since
  `x²=x` contradicts `x³=x+1` in characteristic 2. `IxReduceLabels`
  proves that the three roots stay distinct at every good prime.
  `CbAtPlace` recovers the specific rotation from the arithmetic
  Frobenius congruence.
* `IxTheorem` proves commutativity and a trivial inertia action for the
  integral ring under its generation and root hypotheses. The argument
  applies even to proper ring congruences whose quotient has zero
  divisors. [artin.proof](artin.proof) obtains the unramified Artin map
  from the checked archive.
  `CbMapTransfer` in [rawclass.proof](rawclass.proof) separates that
  input from the ideal arithmetic. `CbBarUnit` proves that conjugation
  fixes the principal class by changing its basis.

## Integral splitting domain

* [integers.proof](integers.proof) constructs the integers `Zi` as
  normalized differences of natural numbers. `ZiDecompose` proves
  that normalization removes the same amount from each entry.
  `ZiRing`, `ZiFaithful` and `ZiSigned` prove the domain axioms,
  injectivity of natural casts and exhaustion by signed casts.
* [trinorm.proof](trinorm.proof) works in the basis `1,X,X²` with
  `X³=X+1`. Reduction modulo 2 of the multiplication determinant
  vanishes only at the zero triple of residues. A zero determinant
  therefore allows all three integral coordinates to be halved.
  Homogeneity divides the determinant by eight, so the new determinant
  is still zero. `TrDescent` applies strong induction to the sum of the
  three absolute values. `TrNormZero` concludes all coordinates vanish.
* [triring.proof](triring.proof) uses the adjugate to exclude zero
  divisors. `TrRing` proves the integral domain axioms for
  `Tr=ℤ[X]/(X³−X−1)`. `TrNormSquare` proves that the norm of a square
  is a square by checking the corresponding identity for the adjugate.
  For the next extension write `δ=a(a−bX)−b²(1−X²)`. If `δ=0` then
  `((3X²−1)(2a−Xb))²=−23b²`. The norm of the right side is
  `(−23)³ N(b)²`. Comparing signs forces `b=0`, and hence `a=0`.
  `TrAnisotropic` supplies the determinant test `QfRegular`.
* [triglobal.proof](triglobal.proof) constructs
  `Tg=Tr[Y]/(Y²+XY+X²−1)`. It proves characteristic zero, decidable
  equality and the three distinct roots `X,Y,−X−Y`. `TgSpan` proves
  generation from the first two roots and the ring operations, with
  no division. `TgGenerated` provides the induction principle used in
  the inertia argument.
* [cycle.proof](cycle.proof) gives the explicit cyclic automorphism
  `σ` sending `X→Y→−X−Y→X`. In the basis `1,X,X²,Y,XY,X²Y` it maps
  `(a,b,c,d,e,f)` to `(a+c−e,−d,e−c,b−d−f,−c,f)`. Multiplicativity
  for the two generators extends to every element by `TgSpan`.
  `CyClassify` and `CyPowerUnique` show that every embedding fixing
  the discriminant product `D=(X−Y)(Y−Z)(Z−X)`, with `Z=−X−Y`,
  agrees pointwise with exactly one of `1,σ,σ²`.
* For the order with `w²−w+6=0`, `CyIn` sends `u+vw` to
  `(u−v,−v,0,v,0,−3v)`. The kernel checks addition, multiplication,
  zero, one and injectivity. `CyDiscriminant` proves `2w−1=D`.
  `CyInFixed` and `CyInImage` identify the image exactly with the
  fixed ring of `σ`. The inverse on fixed points sends the six
  coordinates to `(a+d,d)`. `CyUnramified` proves commutativity and
  trivial inertia for the generated ring.
* [cyorder.proof](cyorder.proof) transfers the domain laws to
  `CyOrder`. [integral.proof](integral.proof) proves `CyIntegral`.
  Suppose `x=(a+bw)/n` has integral trace and norm. The identities
  `4N−Tr²=23b²` and `2N−Tr·b−11b²=2a²` on the numerator imply
  divisibility of `b`, then `a`, by `n`. The key lemma `CiSquareDiv`
  shows `n² | p b²` implies `n | b` for prime `p`. Write `n=ud` and
  `b=vd` and cube the Bézout identity `mn−lb=d` to get `u² | p`.
  Finally, `CyFraction` multiplies an arbitrary fraction by the
  conjugate of its denominator and cancels the same conjugate after
  applying the scalar result.
* [fixedden.proof](fixedden.proof) clears any nonzero denominator
  `d` in `Tg`. The product `d·σ(d)·σ²(d)` is a nonzero element of
  the embedded order. The square of its quadratic norm is a positive
  natural multiple of `d`. In the joint replay, the localization
  witness provides `y·j(d)=j(a)`. [fixedfraction.proof](fixedfraction.proof)
  uses that multiple of `d` to prove `FfFixed`. Every fixed element
  `y` of the fraction field has `y·n=j(CyIn x)` for some positive
  natural `n` and some `x` in the quadratic order.

The polynomial identities are generated by the native
[ring writer](../../../toolchain/reciprocity/ring.md) from
[triring.ring](triring.ring), [cycle.ring](cycle.ring) and
[integral.ring](integral.ring). The kernel checks each proof term.

## Ideal arithmetic and the Artin map

[degreepackage.proof](degreepackage.proof) records the arguments of
`CubicFromDegreeOne`. [globalpackage.proof](globalpackage.proof) fixes
the actual integer and splitting domains and the discriminant product.
The following intermediate hypotheses are instantiated by the
[number-field and ideal proofs](fields.md).

1. **Classes and indices.** Use the ideal classes `T` of the order,
   their multiplication `op`, conjugation `bar`, unit `e`, and
   `a=[(2,w)]`. Supply `IdClass` and `IdMult` for a relation
   `R z n J` recording an ideal in class `z` with index `n`.
   [ideal.proof](ideal.proof) derives the basis laws from this data.
   [idealinverse.proof](idealinverse.proof) supplies the inverse-class
   law. [atlas.proof](atlas.proof) obtains the form data required by
   Gauss reduction. [spectrum.proof](spectrum.proof) transports
   normalized norms through changes of representatives.
2. **Prime representatives.** Interpret `primeAt z p` as existence
   of a prime in class `z` of absolute norm `p`. Supply `RdAssignment`
   assigning classes to degree-one ideals. [degreeone.proof](degreeone.proof)
   builds these ideals from reductions to residue fields. For
   `d²=−23 mod p` the chosen prime has `2w−1=−d mod p`.
   [comaximal.proof](comaximal.proof) and [canonical.proof](canonical.proof)
   handle products with the primes over 2 and 3, the triangular
   basis for the intersection and its translation into the two slopes.
3. **Class field theory.** `CbGlobalMap` requires a multiplicative
   class action by relative embeddings of `Tg` under the abelian and
   trivial-inertia conclusions. For each `primeAt z p`, `CbPlace`
   requires a unital reduction map to a domain of characteristic `p`,
   with decidable equality, satisfying `ρ(art(z)(x))=ρ(x)^p` for
   every element of `Tg`. The exponent is `p` because the base prime
   has absolute norm `p`. [numberfields.proof](numberfields.proof)
   gives a further reduction using the number field interfaces and
   unramified Artin reciprocity. [specialize.proof](specialize.proof)
   supplies the fields and the action, and [places.proof](places.proof)
   constructs the reduction maps.

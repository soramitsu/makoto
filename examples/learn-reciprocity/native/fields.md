# Closing the cubic proof

The last line of [conclusion.proof](conclusion.proof) applies
`CubicFromFixedClasses` to `FoIdealClasses`. Its result is
`CubicReciprocity`, defined in [base.proof](base.proof) as

```text
(Pi p Nat (-> (Prime p) (CbExact p)))
```

For each prime this asserts that one plus the positive contribution to
the coefficient equals the root count plus the negative contribution.
The [elementary reduction](cubic.md) handles the exceptional primes and
the inert case. The split case needs a global class action compatible
with arithmetic Frobenius. This page traces how the proof constructs it.

## The fields

1. [triglobal.proof](triglobal.proof) gives the integral domain `Tg`
   with roots X, Y, −X−Y. Its elements are pairs of integer triples.
   The defining equations are X³=X+1 and Y²=1−X²−XY.
   [cycle.proof](cycle.proof) constructs rotation of the roots. It
   identifies the fixed subring with the image of the quadratic order
   `CyOrder`, whose generator satisfies w²=w−6.
2. [makering.proof](makering.proof) builds ring instances for the
   checked library. [rotations.proof](rotations.proof) constructs a
   finite group of relative embeddings acting on `Tg`.
   [fixed.proof](fixed.proof) extends the action to the fraction field L
   and takes K to be the fixed field. [finiteness.proof](finiteness.proof)
   uses the six integer generators to obtain the number field structure
   and the map into the ring of integers of L.
3. [galois.proof](galois.proof) identifies the group with the relative
   automorphisms of L over K. The action on `Tg` is faithful and
   commutes with the map into the ring of integers. These facts let the
   proof detect both commutation and inertia on the explicit roots.

## From the Artin map to residue fields

[inertia.proof](inertia.proof) proves that the relative action is
abelian and detects trivial inertia using the three roots.
[unramified.proof](unramified.proof) transfers this criterion to the
rings of integers. [standard.proof](standard.proof) supplies the
finiteness, flatness and separability conditions. The element of K
whose square is −23 excludes real embeddings, as proved in
[infinite.proof](infinite.proof).

[artin.proof](artin.proof) specializes the checked
`Makoto.unramifiedArtin` to the small universes and extracts
multiplication and the image of a prime class. The archive also
contains a proof characterizing the kernel by norms. The cubic
argument uses only the former properties.
[application.proof](application.proof) applies the theorem to the
relative action. For each base prime of absolute norm p,
[places.proof](places.proof) chooses a prime above it and constructs
the reduction into its residue field. The congruence in
[frobenius.proof](frobenius.proof) gives the action by p-th powers.
[numberfields.proof](numberfields.proof) connects these facts to
the [class character](classmap.proof) used to count fixed roots.

## The integer coordinates

The fixed field construction still needs an identification of its ring
of integers with `CyOrder`. [fixedden.proof](fixedden.proof) multiplies
a nonzero denominator by its rotations and uses a quadratic norm to
obtain a positive integer multiple. [fixedfraction.proof](fixedfraction.proof)
then expresses every fixed element as an order element divided by a
positive integer.

For an integral fraction, [integrality.proof](integrality.proof) uses
the conjugate fraction to show that its rational trace and norm are
integers. [integral.proof](integral.proof) turns these divisibilities
into divisibility of the two coordinates. [coordinates.proof](coordinates.proof)
proves that the forward and inverse maps preserve the required
operations and cancel in both directions. This is `CoCoordinates`.

## The index of an ideal

The [class-group construction](spectrum.md) needs both a lattice basis
and an index formula that works for **any** basis of a nonzero ideal.

* [minimum.proof](minimum.proof) uses the finite quotient's positive
  cardinality to annihilate both coordinate generators. It finds the
  least positive horizontal step d and the least positive second
  coordinate e, represented by (d,0) and (t,e).
* [hermite.proof](hermite.proof) proves signed division and reduces
  the second coordinate first. Subtracting the corresponding multiple
  of (t,e) leaves the first coordinate to reduce modulo d. Minimality
  proves these vectors span the ideal.
* [box.proof](box.proof) constructs a bijection from
  `Fin d × Fin e` to the quotient. [idealclass.proof](idealclass.proof)
  identifies its cardinality with the absolute ideal norm.
  [determinant.proof](determinant.proof) compares the two changes of
  basis. Mutual divisibility gives absolute determinant de for every
  basis.
* [conclusion.proof](conclusion.proof) obtains `FoBases` and `FoArea`.
  Together with `CoCoordinates`, these instantiate `ChPackage` in
  [classlaws.proof](classlaws.proof). The result supplies the class
  laws, ideal multiplication and the assignment of degree-one primes.
  [specialize.proof](specialize.proof) combines these with the fields
  and action above to discharge the hypotheses of `CubicFromNumberFields`.

Run `PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh native`
from the repository root with the [proof data](../README.md) present.
The [kernel notes](../../../toolchain/reciprocity/native.md) list the
foundational assumptions and explain how replay checks each body.

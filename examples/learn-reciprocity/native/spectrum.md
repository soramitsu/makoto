# Norm values of the product ideal

[AtSpectrum](spectrum.proof) proves the equivalence in
`CbNormSpectrum` for every natural value and every admitted basis.
The inputs are an integral domain with injective natural casts
(`sqRing` and `AtFaithful`), a proof that every element is a natural
cast or its negative (`SpSigned`), a positive modulus `p`, a bit `s`
and the scaled basis data `SpRaw`. The modulus can be 1. The proof
works for arbitrary slope `t`, including either sign of a root of
−23 modulo a split prime.

## Membership and signs

Write `w²=w−6` and `z=a+bw`. The definition `SpIdeal` requires

* `2 | a`,
* `3 | a+sb`,
* `p | 2a+b−tb`.

These are the congruences for the primes where `w=0` over 2, `w=s`
over 3 and `2w−1=−t` over an odd split prime. The third condition is
vacuous for modulus 1. The proof starts with the congruences themselves.

Put `U=2a+b`, `V=b` and `r=1+4s`. From `a=2x` and `a+sb=3y`,
`SpCombine` obtains `U−rV=12(x−y)`. Conversely `SpSeparate` takes
`U−rV=12k` to `a=6k+2sV` and proves the two divisibilities.
`SpCongruence` derives the relation between signed divisibility and
natural remainders by division with remainder. `SpAlign` treats the
negative coordinate explicitly. `SpOrient` shows that simultaneous
negation permits `V≥0` while retaining both signs for `U`. Finally
`SpFour` uses `4N(z)=U²+23V²` to identify the norm condition
`N(z)=6pm`. Thus `SpLattice` and `SpIntersection` account for both
directions, even for zero or nonprimitive values.

## Change of representative

For each basis `x,y` with index `n` admitted by the given class,
`SpRaw` supplies multipliers `h,k` of nonzero norm satisfying
`N(h)n=N(k)6p`. The two inclusions in `SpMaps` specify exactly
`k·intersection=h·span(x,y)`. Witnesses for each inclusion exhibit
the actual product equality. No test of represented values occurs in
these premises. `SpLinValue` expands the norm of a linear combination
using the three coefficients in `AtForm`. `SpTransportQ` uses
multiplicativity of the norm and cancels `N(k)`. `SpHomothety` then
cancels `6p`, and `SpRepresented` handles the mixed term of either sign.

## Integral ideals and the class group

[canonical.proof](canonical.proof) gives the intersection a triangular
basis of determinant `6p`. [comaximal.proof](comaximal.proof) shows that
pairwise comaximality turns this intersection into the product of the
selected ideals. [degreeone.proof](degreeone.proof) describes each
degree-one ideal as the kernel of a surjective ring homomorphism to
`Fin p`, with a basis of determinant `p`. This includes the two ideals
used at 2 and 3. The reduction in [degreepackage.proof](degreepackage.proof)
uses the class laws, multiplication, assignment of degree-one primes
and the Artin action.

In the joint proof, [idealclass.proof](idealclass.proof) uses the
absolute norm and the class group of the actual ring of integers.
`IcEqual` and `IcRelatedEqual` convert between equality of classes
and equality of nonzero principal multiples. `IcNormCard` identifies
the absolute norm with the cardinality of the residue ring.
[classpull.proof](classpull.proof) builds an integral ideal from its
coordinate predicate and proves both directions of the correspondence
between the two ideal products. `CpAssignment` constructs height-one
primes and verifies their class and residue cardinality.

[classlaws.proof](classlaws.proof) computes the principal norm from
the determinant of multiplication by `a+bw`. `ChByClass` obtains the
two scaled inclusions and their norm ratio. `ChMatch` proves that
conjugation respects equality of classes. `ChChoose` uses classical
choice to select the resulting action. `ChPackage` supplies the class
group input to the number-field reduction given the coordinate
isomorphism (`CpCoord`), the absolute determinant formula (`CpArea`)
and basis existence for nonzero ideals (`CpBases`). Its separate
hypotheses are supplied by [coordinates.proof](coordinates.proof) and
[conclusion.proof](conclusion.proof). See [the construction](fields.md).

## Focused replay of the norm calculation

From the repository root run the following in a POSIX shell. It uses
the Makoto dependent checker and requires the full theorem type.

```sh
set -eu
src=examples/learn-reciprocity/native
d=$(mktemp -d)
for part in base lattice arithmetic bezout square residue transfer quadratic \
            degrees cubic extension eight ring identities discriminant \
            splitting triples cubicfield qf quadfield roots inertia \
            atlasidentities atlas spectrumidentities spectrum
do
    cat "$src/$part.proof" >> "$d/check"
done
cat >> "$d/check" <<'GOAL'
(check AtSpectrum
  (Pi T Type F Type Z F I F A (-> F F F) M (-> F F F) N (-> F F)
      H (AtBases T F) z T p Nat s Nat t Nat
    (let C (sqCast F Z I A)
      (-> (sqRing F Z I A M N) (AtFaithful F C) (SpSigned F C N)
          (Lt 0 p) (CbBit s) (SpRaw T F C A M N H z p s t)
          (CbNormSpectrum (AtForm T F C A M H z) p (CbSlope12 s) t)))))
GOAL
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh kernel "$d/check"
```

The [ring writer](../../../toolchain/reciprocity/ring.md) maps
[spectrum.ring](spectrum.ring) to
[spectrumidentities.proof](spectrumidentities.proof). Changing 2 to
5 in the first divisibility condition or replacing the index factor
6 by 5 in the scaled basis ratio makes the dependent checker reject
the proof.

# Why the square count depends on the prime modulo 12

The checked statement in `square.goal` names `SquareForAll`. It quantifies over
every natural prime. Both sides of `SquareExact` in `base.proof` are recursive
functions. The left counts the residues x from 0 through p−1 satisfying
x² ≡ 3 modulo p. The right returns 1 for p = 2 or 3, 2 for p ≡ 1 or 11 modulo
12, and 0 for p ≡ 5 or 7 modulo 12.

The arithmetic proof supplies the exhaustive residue split for p > 3.
`square.proof` gives an abstract argument in an integral domain of
characteristic p. Its hypotheses `sqRing` and `sqChar` list the ring laws,
nontriviality, absence of zero divisors, p·1 = 0, and distinctness of
0, 1, …, (p−1)·1. The concrete proofs `finRing` and `finChar` in
`residue.proof` discharge those hypotheses for the subtype of naturals
below p. `TrExact` in `transfer.proof` connects the abstract root sets to
the two counting functions. `quadratic.proof` applies these results and
uses direct kernel reduction for 2 and 3.

## The sign calculation

Write P₀(f) = f(0) and Pₙ₊₁(f) = Pₙ(f) + Pₙ(i ↦ f(i+1)).
The following facts use only induction and the scalar laws.

1. `sqWeight` proves Pₙ₊₁(i ↦ i f(i)) = (n+1) Pₙ(i ↦ f(i+1)).
   In particular the weighted row at p vanishes.
2. `sqEndpoints` proves Pₚ(f) = f(0) + f(p). This holds first when all
   interior values vanish. To free slot j, apply the preceding case to
   i ↦ j f(i) − i f(i). Linearity and the weighted identity reduce the
   resulting equality to the desired one multiplied by j. Cancel j using
   0 < j < p and the integral domain laws.
3. For the periodic sequence f = (1, 0, −1, −1, 0, 1, …) and its shift
   g(i) = f(i+1), the relation f(i) + f(i+2) = f(i+1) turns two Pascal
   steps into multiplication by 3 and a shift. Thus `sqOddPascal` gives
   $P_{2q+1}(f) = 3^q (f(q) + f(q+1))$. The same holds for g.

Set p = 2q+1. The four instances in `sqEulerSigns` choose the sequence so
the endpoint sum is 1 and the adjacent sum is either 1 or −1.

| p mod 12 | q mod 6 | Sequence | Adjacent sum | 3^q |
| --- | --- | --- | --- | --- |
| 1 | 0 | f | 1 | 1 |
| 5 | 2 | g | −1 | −1 |
| 7 | 3 | f | −1 | −1 |
| 11 | 5 | g | 1 | 1 |

## From the sign to exact counts

`sqDivide` and `sqRootBound` prove that a monic polynomial of degree n
has no roots outside n distinct known roots. A witness of monicity gives
a Horner decomposition, and division at a known root reduces the degree.
`sqArithmetic` uses the Pascal endpoint identity to prove
(x+1)^p = x^p + 1. Consequently all natural scalars are fixed by x ↦ x^p.
The polynomial X^p − X then shows that every fixed point is a natural
scalar.

When 3^q = 1, divide Y^q − 1 by Y − 3, obtaining a monic quotient h.
For every scalar x, x^p = x implies x = 0 or (x²)^q = 1. In the latter
case either x² = 3 or h(x²) = 0. Therefore each scalar is a desired root
or a zero of X² h(X²). This polynomial is monic of degree 2q = p−1.
`sqNonRoot` and `sqExist` use the disjunction on p distinct scalars and
the degree bound to produce a desired root constructively.

Finally, if x² = 3 then x^p = 3^q x, and x ≠ −x because 2 and 3 are
nonzero. In the positive case both x and −x are fixed, and factoring a
difference of squares rules out any third root. In the negative case a
root cannot be fixed. These are the two branches of `sqCounts`.

# A pair of unequal prescribed sets at order nineteen

**In this case each set has exactly one missing edge.**

Assume the hypotheses and the finite reduction in
[the triangle-free deletion study](RAINBOW19.md#how-the-two-prescribed-sets-can-differ),
with W different from S. Write C = S ∩ W, so S = C ∪ {p},
W = C ∪ {z}. The seven vertices in C form a clique in A.
Vertices p and z are nonadjacent. Write R for their common
nonneighbors among the other seventeen vertices, r = |R| ∈ {5,6}.
The **only** independent triples of A are {p,z,v} for v in R.

Let Q and Q′ be the nonneighbors in C of p and z respectively.
Both sets are nonempty since neither prescribed set is a clique.
They are disjoint. In the notation of the deletion study, z
belongs to Y. Any member of Q in Q′ would be adjacent to z in
D[Y], contrary to the isolation of every member of Q. Put L = Q ∪ Q′, l = |L|, F = C − L and
O = A − (C ∪ {p,z} ∪ R). Thus |O| = 10−r.

Every vertex of R sees all of L in A. Otherwise it makes a
forbidden independent triple with a missed member and the
corresponding endpoint. Two nonadjacent members of R also make
such a triple with p. Consequently R ∪ L induces a clique.
The exclusion of a biplanar nine-clique gives r+l ≤ 8.
If r = 6 we already have l = 2. We rule out r = 5, l = 3 next.

### Counting missing edges

Use J for the complement of A − {p,z}, d and e for the degrees
in A of p and z. The graph J is triangle-free. It has

```text
|E(J)| = 136 − (97−d−e) = 39+d+e.
```

For x in O, let b(x) count how many of p,z are nonadjacent
to x in A. It is zero or one. Since the complements after
deleting either endpoint are triangle-free with independence
number at most eight, every neighborhood in each has size
at most eight. Thus deg_J(x)+b(x) ≤ 8. Counting all nonneighbors
of the endpoints except each other yields

```text
Σ b(x) = 34−d−e−2r−l,    summed over O.
```

Let m count the pairs in R × F **absent from J**, h the edges
inside J[O] and u the sum of 8−deg_J(x)−b(x) over O.
The only possible J edges avoiding O go between R and F. In
the sum of the degrees on O each internal edge occurs twice, so

```text
39+d+e = r(7−l)−m + 8(10−r)−Σ b(x)−u−h,
m+h+u = 7+r+l−rl.
```

At (r,l) = (5,3) the right side vanishes. All R–F pairs
are J edges, O is independent in J and every x in O has
degree 8−b(x) in J. If b(x) = 1 then x cannot meet R in J,
nor can it meet any leaf of the endpoint it misses. Either
edge would create a forbidden independent triple in A.
This leaves at most six possible neighbors in C, short of seven.
Hence every x in O has degree eight in J and meets R. It then
avoids F by triangle-freeness, forcing its neighborhood to be
all of R ∪ L. Every vertex of R would have at least four
neighbors in F and five in O, contradicting the degree bound
of eight.

This proves **|Q| = |Q′| = 1**. The remaining cases have
m+h+u = 9−r. For any x in O, the product of its numbers of
J neighbors in R and in F is at most m, since every such pair
must be absent from J.

### A restriction in the two layers

Every member of C has a cross edge to B. The vertices p and z
each have one in at least one layer. In each layer choose one
component of the induced layer on A − C. If at least one chosen
component has a cross edge, the two chosen components'
neighbor sets in C cannot together cover C.
Indeed, in each layer contract B to a vertex and the chosen
component to another. Delete the rest outside C. These operations
are independent in the two planar drawings. Name the contracted
vertices b and a in both drawings, regardless of the original
labels. Duplicate edges can be kept in just one drawing.
Coverage would realize a biplanar nine-clique on C ∪ {a,b}.

In particular choose the p-component in each layer. Every member
of C except the unique leaf q in Q already meets one of these
components by an edge from p. Neither component can meet q.
Thus there is no path to q from p in either layer with interior
outside C on side A. All of R ∪ {z} are adjacent to q in A,
so **none belongs to both p-components**. Interchanging p and z
gives the analogous conclusion for Q′. In particular p and z
are separated in at least one induced layer on A − C.

These are necessary conditions for unequal prescriptions. They
do not decide whether a drawing exists or exclude equal sets.
A next test is to distribute the three or four units m+h+u,
then impose these component restrictions during layer assignment.

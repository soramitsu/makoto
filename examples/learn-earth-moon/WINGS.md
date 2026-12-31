# Pairwise intersecting triples on A without a four-clique in the complement

**Proposed conditional result.** Suppose A has order nineteen in a
minimum-order counterexample with one of the [seven connected cut
patterns](SEVEN-WALKS.md). If every two independent triples of A meet
and A has no independent four, then **A has at least six independent
triples**. With an independent four, [a separate argument](FOUR-K.md)
gives at least fifteen under pairwise intersection.

The argument below is by hand. Write G for the complement of A. It has
nineteen vertices, 74 edges and independence number at most eight,
using the [side counts and nine-clique exclusion](FOUR-A.md).
By [the single-deletion result](ALL19.md), no vertex of G meets all
triangles. That input uses finite computations. We assume throughout
that G has no four-clique and its triangles pairwise intersect.

## A central triangle

By [the repeated-edge result](FOUR-A.md), some edge ab lies in two
triangles. Their opposite vertices are nonadjacent since G has no
four-clique. Thus every triangle meets a or b, since otherwise it
would have to contain both opposite vertices. Take one triangle
avoiding a and another avoiding b. They meet at some c. This gives
a triangle T = abc and at least one other triangle on each of its
three edges.

Every triangle uses at least two vertices of T. For example, one
using only a would have to meet a triangle bcx outside T, forcing
the edge ax and a four-clique. In particular U = G − T is triangle-free.
For each i in T write

* Dᵢ for the vertices of U seeing the two vertices of T other than i,
* Sᵢ for those seeing i alone,
* Z for the vertices seeing none of T.

Here Sᵢ denotes a local neighbor class. These seven sets partition U.
Let D be the union of the three nonempty groups Dᵢ and call its members
**wings**. The wings are independent, since any two share a neighbor
in T and an edge between them would form a triangle using just one
vertex of T. For the same reason each wing in Dᵢ sees only Sᵢ ∪ Z
within U. Put d = |D| and n = |Z|. Each wing gives exactly one
triangle besides T. Counting edges on T and from T to U gives

```text
number of triangles = 1+d,
e(U) = 74 − 3 − (16+d−n) = 55−d+n.
```

Suppose d = 3 or 4. The three group sizes are 1,1,1 or 2,1,1.

## Why U has an odd cycle

If U were bipartite, both parts would have size eight. Every vertex
of T would see both parts, or it would extend an independent eight.
For a vertex of T with r and s neighbors on the two sides, at least
rs ≥ r+s−1 crossing pairs must be absent, since no edge in U can
have ends sharing a neighbor in T. A pair counted twice must consist
of two wings of the same group. There is at most one such pair.
Thus at least 16+d−n−3−1 crossing pairs are missing, exceeding
64−e(U) = 9+d−n.

Recall the [shortest odd cycle bound](FOUR-A.md). In a triangle-free
graph on N vertices, a shortest odd cycle of length g has no chord.
Each outside vertex has at most two neighbors on the cycle. With
three or more, some gap would be odd and of length at most g−4,
giving a shorter odd cycle. Mantel's bound on the rest gives at most

```text
g + 2(N−g) + ⌊(N−g)²/4⌋
```

edges. On sixteen vertices this is at most 57, and at most 45 if
g ≥ 7. Thus U contains a five-cycle, and
**n ≤ d+2 ≤ 6**.

## Replacing a singleton wing

Fix any i with Dᵢ = {x}, and let j,k be the other two labels of T.
Delete T′ = {x,j,k} instead of T. The resulting U′ is U with x
replaced by i. It is triangle-free by pairwise intersection. Call a
neighbor in T′ a contact for this calculation. There is exactly one
vertex with two contacts, namely i, which sees j and k. Indeed
every other triangle through two members of T′ would require another
wing in Dᵢ or a triangle using only one label of T. The only edges
of U′ whose ends share a contact join i to a member of Dⱼ ∪ Dₖ,
by listing the triangles through just one vertex of T′.
With n′ vertices of U′ lacking a contact, e(U′) = 54+n′.
We will prove **U′ is bipartite**.

### A five-cycle and two parts

Suppose otherwise. The odd-cycle bound forces a five-cycle C in U′.
At least 54−5−22 = 27 edges remain outside C. The odd-cycle bound
on eleven vertices is 26, so this remainder is bipartite with parts
X,Y of sizes 5,6 or 4,7. A smaller side of size at most three allows
at most 3·8 = 24 edges. Count one loss for each of the following.

1. A missing X–Y edge.
2. Each incidence short of two neighbors on C at a vertex outside C.
3. A vertex anywhere in U′ without a contact in T′.

The sum is |X|·|Y| + 5 + 22 − e(U′) + n′, equal to three for
5,6 and one for 4,7. Call a member v of X full if it sees all Y,
two vertices of C and a contact. Each nonfull member costs at
least one separate loss. In the 4,7 case at least three members
are full, each with an independent nine in its neighborhood, impossible.
Thus |X| = 5, |Y| = 6 and there are at least two full vertices.

Any vertex of U′ with eight neighbors in U′ and a contact must lie
on an edge sharing a contact. Its neighborhood in U′ is independent,
so the contact must see some member of that neighborhood to prevent
an independent nine. In particular every full vertex belongs to
{i} ∪ Dⱼ ∪ Dₖ. Since X is independent and i sees every one of
these other candidates, all full vertices belong to Dⱼ ∪ Dₖ.
This leaves just two or three full vertices.

### Checking the common neighbors on the cycle

For a full v write Pᵥ for its two cycle neighbors. They are
nonconsecutive and have a unique common neighbor wᵥ on C. This
vertex is nonadjacent to v by triangle-freeness. Each y in Y
misses Pᵥ since it sees v. If y has two cycle neighbors, it must
see wᵥ. Indeed, label C in cyclic order 0,1,2,3,4 with Pᵥ = {0,2}.
Then wᵥ = 1 and the only independent pairs on the remaining three
vertices are {1,3} and {1,4}.

Whenever wᵥ sees all Y and has a contact, its neighborhood in U′
is exactly Y ∪ Pᵥ, the same as v's. It already sees these eight
and the independence bound forbids a ninth neighbor. Thus wᵥ
lies on an edge sharing a contact. It cannot be i, which sees v.
Consequently wᵥ is a further member of Dⱼ ∪ Dₖ, outside X.

**Two full vertices.** The other three vertices of X consume the
entire loss budget. In particular every y in Y sees two cycle
vertices and every cycle vertex has a contact. Both common neighbors
wᵥ therefore qualify. Since |Dⱼ ∪ Dₖ| ≤ 3, there must be exactly
three wings there and just one common neighbor for the two full
vertices. The pairs Pᵥ coincide, since a cycle vertex has just two
neighbors on C. All three wings have the same neighborhood in U′.

**Three full vertices.** These exhaust Dⱼ ∪ Dₖ. There is at most
one loss left after charging the two other vertices of X. Suppose
two different pairs Pᵥ occur. Their common neighbors on C are
distinct. Every y with two cycle neighbors sees both of them.
If all y have two cycle neighbors, at least one of those two common
neighbors has a contact and qualifies, which is impossible.

Otherwise just one y is short one cycle neighbor, and every cycle
vertex has a contact. The union of the two distinct pairs has
size at least three. It avoids both common neighbors, since a
member of Y with two cycle neighbors sees both and misses the union.
Thus the complement of the union on C consists of just the two
common neighbors. The exceptional y must see one of them. This
again gives a qualifying common neighbor outside X. Hence all
three pairs coincide, and again the three wings have the same
neighborhood in U′.

In both cases these three vertices include members of both Dⱼ
and Dₖ. Each sees i in U′, and none sees x in U. Their common
neighborhood of eight in U′ therefore gives seven common neighbors
in U. But those seven must lie in
(Sⱼ ∪ Z) ∩ (Sₖ ∪ Z) = Z, contradicting n ≤ 6.
This proves the bipartiteness assertion for every singleton wing.

## Comparing two replacements

Choose singleton wings x in Dᵢ and y in Dⱼ for distinct i,j.
Such a pair exists for either value of d. Let H = U − {x,y}.
In the replacement of x the inserted vertex i sees y and every
wing of the remaining group Dₖ. The bipartition has two parts of
eight. Removing i and y gives two parts of seven in H, with Dₖ
on the side where y had been. Replacing y gives another partition
of H into two sevens with Dₖ on the side where x had been.

Orient both partitions with Dₖ in the first part. If they agree,
put x,y back in that first part together. Each has neighbors in H
only in the opposite part by its respective placement, and x,y
are nonadjacent. This makes U bipartite, a contradiction.

Otherwise let t be the number moving from the first part to the
second, equal to the number moving back. Since Dₖ is nonempty,
1 ≤ t ≤ 6. At least 2t(7−t) ≥ 12 pairs across the first cut
become internal in the second and so must be missing. Thus H has
at most 37 edges.

Both x and y have at most seven neighbors in U. Each neighborhood
is independent and can be enlarged by one of the wing's two labels
in T, since no adjacent vertices of U share a label. Therefore

```text
37 ≥ e(H) ≥ 55−d+n−14 ≥ 37+n.
```

Equality forces n = 0 and seven neighbors apiece. Each wing then
sees the entire opposite part of its partition of H. Those two
opposite parts have 7−t ≥ 1 vertices in common. Yet the neighborhoods
of x and y in U lie in Sᵢ and Sⱼ respectively when Z is empty,
so are disjoint. This proves the required contradiction.

The proof needs independent review, including its earlier inputs.
It leaves open six or more pairwise intersecting triangles in the
four-clique-free case, and gives no further restriction on disjoint
triangles or on the overall order of a counterexample.

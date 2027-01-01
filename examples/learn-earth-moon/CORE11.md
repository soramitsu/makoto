# Excluding the eleven-vertex core in the 22-edge case

**Proposed lemma.** In the [seven connected cases](SEVEN-WALKS.md)
with |A| = 17, take a nonedge pq of S as in [the order argument](ORDERS.md).
There is no eleven-vertex induced vertex-minimal nine-chromatic J in
A − {p,q}. The proof uses both drawings of the original graph.

Write W for the second eight-set called T in the seven-walk argument.
Every A contact is in S ∪ W. Each set has eight different colors and
their palettes agree in every nine-coloring of A. Every degree-seven
vertex in S must therefore see exactly the seven colors on the other
members of S, each once. Missing one would let it take that color.

The two sides have 6n−17 edges each for their respective orders n.
Count a completed cross edge in both layers if repeated. With 22
cross edges counted this way the sum of both planar bounds is reached.
Both layers are simple triangulations with disjoint internal edge sets
on each side. B is connected in both. In particular contracting B to one
vertex in both layers gives a common terminal adjacent to all of S.
We use [Tutte's exclusion of biplanar K₉](https://doi.org/10.4153/CMB-1963-026-x).

## A drawing obstruction

Suppose W = S and S induces K₈ minus pq. Suppose also that the nonempty
set C = A − S has neighbors in S only among p,q and two others s₁,s₂.
This is impossible.

A path from p to q with interior in C in either layer would complete
K₈ in the union. Keep only that path outside S in A in that layer,
suppress its interior, discard C in the other layer and contract B
in both. This gives K₉. Thus in each layer every component on C
touches at most one of p,q. It has no neighbor in B since W = S.

In a simple plane triangulation on at least four vertices the cyclic
neighbors of a vertex form a cycle. Deleting one vertex, then a second,
preserves connectivity by routing around each deleted vertex on its
neighbor cycle, which at the second step may lack one vertex. Further,
any separating triple is a triangle. Each of the three has a neighbor
in every remaining component by 3-connectivity. Its neighbor cycle
therefore needs both other members of the triple to separate neighbors
in distinct components.

Consequently each component on C has exactly three outside neighbors
in its layer, including s₁,s₂. These separate it from B. Thus the edge
s₁s₂ belongs to both layers, impossible.

## The six vertices outside J

Suppose J exists. It is K₆ joined to C₅, with 50 edges. Any vertex
can be exposed as a singleton color by eight-coloring its deletion.
Any nonadjacent pair can share a color by moving one vertex into
the other's singleton class. Write R = A − J. Exactly 35 edges are
incident to these six vertices, each of degree at least seven in A.

First suppose each vertex of R has at most seven neighbors in J.
Any nine-coloring of J extends even after prescribing one legal color
on one vertex of R or the same legal color on p and q. Indeed, remove
unassigned vertices successively when they have at most seven neighbors
in J and the remaining unassigned set together. Reinsert in reverse
order, also avoiding the one prescribed color. For an unrestricted
extension choose any legal color on a first vertex of R. A stuck set of size
k = 2,3,4,5 would require at least

```text
8k − k(k−1)/2 + 7(6−k) − (6−k)(5−k)/2 = 37,39,39,37
```

edges incident to R, counting edges within or from that set to J,
then all edges incident to the rest of R. A singleton cannot be stuck.
The same procedure lets us avoid any one color throughout R if a
degree-seven vertex is present to remove first.

Thus S ∩ J is a clique, and every vertex of S ∩ R sees all of S ∩ J,
by the singleton and pair colorings. The J neighborhoods of p and q
cover J, or both could take a missed singleton color. Their sizes sum
to at most 35 − (28 − 6) = 13, reserving edges for the other four.
Their intersection contains S ∩ J, of size at least two. Hence equality
holds, S ∩ J = {s₁,s₂}, R ⊂ S and the remaining four vertices of R
form a clique of degree-seven vertices.

Expose any vertex of C = J − {s₁,s₂} and extend avoiding its color
on R. Its color is absent from S, so that vertex cannot belong to W
or be adjacent to any of the four degree-seven vertices. This proves
W = S and the required restriction on neighbors of C. Each of the
four has all seven neighbors inside S, so S induces K₈ minus pq.
The drawing obstruction applies.

## A vertex with many neighbors in J

Now let t in R have k ≥ 8 neighbors in J. Put H = J + t and L = R − {t}.
The five in L need at least 35 − 10 = 25 edges incident to them, so
k ≤ 10. There are 35 − k ≤ 27 such edges. Their degree sum is at
most 37, so at most one has degree above eight. Each has at most
13 − k ≤ 5 neighbors in H by reserving 22 edges for the other four.

Every coloring of H extends, even with one compatible prescription
in L or the same compatible prescription on two nonadjacent vertices
there. Color the remaining vertex of degree above eight first if
present, then the others greedily. Also we may avoid any one color
on all of L without prescriptions. Use the removal argument above.
For 1 ≤ j ≤ 5 the stuck-set lower bound
8j − j(j−1)/2 + 7(5−j) − (5−j)(4−j)/2 is at least 30.

If both p,q belong to L, their H neighbors must show all nine colors
in every H coloring. Their neighborhood sizes sum to at most
35 − k − (21 − 3) ≤ 9. Thus k = 8 and nine vertices of H are always
differently colored. Every J coloring then extends to H, and t can
share a color with any nonneighbor by singleton exposure. Thus the
nine vertices form K₉, impossible.

Relabel so that t = q. Write T for its 11 − k nonneighbors in J.
Every J coloring extends to H. This is immediate for k = 8. For
k ≥ 9, T must contain one of the six universal vertices of J. Otherwise
t sees all six and at least three vertices of the pentagon, including
two adjacent ones, giving K₉. A missed universal vertex supplies a
singleton color. For every k, t can also be made to share the color
of any chosen member of T by exposing it.

As before S₀ = S ∩ J is a clique. All members of S outside J see
all of S₀ by singleton exposure and extension. Moreover p must see
every member of T, since otherwise p and t could share its singleton
color. Thus

```text
13 − k ≥ d_H(p) ≥ |S₀| + |T| ≥ 2 + 11 − k.
```

Equality gives S₀ = {s₁,s₂}, R ⊂ S and a clique of four degree-seven
vertices L − {p}, by equality in the reservation of 22 edges.

In any H coloring, each H neighbor of these four must use one of the
three colors of S₀ ∪ {t}. Otherwise extend while avoiding its color
on L, contrary to the degree-seven observation. These neighbors have
distinct colors at each of the four, so each has at most three H
neighbors and must see all four others in L. Thus L is a clique and
each of the four sees s₁,s₂ and one more vertex in H always colored
like t.

Likewise W ∩ H can only use the three colors on S₀ ∪ {t}, by avoiding
any other color on L. Hence W contains L, and W ∩ H has exactly those
three colors. It includes s₁ and s₂ by exposing each as a singleton,
since t is adjacent to both. Its third member is always colored like t.

If |T| ≥ 2, only t always has its color. For any other candidate
expose a different member of T and give t its singleton color.
Thus W = S, S induces K₈ minus pt and C = J − S₀ sees only p,t,s₁,s₂
outside C in A. The drawing obstruction again applies.

Finally let T = {u}. Only t and u can always carry that color by
the same exposure argument. H has twelve vertices and sixty edges,
so it is triangulated in both layers. Each layer of H − S₀ contains
a t-to-u path by 3-connectivity. In each layer keep that path, t,u
and their edges to S₀ and L, discard the other vertices of H − S₀
and all extra edges at internal path vertices, then contract the path.
The common representative sees s₁,s₂ via t, p via u, and the four
other members of L via t or u. Together with L and S₀ it gives K₈.
All eight retain contacts to B from S. Contracting B in both layers
again gives K₉. This finishes the exclusion.

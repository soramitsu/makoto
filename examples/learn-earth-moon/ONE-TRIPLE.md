# Excluding exactly one independent triple

**Proposed conditional improvement.** In the [seven connected
patterns](SEVEN-WALKS.md), if B has order nineteen, then for each
absent y there are **at least two distinct independent triples in
B − y**. They may overlap. This does not raise the minimum order.
The [earlier enumeration](RUNS19.md) handles zero triples. This
argument for one triple is by hand.

Keep the notation of [the matching argument](RUNS19.md#matchings).
In particular D is the complement of B − y, E ≥ 64 is its edge count,
Y consists of the 74−E nonneighbors of y in B, and w is the other
required vertex. The independence number of D is at most eight since
B cannot contain a nine-clique. The neighborhood of y in B cannot
contain an independent eight of D either.

Suppose D has exactly one triangle T. The graph U = D − T is
triangle-free on fifteen vertices and each of its vertices has at
most one neighbor in T. Call such an adjacency a contact with T.
If n vertices of U have no contact, then

```text
E = e(U) + 18 − n,       e(U) ≥ 46 + n.
```

Here e counts edges. We say x is exposed if U − x has a perfect
matching. With x in Y this gives a nine-coloring of B with classes T,
the seven matching edges and {x,y}. So **any exposed vertex of Y is
the unique common vertex h**. Also w must belong to T in this case.
Indeed w is adjacent to y and distinct from h. It must be absent,
and a pair containing w would need h as its second member to meet all
three runs. Consequently the two other members of T must both be on
the first walk, since neither is h.

## Locating eight independent vertices

We use the following simple odd-cycle bound on a nonbipartite
triangle-free graph on m vertices. For a shortest odd cycle of length
l count the cycle, at most two contacts to it per outside vertex and
the remaining edges by Mantel. The [shortest-cycle reasoning](RUNS18.md#a-bound-on-sixteen-vertices)
gives at most

```text
l + 2(m−l) + ⌊(m−l)²/4⌋ ≤ 5 + 2(m−5) + ⌊(m−5)²/4⌋.
```

Suppose first that U has independence number at most seven. Its
maximum degree is at most seven and it cannot be bipartite, so
e(U) ≤ 50. Every vertex is exposed. Otherwise by Tutte's theorem
deleting k vertices including the specified one leaves at least
k+1 odd components. This would require 1 ≤ k ≤ 7.

* If k ≥ 6, at least eight independent vertices remain. In the
  borderline case of seven odd components on nine vertices one
  can select two in a component of order three, or also use a
  separate component of order two.
* For k = 2 through 5, the bound
  7k + ⌊(15−2k)²/4⌋, by concentrating the remaining component
  orders as in the earlier matching argument, gives 44,41,40,41.
* For k = 1, if there is no singleton, the two odd components
  of order at least three give at most 7+30+2 = 39 edges in total.
  If a singleton remains, the other thirteen vertices have
  independence number at most six. The odd-cycle bound gives at
  most 37 edges on those vertices, and 44 in total.

Thus all of U is exposed. But E ≤ 68 implies |Y| ≥ 6, leaving at
least three members of Y in U. Only h could be exposed there.
We conclude that **U has an independent eight S**.

## Exposing all of S

Write H = U − S, of order seven. Every independent eight in U
has a contact with each vertex of T, by the prohibition of a
nine-clique in B. Also U has maximum degree at most eight.

There is a matching of seven edges in U. Otherwise add a universal
vertex and apply Tutte to this graph of order sixteen. A violating
deletion must include the new vertex. It would leave at least k+3
odd components after k deletions from U, by parity. The case k ≥ 6
contradicts the independence bound or the vertex count. For
0 ≤ k ≤ 5, counting incident edges and concentrating the remaining
component orders gives

```text
e(U) ≤ 8k + ⌊(13−2k)²/4⌋ ≤ 42.
```

The matching must pair every vertex of H into S. Starting at the
unmatched vertex of S, follow unmatched edges to H and matching
edges back. Call the reachable subset of S by C and put c = |C|.
Each vertex of C can be exposed by reversing an alternating path.
Its collective neighborhood R in H has size c−1. The graph W on
the other 16−2c vertices outside C and R has independence number
at most 8−c, as we may adjoin C. Thus its maximum degree has
the same upper bound. This gives

```text
46 ≤ e(U) ≤ 8(c−1) + (8−c)².
```

This excludes c = 2 through 6.

**If c = 1**, C is isolated in U and W has fourteen vertices
and at least 46 edges. The odd-cycle bound gives at most 43 in
the nonbipartite case. Hence W is bipartite with two parts of
seven by the independence bound. Let L count missing edges across
its parts. We have L+n ≤ 3. Each part together with C is an
independent eight. At least two vertices of T must therefore
have contacts on both parts, since C can meet at most one vertex
of T. Choose a part on which every contact has a counterpart
with the same T neighbor on the opposite part. This is possible
because only one T vertex could have contacts on just one side.
For each contacting vertex in the chosen part at least one cross
edge is missing, or D contains another triangle. These losses are
distinct. Thus L+n ≥ 7.

**If c = 7**, R has six vertices and W consists of an edge.
Adding either endpoint to C gives an independent eight. Each
vertex of T has a contact in C, since the two adjacent endpoints
cannot share a neighbor in T. Write b for the number of edges
in R and L for the number missing between C and R. Summing
degrees in R gives e(U) ≤ 49−b, so b ≤ 3. Counting instead the
cut and at most six edges from R to W gives e(U) ≤ 49−L+b.
An edge in R forces L ≥ 7, so b = 0. Each contact from R to T
now forces a distinct missing edge to C. Thus L+n ≥ 6, whereas
46+n ≤ 49−L.

This leaves c = 8. Every vertex of S is exposed, so **Y meets S
exactly in h**. It must meet S to prevent a nine-clique with y.

## Removing one chord

Write T = {w,p,q}. The exposure of h showed that p,q both lie
on the marked walk. Also w has a neighbor s in S − {h} in D.
Otherwise y,w and these seven vertices give a nine-clique in B.
Expose s in U and use pairs ws and pq instead of the singleton
and triple. If p,q both belong to Y, give y the color of pq.
Then the required color of w misses a run, since s is not h.
Thus **at most one of p,q belongs to Y**.

Draw pq as a red chord, taking any occurrences on the walk. The
new graph remains biplanar, so D′ = D − pq has independence
number at most eight. It is triangle-free with at least 63 edges.
The [perfect matching lemma](RUNS19.md#matchings) applies unchanged.
Its largest upper bound for an obstruction is 62. If h had a
neighbor in D′[Y], extend that edge to a perfect matching of D′
and give y its color. The resulting coloring of B leaves w with
a partner other than h, impossible. Consequently h is isolated
in D′[Y].

## Counting the remaining edges

Let A₀ = S − {h}, let d be the degree of h in U, let M count
missing edges between A₀ and H and put b = e(H). Since w is
adjacent to y in B and Y contains at most one of p,q, H contains
at least |Y|−2 vertices of Y. Therefore

```text
d ≤ |H − Y| ≤ E−65,
E = 67 − M + b + d − n,      M+n ≤ b+2.
```

Every vertex of T has a contact in A₀. For one outside Y this
follows by adjoining y and A₀ if the contact is absent. For one
inside Y it follows because h is isolated in D′[Y] and S must
have a contact with that vertex. Hence every contacting vertex
in H costs a distinct missing edge to A₀. We get M+n ≥ 7 and
b ≥ 5.

Let τ be the minimum number of vertices meeting every edge of H.
Each of the seven vertices of A₀ misses at least τ vertices in
H since its neighbors are independent. Thus 7τ ≤ M ≤ b+2 ≤ 14
by Mantel. A cover of size two gives at most eleven edges and
would require at least fourteen missing edges. Therefore τ = 1,
so H is a star with possible isolates and 5 ≤ b ≤ 6. No vertex
of A₀ can meet the center. It would miss at least five leaves
and the other six vertices would miss at least one each, whereas
M ≤ 8. The center thus has no neighbor in S except possibly h.
But a matching exposing h must match the center to A₀. This
contradiction excludes exactly one triple.

The next case has at least two triangles in D. If two are disjoint,
a perfect matching on the remaining twelve vertices would give
an eight-coloring of B − y and a fresh color at y. Hence every such
pair of triangles must obstruct that matching. The [next argument](MORE-TRIPLES.md)
uses this obstruction and also handles overlapping triangles.

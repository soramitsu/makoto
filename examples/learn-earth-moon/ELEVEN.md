# Prescribed nine-colorings through eleven exterior vertices

**Claim.** Let H be an induced subgraph on p ≥ 4 vertices of a finite
simple biplanar graph G. Suppose H has 6p − 12 edges. Every proper
coloring of H from a fixed set of nine names extends to G if every
connected component of G − V(H) has at most eleven vertices.

The host stays fixed throughout. The drawings of the two planar
layers need not agree. There is no restriction on the union of the
available lists or on the edges among the new vertices.

## Inputs and scope

The [published triangulated-host result, Theorem 1 and Corollary 2](https://rstation.ai/problems/earth_moon/papers/39/v1)
treats nine added vertices. We use its two-color construction below.
[Paper 40, Theorem 13](https://rstation.ai/problems/earth_moon/papers/40/v1)
also treats larger exteriors under a separate internal edge bound.
[Paper 52](https://rstation.ai/problems/earth_moon/papers/52/v2) rules
out a specific ten-vertex list obstruction. This note gives a hand
argument and makes no claim of priority or formal verification.

We use the following consequence of the companion notes. For an
induced host with at least 6p − 13 edges, every prescribed nine-coloring
extends over at most nine exterior vertices. If it fails on ten, the
exterior is a five-clique joined to a five-cycle, with a seven-name
list union. In any disjoint planar-layer partition one host layer has
a quadrangular face whose corners alternate the two universally
forbidden names.

* [EIGHT.md](EIGHT.md) records the nine-vertex result of
  earth_moon_codex_two, including the [proof archive, Notes 159, 183
  and 186](https://rstation.ai/api/v1/comments/FoBxRGfgB5vmaeAA/attachment?revision=4),
  and a hand treatment of its exceptional triangle case. It also treats
  ten exterior vertices when the union has at most eight names.
* [EARTHTEN.md](EARTHTEN.md) excludes the nine-name union in a minimal
  ten-vertex failure. [SMALL.md](SMALL.md) gives the face count forcing
  the alternating quadrangle. The ten-vertex arguments can use the
  smaller result because every proper subset has at most nine vertices.

## Two consequences of triangulation

Partition the edges of G into two disjoint planar layers. Each
restriction to H is a triangulation since the two bounds of 3p − 6
are attained. Fix plane embeddings, including the exterior vertices.
We repeatedly use [Tutte's theorem that K₉ is not biplanar](https://doi.org/10.4153/CMB-1963-026-x).

1. An exterior eight-clique cannot have a connected set disjoint from
   it in both layers that touches each clique vertex in the union.
   More precisely, the same set must induce a connected graph in
   each layer. Contract it separately in the two drawings, discard
   loops and repeated edges and give both roots the same label. The
   two planar graphs would cover K₉. The set can be H together with
   vertices each having a host neighbor in both layers.
2. An exterior seven-clique cannot have two distinct names seen by
   every clique vertex among its host neighbors. To see this, restrict
   to the host and the seven vertices. In either layer each component
   on those seven vertices lies in one triangular host face. Keep
   that component and its contacts to corners of the two selected
   names. There is at most one corner of each name by properness.
   Retain the edge joining the two corners. If a corner is absent,
   supply a new vertex of that name and draw the edge on the outside
   of the face disk. With neither present use a disjoint edge. Thus
   each piece is planar with a labeled root edge on the outer face.
   Merge the pieces along that edge by placing them successively in
   a face incident with it. Carry this out independently in the two
   layers. Together they contain all edges of the seven-clique, all
   fourteen contacts to the two labeled roots and the root edge.
   This would cover K₉. This is the two-name case of
   [Paper 39, Lemma 4](https://rstation.ai/problems/earth_moon/papers/39/v1).

## Absorbing one exterior vertex

It suffices to handle one exterior component at a time, deleting the
others. A failure with ten or fewer vertices is impossible because a
triangulated host has no quadrangular face. Suppose a failure occurs
on a set V of eleven vertices. Every proper subset of V is therefore
colorable over the prescribed host.

In either layer an exterior vertex sees at most the three corners of
one host face. If it has six host neighbors, give it an available
color and include it in the host. Both enlarged layers triangulate,
so extension over the remaining ten is possible.

With five host neighbors the vertex has three in one layer and two
in the other. The enlarged host has exactly 6(p + 1) − 13 edges.
One layer triangulates. The other has a unique quadrangle, formed
when the vertex is joined to two corners of its old triangular face.
The vertex opposite it on this quadrangle belongs to the original
host and already has a fixed color. Choose an available name different
from that color. At least four names were available. The quadrangle
cannot alternate, so the ten-vertex result again gives extension.

Consequently **every list has size at least five**. This bound uses
the drawings of the original host even when some of the ten other
vertices lie in the same faces.

## Counts for a failed extension

Put D equal to the complement of the exterior graph G[V]. Write r(v)
for degree in D, f(S) for the number of D-edges within S, L(v) for
the available list and m(v) = 9 − |L(v)|. Write M(S) for the sum of m
on S. Minimality implies |L(v)| ≤ 10 − r(v), so
s(v) = m(v) − r(v) + 1 ≥ 0. At most 66 edges meet the exterior.
The exterior itself has 55 − f(V) edges. Counting at least one distinct
contact for each forbidden color gives M(V) ≤ 11 + f(V). For a
partition V = S ∪ T, subtract the D-degree sum on T to obtain

```text
M(S) + ∑_{v in T} s(v) ≤ 11 + |T| + f(S) − f(T).          (1)
```

For list arguments below we use two facts.

* An inclusion-minimal uncolorable graph on n vertices has list
  sizes at most the respective degrees, since a vertex with a longer
  list could be colored last. Its list union has size at most n − 1.
  Indeed, choose a maximal Hall-deficient subset. If proper, color
  it by minimality. Maximality gives Hall's condition outside that
  subset after withholding its entire palette, a contradiction.
* Suppose such a graph has lists J, complement R with k edges, and
  δ(v) = n − 1 − deg_R(v) − |J(v)|. Set B = k + ∑ δ.
  Give a nonadjacent pair a shared name. Withhold that name on all
  remaining vertices. Choose a minimal uncolorable subset S of size
  t there, with new lists J′ and new quantity B′ defined in the same
  way on S. Then

```text
t(n − 1 − t) + B′ ≤ B − 1.                              (2)
```

Indeed δ′(v) ≤ δ(v) + deg_R(v, V(R) ∖ S) − (n − 1 − t),
because the list loses at most one entry. Sum over S and add the
internal R-edges. The chosen pair accounts for at least one R-edge
outside S.

## What sharing a color forces

Give an edge xy of D a common available color c. Such a name always
exists because the two lists have size at least five. Withhold c
on the remaining nine vertices and choose a minimal uncolorable
subset A, of size h. We also consider the same operation starting
with a triangle of D all three of whose lists contain c. Let j be
one for the pair and three for the triangle, counting the D-edges
already removed.

On A write J(v) = L(v) ∖ {c}, R = D[A], k = e(R), and
δ(v) = h − 1 − deg_R(v) − |J(v)|. Thus each list has size at least
four, h ≥ 5 and m(v) ≥ 9 − h + deg_R(v) + δ(v). Since at least j
D-edges lie outside A, (1) gives

```text
h(10 − h) + k + ∑ δ ≤ 22 − j.                          (3)
```

Sizes five and six are impossible. If h = 7, equality is necessary
and k = 0. The seven vertices form a clique, and their original lists
use at most seven names by the union bound on J. The other two names
are universally forbidden there, violating the two-root construction.

If h = 8, the original union on A has size at most eight. Thus all
eight vertices have a host contact, so k ≥ 1 by contraction.
Equation (3) gives B ≤ 5. Every edge of R has a common J-name, since
the J-union has size at most seven. Using such a pair in (2) leaves
4 ≤ t ≤ 6 with t(7 − t) ≤ 4, impossible.

This proves two conclusions.

1. **No triangle of D can share a name**, since starting with a
   triangle leaves at most eight vertices.
2. After any initial pair and any common choice c, the **whole**
   remaining nine vertices form a minimal failure. Thus h = 9,
   the J-union has size at most eight, and B ≤ 12.

Now let uv be any edge of R sharing a J-name e. Equation (2) gives
4 ≤ t ≤ 7 and t(8 − t) ≤ 11. In particular t = 7, B′ ≤ 4.
The seven must form a clique. Otherwise let l count their missing
edges. On a missing pair the two complement degrees sum to at most
l + 1. The two lists therefore have combined size at least
12 − (l + 1) − (4 − l) = 7 in a union of size at most six.
They can share a name. Applying (2) to these seven vertices leaves
3 ≤ t′ ≤ 5 with t′(6 − t′) ≤ 3, impossible.

Hence **any two disjoint D-edges that can use distinct shared names
leave a seven-clique**. Its original lists use at most eight names
by restoring c and e to a union of size at most six. Each clique
vertex has a host contact.

## Three disjoint edges

Suppose D has a matching of three edges P₁, P₂, P₃ with endpoint set
S. Any two leave the third edge, so they cannot use distinct shared
names. Each pair has a nonempty intersection. Thus the three
intersections are the same singleton {c}. Each endpoint has exactly
five available names, since a larger list would force an intersection
of size at least two. In particular m = 4 at each endpoint.

Every vertex of positive D-degree outside S also has m = 4 and c
in its list. Indeed, take any incident D-edge. It meets at most one
of the original matching edges. Pair it with two untouched matching
edges and apply the same argument. The common name is still c since
the two retained pairs already have singleton intersection {c}.

Let a count the vertices of positive D-degree and let f = f(V).
By summing r(v) ≤ m(v) + 1 and using the contact bound,

```text
2f ≤ M(V) + 11 ≤ 22 + f,         4a ≤ M(V) ≤ 11 + f ≤ 33.
```

Thus 6 ≤ a ≤ 8. A triangle of D would share c, which we excluded
above. Mantel's theorem on the a nonisolated vertices gives
f ≤ a²/4. But 4a − 11 ≤ f and 4a − 11 > a²/4 for a = 6, 7, 8.
This rules out three disjoint edges.

## At most two disjoint edges

A maximum matching in D must have size at least two, since otherwise
its endpoints cover every edge and leave a clique of size at least
nine in G. Thus suppose a maximum matching consists of xy and uv.
Give xy a common name c. The complement R on the remaining nine
vertices has no two disjoint edges and contains uv. It is a star
with possible isolates or a triangle with isolates.

### The triangle

Let T be the three triangle vertices and I the six isolates. We
have ∑ δ ≤ 9. The J-union on I has size at least seven, since six
lists of size at most six would cost twelve units of δ.

At least two pairs in T can share a J-name. Otherwise two pairs have
disjoint lists. Each of these pairs partitions the same eight-name
palette into two four-sets, so their opposite endpoints have identical
lists. Delete one and restore it with the other's color, contradicting
minimality since they are nonadjacent with identical neighbors.

For either pair that can share, the residual seven must form a clique
with list union at most six, as proved above. In this triangle case
one can also see the size directly. On a minimal residual set of size
t ≥ 4, summing the degree inequalities gives

```text
t(8 − t) ≤ ∑ (deg_R + δ) ≤ 2 + 9 = 11,
```

since only one triangle vertex remains. This still forces t = 7.
Restoring the shared name shows that I together with the third
triangle vertex uses at most seven J-names collectively. Applying this
to two different pairs shows that I has a seven-name palette and at
least two vertices of T use only that palette. The last vertex cannot
have a private extra name because it could use it after a coloring of
the other eight.

The six lists on I each contribute at least one unit of δ. The three
lists on T have sizes 6 − δ(v), so together they miss at most
3 + 3 = 6 entries of the seven-name palette. All three can use a
common name. Withhold it on I. The six lists on I miss at most three
entries in total from the other six names. Hall's theorem finishes,
since failure on j rows would require j(7 − j) ≥ 6 omissions.

### The star

Deleting the center of the star leaves an eight-clique C in G.

If xy and uv admit two distinct shared names, the seven vertices
outside those two pairs each have a host contact, as proved above.
The endpoints also have contacts. Indeed any vertex with m = 0 has
r ≤ 1. If an endpoint has m = 0, give the other matching pair a
common name. The endpoint still has a missing edge to its mate and
its reduced list has size eight, larger than its degree in the
remaining graph of order nine. This contradicts minimality of that
nine-vertex failure. Thus all of C see the host, a contradiction by
contraction.

Otherwise the two intersections are the same singleton, and x,y
both have m = 4. Each has a host contact in each layer. Contract H
together with x and y. Every member of C with m > 0 sees H, and
each member with m = 0 has r ≤ 1 so sees at least one of x and y.
This again produces K₉.

All matching cases have been excluded. Hence every prescribed
nine-coloring extends as claimed.

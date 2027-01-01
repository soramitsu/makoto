# Eleven exterior vertices and one quadrangular host face

**Proposed extension lemma.** Let G be a finite simple graph partitioned
into two planar layers. Fix plane drawings and an induced host H of order
p ≥ 4 with at least 6p − 13 edges. Fix a proper coloring of H from nine
names. If there is a quadrangular host face, suppose its colors do not
alternate between two names. Then the coloring extends whenever every
component outside H has order at most eleven.

The drawings here are of G. Faces of H refer to the inherited drawings
after deleting the exterior. The statement allows either diagonal to
have differently colored ends. The alternating case matters, as the
[23-vertex example](host/README.md) demonstrates. The argument is
private and uses [the nonalternating base case](NINE.md). It has
no claim to priority or formal verification.

## Planar observations

Work on one exterior component at a time. A simple planar graph of
order p with at least 3p − 7 edges is connected and has no cut vertex
by the bounds on its pieces. Euler's formula therefore gives triangular
host faces apart from at most one quadrangle across the two layers.
Use [Tutte's nonbiplanarity of the nine-clique](https://doi.org/10.4153/CMB-1963-026-x)
throughout.

1. An exterior eight-clique in which every vertex has a host neighbor
   is impossible. Contract H to one vertex separately in each layer.
   The same works with H enlarged by one vertex having host contacts in
   both layers if that set touches every member of the clique.
2. An exterior seven-clique cannot have two names forbidden at all
   its vertices. As in [the two-root construction](ELEVEN.md), restrict
   to those seven vertices, take each connected component in each layer
   inside its host face and retain its contacts to the two names. On
   the unused side of that disk, copies of each name can be joined
   without crossing the other name, since the cyclic order is not
   alternating. Contract each set of copies to its own terminal. Draw
   an edge joining the terminals in the unused region, supplying absent
   terminals as needed. These planar pieces can be glued along their
   terminal edge, independently in each layer. Their union covers K₉.

We also need the following variant. Suppose eight exterior vertices
form a clique except for a single pair u,v. All eight see a host color
A. In addition u sees four other host colors and v sees three others.
This is impossible.

Keep only these eight vertices, retaining all contacts to A. If some
layer gives both u and v a contact of a color other than A, select one
such contact at each. If both layers qualify, choose one with only
triangular host faces.
Make a second terminal from the selected corners, regardless of their
names. The two-root construction still works. The only possible
crossing would require both selected corners and two A corners on the
same quadrangle. If the only common layer is the quadrangular one,
at least one endpoint sees all its non-A colors in that layer, thus
at least three distinct non-A corners. If both endpoints are in that
quadrangular face, there is room for at most one A corner there. If
the selected corners are in different pieces, each piece requires
only one selected corner.

In this common layer contract the second terminal into u, creating
uv. In the other layer merge just the A corners into one terminal.
This gives K₉. In the remaining case the two endpoints see non-A
colors in disjoint layers. Then u uses all four corners of the
quadrangle and none is A. Vertex v sees three distinct non-A colors
in the triangular layer, hence must see A in the quadrangular layer.
In the latter layer the exterior component containing u has no A
contact, and v belongs to another component. After coalescing the A
corners, these components are still separate. Join u to v by a bridge
in this layer. This again gives K₉.

## Minimal failure and counts

By [the ten-vertex case](NINE.md#from-nine-to-ten-with-one-edge-of-slack),
any failure needs eleven exterior vertices V and
every proper subset extends. Let D be the graph on V of missing pairs,
with t edges, degrees d(v) and f(S) edges within S. Write L(v) for
the list of names absent from v's host neighbors, m(v) = 9 − |L(v)|,
M(S) = ∑ m(v) on S, and s(v) = m(v) + 1 − d(v).

Each list has at least four names. Indeed the planar edge bounds
allow at most seven host contacts at one vertex. With seven, give the
vertex any available name and absorb it into the host, reaching both
triangulation bounds. With six the enlarged host has at least
6(p + 1) − 13 edges. Its unique quadrangle, if any, either already
existed or contains the new vertex. In the latter case choose a name
different from the fixed opposite corner. This is possible since at
least three names are available, and the face is fixed before coloring.
In either case the remaining ten extend by the same base case.

Minimality gives s(v) ≥ 0. There are at most 67 edges beyond H and
55 − t edges within V. Hence M(V) ≤ 12 + t and 2t ≤ M(V) + 11,
so t ≤ 23 and M(V) ≤ 35. For any partition V = S ∪ T we have

```text
M(S) + ∑_{v in T} s(v) ≤ 12 + |T| + f(S) − f(T).          (1)
```

This follows by subtracting the D-degree sum on T. Call an edge of D
**shareable** if the endpoint lists intersect. An unshareable edge
costs at least nine units of m on its endpoints, each at least four.

We recall two [list facts](ELEVEN.md#counts-for-a-failed-extension).
In a minimal uncolorable list system on n vertices, the list union has
size at most n − 1 and each list has size at most its vertex degree.
Write R for the missing pairs, J for the lists and set

```text
δ(v) = n − 1 − deg_R(v) − |J(v)|,       B = e(R) + ∑ δ(v).
```

Give a missing pair a common name and remove that name from all other
lists. On any minimal failure of size b remaining, the corresponding
new value B′ satisfies

```text
b(n − 1 − b) + B′ ≤ B − 1.                                  (2)
```

Equality requires every retained list to have lost the name. The
discarded vertices have δ = 0 and induce just the selected missing
pair in R. These follow from the degree sum in the proof of (2).

## A first shared name

Give a D-edge a common name c, or do the same on a D-triangle if
possible. Write j = 1 or 3 respectively. Withhold c everywhere else
and choose a minimal remaining failure of size h. It has J-lists of
size at least three, so h ≥ 4. On this failure m(v) is at least
9 − h + deg_R(v) + δ(v), with equality precisely if c was in L(v).
Thus (1) gives

```text
h(10 − h) + B ≤ 23 − j.                                      (3)
```

Equality forces c in every retained list before deletion and s = 0
on all discarded vertices. This excludes h = 4, 5, 6.

For h = 7 we have B ≤ 1. A clique is impossible since its original
list union has size at most seven. With one missing pair all lists
are degree-sized. The two lists of size five intersect in a palette
of size at most six. Share one name there, then finish the remaining
five vertices greedily.

For h = 8 we have B ≤ 6. The J-union has size at most seven, so every
vertex sees the host, excluding a clique. A pair sharing a J-name
would leave 3 ≤ b ≤ 6 with b(7 − b) ≤ 5 by (2), impossible.

In general, on a missing edge of an n-vertex failure the two degrees
in its complement sum to at most e(R) + 1. The two lists thus have
combined size at least 2(n − 1) − B − 1. Here this is seven. Disjoint
J-lists force equality, B = 6, and every missing edge meets the
chosen edge. Each such edge has all δ outside its endpoints zero.
A triangle of missing pairs would need three disjoint lists of size
at least three. For a star with two or more leaves, each leaf has
δ = 0 by considering a different edge. Its list of size six could
not be disjoint from the center list. Thus just one edge remains,
and its two J-lists have sizes three and four. Equality in (3)
restores c everywhere. The original palette of these eight has size
eight, so one host name is forbidden at all eight vertices. The
two endpoints forbid four and three additional names. This is exactly
the excluded planar variant.

Consequently **no D-triangle can share a name**. After any shareable
pair xy and any common choice c, **all nine remaining vertices form a
minimal failure**, with B ≤ 13.

## A second shared name

Suppose two disjoint D-edges xy and uv can use distinct shared names
c and e. After xy, the pair uv shares e in the nine-vertex failure.
By (2) the next minimal failure has 3 ≤ b ≤ 7 and b(8 − b) + B′ ≤ 12.
Thus b = 6 or 7.

If b = 7, the union of the original lists on these seven has size
at most eight, so each sees the host. Here B′ ≤ 5. Any pair sharing
a remaining name would give 2 ≤ a ≤ 5 with a(6 − a) ≤ 4 by (2),
impossible. If there is a missing pair, its lists have combined
size at least six in a palette of at most six. The equality argument
above applies again. Three disjoint lists would now be possible at
size two each, but the three complement degrees plus δ would have
to sum to twelve, greater than 2B′. A star with two or more leaves
has a leaf list of size five, too large. Therefore either the seven
form a clique, or they have just one missing pair. In the latter
case B′ = 5, B = 13 and both (2) and (3) are equalities. That missing
pair has original intersection exactly {c,e}.

Suppose b = 6. Then B′ = 0, so these six form a clique C with identical
five-name lists. Equality throughout restores e and c to every list
on C. Write P for the six names on C just before withholding e and
Q = P ∪ {c}. In the nine-vertex failure the three vertices outside C
are u,v and a vertex w. They induce just the missing pair uv and have
δ = 0. Thus they form a path in G with center w.

Let N(z) be the nonneighbors of z on C and let a(z) = |N(z)|. The
J-list sizes at u,v,w are respectively 7 − a(u), 7 − a(v), 8 − a(w).
Each has a neighbor on C since the lists have size at least three.
Color C by any permutation of P. The residual path has lists of size
at least its degrees. Failure requires two distinct singleton lists
at its ends and exactly those two names at its center. Otherwise a
color outside the center list can be used on an end, or the two ends
can agree, and the path finishes. In particular every neighbor color
on C must have been available at each path vertex. Vary the permutation
to see that every J-list there contains P.

Hence a(u),a(v) ≤ 1. The residual names from P at z are precisely
the colors assigned to N(z). Therefore N(w) is the disjoint union of
N(u) and N(v). In particular **all nine original lists contain Q**.
The missing graph after deleting xy consists of the edge uv with
isolates if a(w) = 0, a four-vertex path with isolates if a(w) = 1,
or a five-cycle with isolates if a(w) = 2. In the path case the
internal vertices have m = 2 and the ends m = 1. In the cycle case
every cycle vertex has m = 2.

In both alternatives for b, at least six of the seven vertices
outside the two chosen edges have a host contact.

## Three disjoint missing pairs

Consider a matching of three edges P₁, P₂, P₃ in D, with endpoint
set S and remaining set W of size five. We first show that **no two
of these three pairs can use distinct shared names**.

Suppose two can do so. The third pair survives. In the seven-vertex
case it shares exactly the two chosen names, and in the six-vertex
case it shares at least seven names. Thus any two of the pairs can
use distinct names. Put each pair first in turn. Equality in (3)
holds every time, giving s = 0 on all six endpoints.

If any choice gives the six-vertex case, there is a simultaneous
choice of three distinct names on the matching. Use any two of
these choices. The seven-vertex case is impossible because the
third pair has a name outside the two used. Thus D minus the two
endpoints of any Pᵢ consists of a four-vertex path or a five-cycle
and isolates, since the other two edges survive.

Any two disjoint edges on such a path or cycle span exactly three
edges. Hence f(S) = 6. There are no edges within W and at most one
vertex of W meets S. Indeed after deleting any Pᵢ there is room for
only one further nonisolated vertex besides the other four endpoints.
For any two edges from W to S we can delete a pair avoiding both.
Each endpoint in S has m ≥ 1, with at least two having m = 2 by
the path and cycle descriptions. If W misses S, the D-degree sum
on S is 12, whereas s = 0 requires at least 14. If W meets S, some
deletion leaves a five-cycle, giving four endpoints with m = 2
and hence degree sum at least 16. But the single active vertex in
W meets at most one endpoint of each pair, since a triangle would
survive some deletion. The sum is at most 15.

This leaves only the seven-vertex case. For each pair the other
two can be assigned different names, and its intersection consists
of those two names. All three intersections must be the same two-set,
since otherwise there would be a choice of three distinct names.
The endpoints of each pair therefore cost at least seven units of m.
Deleting any two pairs leaves just the third missing edge, so W is
isolated. All six endpoints share a name, so D on S is triangle-free.
By Mantel's bound its degree sum is at most 18. But s = 0 requires
at least 27. This proves the assertion.

Now choose the three-edge matching to maximize the number r of
shareable pairs. Let k be the number of nonisolated vertices in W.

* If r = 0, any edge touching W is unshareable, since it can be
  completed to a matching of size three with two untouched pairs.
  Thus M(V) ≥ 27 + 4k, so k ≤ 2. A vertex of W meets at most one
  endpoint of each pair, since two disjoint lists of size at least
  four leave at most one name. Between two pairs at most three of
  the four cross edges occur. If all four occur, each belongs to a
  three-edge matching and is unshareable, again impossible by the
  list sizes. Thus t ≤ 12 + 3k + k(k − 1)/2, contradicting
  M(V) ≤ 12 + t.
* If r ≥ 2, the intersections on shareable pairs are the same
  singleton {c}. Thus M(S) ≥ 24. Every edge touching W has
  intersection contained in {c} by completing it with two untouched
  pairs, at least one shareable. Hence m ≥ 3 at the active vertices
  of W, and k ≤ 3. The lists on any matching pair have union of
  size at least seven. A vertex of W adjacent in D to both ends
  could have at most three names, so there are at most 3k edges
  across the cut. Let E be the sum of m − 3 on these k vertices.
  On each edge within W the endpoint contributions sum to at least
  two. Each vertex has degree at most two within W, so E ≥ f(W).
  Between shareable pairs at most two cross edges occur, since
  all four lists contain c and no triangle shares a name. Between
  a shareable and unshareable pair at most three occur. With four,
  each cross edge could be matched with its opposite and the
  untouched shareable pair. Its intersection would be contained in
  {c}, again leaving too few names at an endpoint. Thus f(S) ≤ 11.
  We get 24 + 3k + E ≤ M(V) ≤ 12 + t ≤ 23 + 3k + E.
* If r = 1, delete the shareable pair xy and write R for the
  remaining graph of missing pairs. Any edge of R with a disjoint
  companion there is unshareable. Every nonisolated vertex of R
  is incident to such an edge, by using the two surviving matching
  pairs. Thus for h nonisolated vertices we have 4 ≤ h ≤ 8 and
  4h + 2 ≤ M(V − {x,y}) ≤ 13 + e(R) by (1). If R has no shareable
  edge, it is triangle-free since three pairwise disjoint lists
  cannot fit. Then 13 + ⌊h²/4⌋ < 4h + 2, impossible. Otherwise a
  shareable edge uv meets all the others, so e(R) ≤ 2h − 3. This
  forces h = 4, e(R) = 5 and total cost 18 in R. In this K₄ minus
  an edge, the four edges from u,v to the two tips are unshareable.
  Each matching of two such edges attains the lower cost bound 18,
  so opposite-end lists on each edge are complementary. Thus u,v
  have identical lists. Use distinct shared names on xy and uv.
  Five of the seven remaining vertices have m = 0, contradicting
  the host-contact conclusion above.

Thus the matching number of D is at most two.

## Two disjoint missing pairs

A vertex cover of D of size at most two would leave a nine-clique,
so the matching number is exactly two. We first prove some m = 0.
Otherwise a cover of size three is also impossible by the eight-clique
observation. The Tutte–Berge formula gives a set of a ≤ 2 vertices
whose deletion leaves at least 7 + a odd components. Taking that set
and all but one vertex per component gives a cover of size at most
4 − a. Thus a = 0 and there are exactly seven components, all odd
cliques, since a nonedge in one would let us omit another vertex.
The only possibilities besides isolates are K₅ or two triangles.
In K₅ each name occurs at most twice by the shared triangle exclusion,
yet 5 × 4 > 2 × 9. Two triangles each cost at least nine by the same
argument. Adding the five isolates gives M(V) ≥ 23 > 12 + 6.

No one vertex x covers all shareable edges. Otherwise D minus x is
triangle-free. If it has no matching of size two, it is a star with
isolates or empty, giving a cover of D of size at most two. With
a two-edge matching its h nonisolated vertices cost at least 4h + 2,
where 4 ≤ h ≤ 8. Applying (1) with T = {x} and Mantel's bound gives
4h + 2 ≤ 13 + ⌊h²/4⌋, again impossible.

Every vertex z with m = 0 is isolated in D. Indeed d(z) ≤ 1. If it
had neighbor x, first share a name on an edge avoiding x and hence z.
In the nine-vertex minimal failure z has eight available names and
degree at most seven in G, impossible.

If two disjoint pairs xy and uv can use distinct shared names, the
seven vertices outside them include such an isolate z. The second
deletion must give the six-vertex case, with z playing w since the
six-clique vertices have m = 2. Thus a(w) = 0 and D minus xy has
only the edge uv, with m = 1 on both ends. Exchange the pairs.
We now have s = 0 and m = 1 on all four endpoints, so each has
degree two in D. Every other vertex is isolated. This is a four-cycle
with isolates, admitting a cover of size two.

Consequently two disjoint shareable pairs could only have identical
singleton intersections {c}. Their four endpoints cost at least
16 and induce at most four missing edges, since they share c. The
remaining vertices are independent in D. Each edge to the four has
intersection contained in {c}, by comparison with the untouched pair.
As before each of the k active outside vertices costs at least three
and meets at most one endpoint per pair. Hence

```text
16 + 3k ≤ M(V) ≤ 12 + t ≤ 16 + 2k.
```

This forces k = 0 and four edges on the four endpoints, another
four-cycle.

The shareable edges therefore meet pairwise and have no common
vertex. They are exactly a triangle T. Every other edge is
unshareable. A vertex b with m(b) = 5 cannot belong to a three-vertex
cover. It sees H in both layers. Contract H together with b separately
in the two layers. The eight remaining clique vertices outside the
cover either see H or have m = 0, in which case they are adjacent
to b in G. This would give K₉.

Any two vertices of T belong together to some three-vertex cover.
After deleting them there is no matching of size two, and all remaining
edges are unshareable, so they form a star. Hence m ≤ 4 throughout T.
Every edge from T to an outside vertex b requires m(b) = 5 and cost
four at its end in T.

If there is an edge outside T, no such crossing edge can exist.
Otherwise delete the two vertices of T off that crossing. The
remaining star has to be centered at b since it also contains the
outside edge. This would put b in a three-vertex cover. Without
crossings, the outside edges form a star on k ≥ 2 active vertices,
so M(V) ≥ 9 + 4k + 1 while t = 3 + k − 1, impossible.

If there are no edges outside T, each vertex of T must meet an
outside vertex or the other two cover D. Thus all three have m = 4
and all k active vertices outside have m = 5. Now

```text
12 + 5k ≤ M(V) ≤ 12 + t ≤ 15 + 3k.
```

This leaves just one outside vertex, joined to all three. The
resulting K₄ admits a three-vertex cover containing that vertex,
the final contradiction.

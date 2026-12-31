# Excluding eighteen vertices on the side with three runs

**Proposed bound.** In the [seven connected patterns](SEVEN-WALKS.md),
the side B has at least **nineteen vertices**. With the
[bound on A](ORDERS.md#cores-at-order-seventeen-on-a) this gives
at least **37 vertices** in these patterns. The [later exclusion
on A](PENDANTS.md) would give 38. We use the actual
walks and the minimum-order hypothesis throughout. The
[previous proof](RUNS16.md) treats smaller orders.

Suppose B has eighteen vertices, so it has 91 edges. Call a vertex
common if it belongs to all three runs, and an **absent** vertex a
member of {u,v} missing all three runs. Recall these facts.

* Each run contains at most four vertices. The first has three
  distinct vertices. At most one vertex is common.
* The vertices u,v are adjacent. Each is common or absent, so at
  least one is absent. Both their colors must appear on each run
  in every nine-coloring of B.
* For each vertex of the first walk we can make it adjacent to
  every other vertex of this walk in a biplanar augmentation of B.
  Contract the connected A onto that vertex in the first layer and
  delete A in the second layer. In particular this smaller graph
  has a nine-coloring. Choosing a noncommon vertex of the first
  run gives a coloring in which one of the first run's colors is
  absent from another run.
* The minimum degree in B is six and each absent vertex has degree
  at least eight by [the coloring argument](RUNS16.md#order-seventeen-with-the-walk-hypotheses).
  **At most two vertices can have degree six.** Apart from a
  possible common vertex, u,v and the third vertex of the second
  B triangle, each vertex gets at most two cross edges in layer
  one and none in layer two by the
  [walk counts](SEVEN-WALKS.md#internal-chromatic-numbers-and-degrees).
  Thus it has degree at least seven in B by minimum degree nine
  in the whole graph.

## The critical deletions

Fix **any** absent y, and write w for the other member of {u,v}.
For **every** noncommon nonneighbor x of y, the graph B − {y,x}
needs nine colors. Otherwise give both vertices a fresh ninth
color, missing a run that omits x. Choose an induced vertex-minimal
nine-chromatic J there. Its order j lies between eleven and sixteen.
Write R = V(B) − V(J), r = 18−j and let e count edges incident to R.
We can expose any chosen vertex of J as a singleton color by
eight-coloring its deletion.

Any s vertices of R require at least

```text
f(s) = 7s − s(s−1)/2 − min(2,s)
```

incident edges. Repeatedly remove vertices of R − {y} with at most
seven neighbors in J and the current set combined, until none remain
removable. Write K for the remaining set, k for its size and
W = V(J) ∪ K. Once W and y are colored, we can reinsert the removed
vertices in reverse order avoiding the color of y. Thus this color
must already occur on W in every run.

By the [retained-set argument](RUNS16.md#delete-two-vertices),
y has at least eight neighbors in W unless w is absent and outside
W, in which case seven suffice for the bound. Indeed keep the
special coloring above on W. At most two possible colors for y
occur on W in all three runs. If w is retained its own color is
unavailable to y, and if w is common and removed its place in the
first run cannot supply a color on W.

The edges within K and from K to J number at least
`g(k) = 8k − k(k−1)/2`. Count the edges from y to W separately.
The other r−k−1 vertices cost at least f(r−k−1) in addition,
increased by at least one if they include an absent w. Thus

```text
e ≥ g(k) + 8 + f(r−k−1).
```

Use the [critical edge bounds](RAINBOW18.md#critical-deletions).
The last column gives the lower bounds above in order from k = 2
through r−1. The fourth column bounds the number of neighbors of
y in J.

| j | r | Maximum e | Maximum e − f(r−1) | Bound at k = 1 | Bounds at k ≥ 2 |
| ---: | ---: | ---: | ---: | ---: | --- |
| 11 | 7 | 41 | 16 | 39 | 43, 45, 45, 44, 41 |
| 12 | 6 | 35 | 12 | 36 | 39, 40, 40, 38 |
| 13 | 5 | 30 | 10 | 32 | 34, 35, 34 |
| 14 | 4 | 26 | 10 | 27 | 29, 29 |
| 15 | 3 | 23 | 12 | 22 | 23 |
| 16 | 2 | 21 | 15 | 16 | — |

We prove that **every such deletion leaves J of order sixteen,
with at most 74 edges and triangle-free complement**. This is
conditional on x existing. We address its possible absence at the end.

## When y misses only a common vertex in J

Write N for neighborhoods restricted to J. In this section suppose
y has no noncommon nonneighbor in J. This always holds if K is
empty, since we could expose any such missed vertex as a singleton,
give y its color and reinsert the rest avoiding that color, missing
a run. In all cases y must miss at least one vertex of J by
nine-colorability of B. So y misses just the common vertex h,
and w is absent because it is adjacent to y. The fourth column
allows only j = 11,12,16.

At j = 16, y sees fifteen vertices of J and x has degree at least
six. By the table x has degree exactly six and J has 70 edges and
[triangle-free complement](TRIANGLE18.md#a-critical-graph-on-sixteen-vertices).
Expose h as a singleton, give y its color, and consider w, which
belongs to J. Its color is used at most twice in J and its
possible partner is not h. Color x avoiding this color. A run
misses it, impossible.

### The two small orders

At j = 11 or 12 we show that h is a hub, meaning a universal
vertex of J. For eleven, J is a six-clique joined to a pentagon.
For twelve, the five other outside vertices cost at least f(5) = 23,
so J has at most 91−11−23 = 57 edges.

At order twelve the complement of J has maximum degree three
and at least nine edges. If it contains a triangle, at most three
edges leave the triangle and at most three lie outside it, as in
the [small order calculation](GENERAL.md#cut-bounds). Equality
requires three outside edges, forming a star or a triangle since
two disjoint ones would save four colors with the original triangle.
The triangle case is impossible for the same reason. The three-leaf
star has its center saturated. No leaf can remain a leaf in the
whole complement by criticality, so the three outgoing edges from
the original triangle must meet the three different leaves. This
leaves five isolates. In the triangle-free case there are again
five isolates by the same small order calculation.

Thus at order twelve J has five hubs. If h is not one of them, y sees all five
and six vertices of the seven-vertex component of the complement.
These six contain an independent triple. For a triangle-free
component use the usual six-vertex argument. Three neighbors of
one vertex work, or among three nonneighbors two are nonadjacent
and work with that vertex. In the star case the three leaves work
if present. If one is missing use the other two and the vertex
of the triangle joined to the missing leaf. Together with y
and the five hubs this gives a forbidden nine-clique.
At order eleven the same conclusion follows since y cannot see
all six hubs and at least three vertices of the pentagon.

Use the singleton color of h on y. At order twelve the remaining
five vertices have at most 35−11 = 24 incident edges. At order
eleven the remaining six have at most 41−10 = 31. Denote these
remaining vertices by L and let s = |L|. With J and y retained,
peel L by the same rule of at most seven neighbors. A stuck set
of size i costs at least g(i) + f(s−i). For s = 5 the minimum
is 28, and for s = 6 the values are 31,35,37,37,36,33.
Only one stuck vertex z is possible and only for s = 6. In that
case the other five use exactly f(5) edges, all have degree
at most seven and z has eight neighbors in J ∪ {y}.

If w belongs to J, expose it as a singleton in J. Color the
possible z greedily, then reinsert the rest avoiding the color
of w. Only z could repeat this color on the runs and z is not
common. If w belongs to L, it has at most seven neighbors in
J ∪ {y} unless it is z. In either case expose a nonneighbor of w
in J other than h, give w that color and reinsert the others
avoiding it. There is no other stuck vertex by the degree bound
just proved. Omitting w from the removal sequence is valid as
its prescribed color is already being avoided. Again a run
misses this color.

## At least two vertices left after removal

The only possibilities are (j,k) = (11,6) and (15,2). In both,
W consists of everyone except y, and equality in the budget makes
y have degree eight, K a clique of size k, and every vertex of K
have exactly 9−k neighbors in J. Here x lies in K.

For any noncommon nonneighbor t of y in J, expose it and give y
its color. If some vertex in K sees t, then avoiding this color
leaves that vertex at least k choices, and every other vertex of K
at least k−1 choices. Color the former last to finish, impossible.
Thus all of K miss every such t.

If there are at least five missed vertices of J altogether, choose
one outside a run missing x. This vertex is noncommon. Give it a
singleton color, use that color on y and x, then color the k−1
others greedily while avoiding that color. This misses the selected
run. At j = 15 there are at least seven missed vertices, so only
j = 11 remains. If at most four are missed at j = 11, y has at
most one neighbor in K. Choose a noncommon missed vertex t in J,
possible since at least three are missed. A run missing t has size
at most four, so among the at least five nonneighbors of y in K
we can choose one outside that run. Use it instead of x in the
same construction, another contradiction.

## A single vertex z left at order eleven

Here the five vertices outside J,y,z need f(5) = 23 edges. Thus

```text
|N(y)| + |N(z)| + [yz is an edge] ≤ 18,       |N(z)| ≥ 8.
```

We may assume y misses a noncommon vertex of J. If z misses a
hub, use the hub's color for z and expose a noncommon vertex
missed by y other than this hub for y. If the only such vertex
is the missed hub itself, y sees at least nine vertices of J, so
z sees at most nine. Expose another nonneighbor of z for z and
use the hub color for y. In both cases reinsert the remaining
vertices avoiding the color of y to miss a run.

Otherwise z sees all six hubs and two vertices adjacent in the
complement pentagon. By the [pentagon pairings](RUNS16.md#one-vertex-left-at-order-eleven)
we can expose any vertex of J except possibly the middle of the
three missed pentagon vertices and still give z a different
color. Hence y must see all of J except possibly that middle
vertex and the common vertex. It must miss a hub since it sees
at least three pentagon vertices. Thus the common vertex h is
that hub, y misses exactly h and the middle vertex, and w is
absent.

If w belongs to J, it differs from the middle vertex by adjacency
to y. Expose w, give z a different color and use the color of h
for y. If w = z, expose any cycle vertex missed by z instead and
use that color at z, again giving y the color of h.
The other five vertices have at most 41−9−8 = 24
incident edges, so their degree sum is at most 34. At most one has
degree eight or more, since at most two have degree six. They can
be colored avoiding the chosen color of w by the same removal
argument with s = 5, whose lower bound is 28.

If w is among those five, its degree at least eight forces equality
in 34, so the five form a clique, the others have degree at most
seven and w sees only four vertices outside. Expose a vertex of J
other than h and the middle vertex missed by w. Give w that color,
z a different one and y the color of h. The four remaining vertices
can avoid the color of w greedily. Each construction misses a run.

## A single vertex z left at order fifteen

Here R consists of y,z and one removed vertex ℓ. The table forces
J to have 68 or 69 edges. Indeed e ≥ 22. By the
[order-fifteen structure](SPLIT-A.md#the-possible-graphs-after-two-isolates-are-removed)
the complement of J consists of two isolates and a triangle-free
graph H on thirteen vertices with at least 36 edges. Call the two
corresponding universal vertices of J hubs. In this case

```text
|N(z)| + |N(y)| + [yz is an edge] + d(ℓ) ≤ 23.
```

The middle two terms together are at least eight unless ℓ is w
and absent, in which case they are at least seven and ℓ has degree
at least eight. Thus z sees eight or nine vertices of J and y at
most nine. The vertex z sees both hubs. Otherwise expose one of
the at least six nonneighbors of y in J, avoiding both the
possible common vertex and the hub missed by z. Give y that
singleton color, z the missed hub's color, and color ℓ avoiding
the color of y. This misses a run.

### Eight neighbors in J

Suppose |N(z)| = 8. Every member of N(z) except possibly a common
vertex belongs to N(y). Otherwise expose such a nonneighbor of y
and give y its singleton color. Then z sees that color already,
so can avoid it. Again ℓ can avoid the color and a run misses it.

The six vertices of N(z) in H contain an H edge ab. Otherwise they
give a nine-clique with z and the hubs in B. We can use this pair
to reduce the number of colors seen by z to at most seven. By
[the matching lemma](CORE15.md#a-matching-lemma-after-removing-an-edges-endpoints),
H − {a,b} is factor-critical, or has an independent six I each of
whose vertices can be exposed by a matching of five edges. In
either case there are six vertices I in H − {a,b} with this
exposure property. Restoring ab, take the six pairs, the exposed
vertex and two hubs as the nine classes on J. Thus any member of
I missed by y can share its exposed color with y while z avoids
the color, since its neighbors a,b use just one color.
Color ℓ avoiding it as well. Hence I too is contained in N(y)
apart from the possible common vertex.

The union of I and N(z) has size at least ten, since I avoids
a,b and the hubs. Thus y sees at least nine vertices of J and
only the common vertex can account for the one missing incidence.
By the budget y sees exactly nine vertices in J and misses z.
The common vertex is in J, so z is noncommon. Also N(z) has
at most one member outside N(y). Thus at least five vertices
in J are missed by both
y and z. Choose one outside a run missing z, expose it, give y
and z its color, and let ℓ avoid that color. This is impossible.

### Nine neighbors in J

The only alternative at this order requires |N(z)| = 9, exactly
eight neighbors of y in W and degree six at ℓ. Thus ℓ is the
unique vertex of B of degree below eight. The graph J has 68
edges. We do not exclude this alternative in isolation. Instead
we will repeat the critical deletion for all choices of x.

## Eliminating all deletions of order fifteen

Suppose some choice of x left a critical J of order fifteen.
No vertex-minimal nine-chromatic graph in B can contain the
unique vertex ℓ of degree six. Thus for any noncommon nonneighbor
x′ of y other than ℓ, an order-sixteen critical graph is impossible.
We have already excluded all orders below fifteen, so the critical
graph must be exactly B − {y,ℓ,x′}, with 68 edges, and x′ plays
the role of z. In particular it sees both hubs of that graph.

Since y has at most nine neighbors in B, there are at least six
choices of x′. In the complement D of B − {y,ℓ}, every such
deletion D − x′ is triangle-free. Thus D itself is triangle-free,
since any specified triple avoids some choice of x′. The two hubs
of any one deletion remain universal in B − {y,ℓ}, so D has two
isolates. A vertex of degree at least seven in D gives an independent
seven among its neighbors and hence a forbidden independent nine
with these two isolates. Here and below an independent nine in a
complement gives a [forbidden biplanar nine-clique](GENERAL.md#cut-bounds).
Consequently D has at most 14·6/2 = 42 edges. But B − {y,ℓ}
has 68 + 9 = 77 edges and D has 120 − 77 = 43, a contradiction.

## The order-sixteen deletions

Now suppose y has at least one noncommon nonneighbor. Denote the
set of all these vertices by X. For **each** x in X the entire
deletion J = B − {y,x} is critical. In the only remaining peeling
case K = {x}, so d(x) ≥ 8. In particular d(y) ≤ 13, since the
degree sum is at most 91 − 70 = 21.

We first rule out d(x) = d(y) = 8. Every vertex in N(x) outside
N(y) would have to be common by the singleton argument used at
order fifteen. Thus their union would have at most nine vertices,
leaving at least seven vertices of J missed by both. Choose one
outside a run missing x and give x,y its singleton color.

It follows that J has at most 74 edges and therefore has
[triangle-free complement](TRIANGLE18.md#a-critical-graph-on-sixteen-vertices).
By the [disconnected-complement argument](RAINBOW18.md#a-large-degree-and-a-bipartition)
J has a hub. Each such hub must be adjacent to x in B. Otherwise
expose a nonneighbor of y in J other than that hub or the
common vertex, give y the exposed color and x the hub color.
This is possible since d(y) ≤ 13, leaving at least three
nonneighbors of y in J.

Write D for the complement of B − y. It has an isolate h from
any one of the deletions. Put M = D − h. This graph has sixteen
vertices and at least

```text
136 − (91 − d(y)) = 45 + d(y) ≥ 53
```

edges. It has no independent eight, since adjoining h would give
an independent nine. Also |X| ≥ 17 − d(y) − 1 ≥ 3. If D has a
triangle, it must contain every member of X. Then |X| = 3,
d(y) = 13 and there is just one triangle. Outside that triangle
every vertex of M has degree at most seven, since its neighbors
are independent. Inside it the degree is at most eight, since
dropping one of the other two triangle vertices from the
neighborhood leaves an independent set. This gives degree sum at
most 13·7 + 3·8 = 115, whereas 58 edges require 116.
Thus M is triangle-free.

### A bound on sixteen vertices

A triangle-free M of order sixteen without an independent eight
has **at most 53 edges**. It cannot be bipartite and has maximum
degree at most seven. A shortest odd cycle of length k is chordless,
and each outside vertex sees at most two cycle vertices. Indeed
three or more neighbors would have cyclic gaps of at least two,
one gap odd. That odd arc and the two edges to the outside vertex
give a shorter odd cycle since the other gaps total at least four.
For k ≥ 7 count the cycle, the contacts and the outside edges by
Mantel's bound to obtain

```text
k + 2(16−k) + ⌊(16−k)²/4⌋ ≤ 45.
```

For a shortest five-cycle, let U be the graph on the remaining
eleven vertices. If U has an odd cycle, the same calculation
inside U with length at least five gives at most 5 + 12 + 9 = 26
edges in U, so M has at most 5 + 22 + 26 = 53.
If U is bipartite, let s ≤ 5 be the size of its smaller part.
Count all edges incident to this part by the degree bound, and
the remaining contacts to the five-cycle from the other part.
We obtain at most 5 + 7s + 2(11−s) ≤ 52. This proves the bound.

### The final augmentation

The bound shows that d(y) = 8. This conclusion holds for every
absent vertex having a noncommon nonneighbor. In particular w
cannot be absent. Indeed w is adjacent to y, so if w lies in M
its degree in B is at least 17−7 = 10. If it is h its degree is
seventeen. A universal vertex cannot be absent as its color would
miss every run. An absent w thus would have exactly one nonneighbor,
the common vertex. But then w would be a leaf in D. This is
impossible since some deletion D − x with x in X avoids both w
and its sole neighbor, and a critical complement cannot have a
leaf.

Thus w is common. Also h sees y in B. If it did not, expose
the singleton color of h on B − y and give y that color. More
explicitly, take any nine-coloring of B and restrict it to B − y.
There h is universal, and assigning y its color would force h to
be common, contradicting that the common vertex w is adjacent
to y.

The nine nonneighbors of y are therefore all noncommon, all in M,
and constitute X. Write the first run as {w,a,b}. Any M edge
between vertices of X has to meet {a,b}. Indeed for such an
edge cd, expose d in the critical deletion B − {y,c} and assign
c,y the same singleton color. It must occur in the first run.
Hence X − {a,b} is independent in M, so both a and b belong to X
and the other seven form an independent set I.

For every vertex t of I nonadjacent to a in B, the same exposure
gives y,a,t a color occurring nowhere else. Since a is noncommon
and y absent, t must belong to a run missing a. Thus **every
missing adjacency from a to I can be added simultaneously** by
contracting A onto a in layer one. The seven vertices of I, h
and a now form a nine-clique in a biplanar graph, impossible.

Finally, if no absent vertex has a noncommon nonneighbor, each
must miss just the common vertex. It cannot see all others, and
by adjacency the other required vertex is then absent too. As in
[the order-seventeen proof](RUNS16.md#if-no-such-x-exists), give
the common vertex the color of the other required vertex on
deleting y. This gives eight colors there, contrary to the need
for nine. This completes the proposed exclusion at order eighteen.

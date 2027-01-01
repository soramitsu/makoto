# Coupling two dense nine-critical graphs of arbitrary order

**Proposed theorem.** Let a finite simple graph admit a partition of its
edges into two planar layers. Partition its vertices into two sets inducing
graphs A and B. Suppose that on each side

* the chromatic number is nine and deleting any one vertex lowers it to eight,
* the number of edges on the side is at least 6n − 16, where n is its order.

Then **the whole graph has chromatic number nine**. The two colorings may
both change. There is no bound on the size of an independent set or on the
number of vertices of either side.

This hand argument extends the [independence-number-two case](STRUCTURE.md)
and hence the [four concrete families](BEYOND.md). It needs no enumeration.
It concerns a particular partition of the whole vertex set. It leaves open
the existence of a ten-chromatic biplanar graph without such a partition.
We make no priority claim.

**Small orders.** In particular any two vertex-critical nine-chromatic
sides of order at most twelve satisfy the density condition automatically.
Thus the conclusion holds for all such pairs through twelve vertices
per side. This is a restriction on the two induced sides, with no claim
about all graphs through 24 vertices.

## Cut bounds

Each side has at least eleven vertices. A nine-chromatic graph of order nine
is complete. On ten vertices there cannot be two disjoint missing edges or
three pairwise nonadjacent vertices, since either would give eight colors.
Thus the missing edges are pairwise intersecting and form no triangle, so
they all have a common endpoint. This leaves a complete graph on nine
vertices. Both possibilities contradict the non-biplanarity of K₉ proved
by Battle, Harary and Kodama and by
[Tutte (1963), pp. 319–330](https://doi.org/10.4153/CMB-1963-026-x).

To check the small-order assertion, every vertex has internal degree
at least eight, since otherwise an eight-coloring of its deletion
extends greedily. On eleven vertices the complement has maximum
degree two. If it has a triangle, that triangle is a component and
there are no other edges, since a triple and a pair would save three
colors. Deleting one triangle vertex leaves ten vertices with only
one missing edge, contradicting criticality. Thus the complement is
triangle-free and [the structure calculation](STRUCTURE.md#structure-of-one-side)
gives the six-clique joined to a five-cycle, with 50 edges.

On twelve vertices the complement has maximum degree three. If it
has a triangle, the complement outside that triangle has no two
disjoint edges, since a triple and two pairs would save four colors.
Thus the outside edges form a star, a triangle or the empty set, with
at most three edges. At most three edges leave the triangle, giving at
most nine complement edges in total. In the triangle-free case the
same structure calculation gives five isolated vertices of the
complement, so its edges number at most ⌊7·3/2⌋ = 10. In either case
the side has at least 66 − 10 = 56 edges as required.

On a side with n vertices and m edges call 6n − 12 − m its **deficit**.
Write a and b for the two deficits. By the planar bound of 3n − 6 per
layer, they lie between zero and four. Let t be the number of edges
crossing the cut and d(v) the number at vertex v. Applying the bounds to
the whole graph, and to B with two distinct vertices x,y of A, gives

```text
t ≤ 12 + a + b ≤ 20,
d(x) + d(y) + [xy is an edge] ≤ 12 + b ≤ 16.
```

The bounds apply with the sides exchanged. A set S on one side **touches**
the vertices opposite it that have a neighbor in S. If S in A is connected
in both restricted layers, it touches at most 6 + b ≤ 10 vertices in B
and those vertices contain no K₈. Indeed contract S to a single vertex
in each layer, delete the rest of A and discard loops and repeated edges.
The resulting biplanar graph obeys the edge bound and contains no K₉.

## Matching colors and repairing a failed matching

Choose a partition into nine independent color classes on each side.
Call a class **active** if it has an edge to the other side. Two opposite
classes meet if a cross edge joins them. A perfect matching between the
partitions using pairs that do not meet gives the desired coloring.
By [Hall's theorem, as stated in West (2011)](https://doi.org/10.1016/j.ejc.2011.01.009),
failure requires r classes meeting every one of 10 − r opposite classes.
This costs r(10 − r) edges, so t ≤ 20 leaves only **1 by 9** and **2 by 8**
up to exchanging sides.

The **load** of a vertex set is the sum of d over it. Criticality lets us
make any nonempty independent set an entire class. Delete it, color the
remaining graph with eight colors and give the set the ninth color.

**Repair lemma.** Suppose a fixed partition of B has exactly eight active
classes, all of load below eight. Then we can choose a partition of A
that admits the matching.

Indeed the only possible failure is two classes of A each meeting all
eight active classes of B. Suppose this happens for every partition of A.
Each such class has load at least eight. No independent set in A can have
load from five to seven, since making it a class leaves at most fifteen
edges for the two required classes. None can have load at least thirteen,
since then at most seven edges remain.

Let h count the vertices of A of load at least eight. Two would be
nonadjacent by the two-vertex bound and would violate the independent-set
bound together. Thus h is zero or one. All other vertices have load at
most four. In an independent set of these other vertices of load at least
eight, some vertex has load four. Indeed the first partial sum exceeding
four must be at least eight. Every positive load in the set must now be
four, since adding one, two or three to four gives a forbidden load.

In every partition at least 2 − h of the two required classes avoid all
high-load vertices. Each of these classes uses at least two vertices of
load four. Make any vertex of load four a singleton. The remaining
vertices must still supply 2(2 − h) fours, while the total budget permits
at most (20 − 8h)/4 = 5 − 2h fours. Thus there are exactly 5 − 2h fours.
Whichever one we expose, all the others must pair up in the required
classes. Each pair must meet all eight active B classes with its eight
edges. Its two vertices must therefore meet complementary four-sets.

The graph on these fours joining vertices with complementary four-sets
is bipartite. For instance separate vertices according to whether they
meet the first active B class. It has an edge and cannot have a perfect
matching after deletion of every vertex, since deletions in opposite
parts cannot both leave equal parts. This proves the repair lemma.

In particular, if a 2 by 8 occurs and the side supplying the eight
classes has only eight active classes, we can always repair it. Those
eight each have load at least two, so none has load above 20 − 14 = 6.

**If each side has an untouched vertex**, make one such vertex a singleton
on each side. This precludes 1 by 9, and the repair lemma handles any
2 by 8.

## Splits in the planar layers

Call a side **split** if at least one of its restricted layers is
disconnected. In a split side one layer has a single isolate z and the
other vertices are connected in that layer. Indeed two isolates cost at
least six edges relative to the planar bound. Two components each of
order at least two cost at least five, by summing the planar bounds on
one component and its complement, using the one-edge bound at order two.

Write the layer with the isolate first. After removing z from the first
layer alone, the deficits of the two remaining plane graphs sum to at
most one. Each is connected and has no cut vertex. A cut vertex costs
at least two edges by summing planar bounds on two parts sharing just
that vertex, again allowing a single edge at order two. The face
boundaries in both graphs are therefore cycles. By Euler's formula the
sum over their faces of boundary length minus three is at most one.
Thus every face is triangular except possibly a single quadrilateral
across both layers. Also the side minus z is connected in both layers.

If B is split, a set in A connected in both layers touches at most
4 + b ≤ 8 vertices of B. Contract it to a terminal. Let the two deficits
of B be u and v, with the isolate in the first layer. Delete the isolate
from that layer. The terminal can have at most u remaining neighbors
there by the planar bound on |B| vertices, plus possibly the isolate
before deletion. In the second layer it has at most 3 + v neighbors.

## When every vertex of B is touched

By exchange this is the only case left. A must be split, since contracting
all of A would otherwise give |B| ≤ 10. Make its isolate z a singleton.

**If B is also split**, make its isolate a singleton too. Each class on
either side lies in a piece connected in both layers, either the isolate
or the remainder. It therefore touches at most eight opposite vertices,
and 1 by 9 is impossible. In a 2 by 8 the side supplying the two classes
has at most six active classes, since those two use at least sixteen
edges. Keep that partition fixed. One of those two classes touches eight
vertices containing no K₈ by contraction of its piece. Put two nonadjacent
ones in a single opposite class. This prevents the rectangle. There is
no third class of load eight on the fixed side, no class on that side
can meet nine classes, and the other side faces at most six active
classes.

**Suppose B is connected in both layers.** At most eight vertices of A
are touched by contraction of B. Let X and Z be the vertices of B
touched by A minus z and by z, respectively. Each has size at most ten
and contains no K₈. Contract A minus z while keeping z. The two vertices
are adjacent since a nine-critical graph has no isolated vertex.
Applying the planar bounds gives

```text
|X| + |Z| + 1 ≤ 12 + b ≤ 16.
```

The smaller set has at most seven vertices. Make a B vertex outside the
larger set a singleton. Neither X nor Z meets all nine B classes. This
prevents 1 by 9 in either direction. If B supplies the two classes in a
2 by 8, repair it using the A partition. If A supplies them, neither
can be the singleton z, since otherwise X and Z would both have size at
least eight.

Let C,D be those two classes in A minus z. We show that their total
load is at most sixteen. In each layer i draw the side A, deleting z
from the first layer only. B is connected in this layer and disjoint
from the drawn graph, so lies within a single face. The cross edges
from C and D to B must start at corners of that face. Let kᵢ count the
distinct corners used by these edges. The union of two independent
sets uses at most two corners of a triangle and at most four of a
quadrilateral. Thus k₁ + k₂ ≤ 6.

Let bᵢ be the layer deficit of B. The number of these cross edges in
layer i is at most **3 + bᵢ + kᵢ**. For zero corners this is immediate
and for one the planar bound gives even 3 + bᵢ. For kᵢ ≥ 2 keep only
B, the kᵢ corners and these cross edges. In the empty disc on the other
side of the face boundary, add 2kᵢ − 3 edges among the corners. For
two corners add their edge. For three or more draw a polygon in boundary
order and triangulate it in the disc. There were no retained edges
between corners. The resulting simple planar graph has |B| + kᵢ
vertices and already contains the 3|B| − 6 − bᵢ edges of B. Subtracting
these and the added edges from its planar bound gives the assertion.
This argument needs no connectivity of the cross edges.

Summing gives load at most 6 + b + k₁ + k₂ ≤ 16. Hence C and D both
have load eight, and every other class has load at most four. One of
them touches eight B vertices in X. As X contains no K₈, place a
nonadjacent pair among these eight together in B. Now this class meets
at most seven B classes, so 2 by 8 is impossible and no A class has
load nine. B faces at most six active A classes. This completes the
matching and the proof.

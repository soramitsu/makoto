# A small critical graph bound at order fourteen

**Proposed lemma.** A vertex-minimal nine-chromatic biplanar graph
J on fourteen vertices has at least 65 edges. Together with the
[bounds through thirteen](SEVEN-WALKS.md#small-critical-graphs)
this is useful in the [separate-edge argument](SEPARATE.md).

Let D be the complement. Each vertex of J has degree at least eight,
so D has maximum degree at most five. Coloring J is equivalent to
partitioning D into cliques. A disjoint collection of cliques saving
a total of six colors is impossible. A clique of size k saves k−1
against using singleton classes everywhere.

If D is triangle-free, the [structure argument](STRUCTURE.md#structure-of-one-side)
gives three isolated vertices and a component of order eleven with
at most 5²+1 = 26 edges. We show that even with triangles, 27 edges
in D are impossible. Suppose there are at least 27.

## Two disjoint triangles

Let T and T′ be disjoint triangles in D. Their removal leaves eight
vertices with neither a triangle nor two disjoint edges, since the
triangles already save four. All remaining edges form a star.
Write z for the center, r for the number of leaves and U for the
other seven vertices. At most 24 edges touch the two triangles,
since each triangle contributes three internal edges and has at
most nine outgoing. Thus 3 ≤ r ≤ 5.

Every vertex of either triangle has a neighbor in U. To see this,
among the eighteen available outward incidences at the triangles,
the number wasted by degrees below five plus the number of edges
between triangles is at most r−3. This follows by counting the six
triangle edges plus those outward incidences, counting a joining
edge only once, and adding r. Thus for r = 3 or 4, a given triangle
vertex loses at most one incidence to a shortfall or the other
triangle, and at most one to z. For r = 5, z is saturated, and at
most two incidences are lost. For r = 3 each vertex actually has at
least two neighbors in U.

Use seven classes for U and an eighth for T. Put z in the class
of one of its leaves. For r = 3 any leaf works. For r = 4 or 5,
avoid the at most three leaves that are the only U neighbor of
some member of T′. Each vertex of T′ can now join a class of an
adjacent vertex in U away from z. Several may use the same class
because T′ is a clique in D. This gives eight classes, impossible.

## Only one disjoint triangle at a time

Remove a triangle T. The graph L left on eleven vertices is triangle-free
with matching number at most three. It has at least 27−12 = 15 edges.

If L is bipartite it has a vertex cover of size at most three by
König's theorem. For a direct argument, take a part of size p ≥ 4
and add p−4 new vertices adjacent to that entire part. A matching
covering the part would need four old edges. By Hall's theorem some
nonempty subset has at least p−3 more vertices than its old neighbor
set. Those old neighbors together with the rest of the part give
the cover. A smaller part itself works.

All three cover vertices have degree five, are independent and have
no neighbors in T. Otherwise L has fewer than fifteen edges or D
exceeds the degree bound. All triangle vertices have three neighbors
each among the remaining eight vertices U. We seek distinct
representatives in U for the three cover vertices and three triangle
vertices. Every nonempty subset of size at most three has at least three
neighbors. A subset of size four or five includes a cover vertex
and has at least five. If all six have at least six neighbors in
total, Hall gives a matching of size six, impossible.

Otherwise the three cover vertices have the same five neighbors,
and the triangle vertices use only these five. Two of their
three-element lists intersect. Put those two vertices of T together
with a common neighbor in one class and pair the third with another
neighbor. Match the cover vertices to the three remaining neighbors.
These classes save six colors, also impossible.

## A nonbipartite remainder

Take a shortest odd cycle of L. It is chordless and has length five
or seven by the matching bound. For length seven there is no other
edge. A disjoint edge would give a fourth match, and an edge leaving
the cycle could be used with a perfect matching on the remaining
six cycle vertices.

For length five, the six outside vertices induce a star or have no
edges. Indeed L is triangle-free and two disjoint outside edges
would give a matching of four. If there is an outside edge, only
its endpoints can touch the cycle. Otherwise take the outside edge,
the contact from a third vertex, and two more cycle edges. Each
endpoint has at most two contacts by triangle-freeness. This gives
at most 5+5+4 = 14 edges.

With no outside edge, there must be at least ten contacts to reach
fifteen. Each cycle vertex has at most three outside neighbors.
The five sums of outside degrees on cyclic triples of consecutive
vertices total at least thirty. If a sum reaches seven, its three
vertices have distinct representatives outside. Each has a neighbor,
at most one has just one neighbor, and the union has size at least
three. If no sum reaches seven then all are six. Subtracting successive
sums forces all five degrees to equal two. Again any consecutive
triple has distinct representatives, since an outside vertex touches
at most two cycle vertices. In both cases the other two cycle vertices
are adjacent, giving a fourth match.

This exhausts the cases. Hence J has at least 91−26 = 65 edges.

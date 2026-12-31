# Three disjoint triangles on thirteen vertices

**Lemma.** Suppose a simple graph H on thirteen vertices has at least
34 edges and maximum degree at most six. If H contains three disjoint
triangles, its vertices can be partitioned into at most six cliques.

For the [sixteen-vertex side B](FIFTEEN.md#restrictions-at-order-sixteen),
this applies when the fifteen-vertex nine-chromatic core J has 70
or 71 edges and its complement has at least two isolates. Delete two
isolates from the complement to form H. Its maximum degree is at
most six by criticality of J. Six cliques in a partition of H, plus
the two singletons, would give an eight-coloring of J. The lemma
therefore excludes three disjoint triangles in this complement.
It strengthens the [earlier triangle argument](SPLIT-A.md#three-disjoint-triangles)
at a lower edge count. No enumeration is needed.

## Counting edges between triangles

Fix three disjoint triangles. The remaining four vertices I must be
independent, since otherwise the triangles, one more pair and two
singletons suffice. Start four classes with one vertex of I in each.
Call a triangle vertex active if it has a neighbor in I. Its **list**
consists of those neighbors. Vertices of the same triangle may join
the same class when they have a common neighbor in I. If any triangle
is entirely active we can assign all three vertices this way and keep
the other two triangles as separate classes. Henceforth every triangle
has at least one inactive vertex.

Let a count the active vertices and u the edges to I. There are at
least fourteen such edges, since the degree sum on the nine triangle
vertices is at most 54 and the full degree sum is at least 68.
Thus 4 ≤ a ≤ 6. Write M = 4a − u for the total number of missing
list entries. In particular M ≤ 4a − 14.

Count only edges **between different triangles** in the following
three numbers. Let r count edges between two inactive vertices,
b those with one active end, and c those with two active ends.
Every triangle vertex already has two edges within its triangle,
so the active vertices have at most M further incidences after
counting their lists. Put s = M − b − 2c ≥ 0. This is the sum
of degree shortfalls from six over the active vertices.
Counting all edges gives

```text
34 ≤ 9 + u + r + b + c = 9 + 4a + r − c − s.
Thus r ≥ 25 − 4a + c + s.
```

If a = 4 the five inactive vertices are distributed as 3,1,1 or
2,2,1 among the triangles. At most eight edges between inactive
vertices go between triangles. The bound r ≥ 9 is impossible.

## Four inactive vertices

Suppose a = 5. The inactive vertices are distributed as 2,1,1.
Since r ≥ 5 all five possible edges between triangles are present.
The four inactive vertices form a clique. Take it as a fifth class.
The active vertices are a single vertex w and two pairs, one pair
in each of the other two triangles.

If w has at least three list entries, keep one active pair in a
sixth class. Assign the other pair first to any of its listed
classes in I. This occupies at most two, so w can take another.

If w has at most two entries, the four paired vertices together
miss at most four entries since M ≤ 6. Split I into two labeled
pairs and give one pair of classes to each of the two triangles.
There are six such splits. An active vertex with list length
1,2,3,4 rules out respectively 3,1,0,0 splits, by counting pairs
disjoint from its list. These costs are at most the corresponding
numbers 3,2,1,0 of missing entries. At most four splits are ruled
out, so both pairs of vertices can be assigned. Use the sixth
class for w.

## Three inactive vertices

It remains that a = 6. Now M ≤ 10, each triangle has one inactive
vertex, and 1 ≤ r ≤ 3 with c + s ≤ r−1. Call an active vertex
**restricted** if it has just one list entry. There are at most
three restricted vertices since each costs three missing entries.

Two facts control their placement.

1. Each restricted vertex has at most two edges to inactive vertices
   of other triangles. It needs three incidences beyond its own
   triangle and its one list entry to reach degree six. Thus it
   either contributes at least one to s or uses an edge counted
   by c. A single such edge can serve two restricted vertices only
   if they lie in different triangles.
2. For each edge counted by r, consider the four active vertices
   in its two triangles. If they admit a split of I as above, we
   can pair the inactive ends and keep the third triangle as a
   class, finishing the partition. Hence assume all six splits fail.
   There must be a restricted vertex among the four, since otherwise
   at most four splits fail. If there is just one, all three others
   must have list length two, to rule out six splits in total.
   This would use nine missing entries among these four alone,
   leaving at most one for the third triangle.

For r = 1 there is no capacity in c + s for even one restricted
vertex, contradicting these facts.

For r = 2 the two edges form a path on the three inactive vertices.
If one edge has exactly one restricted vertex in its two triangles,
that vertex must lie in the central triangle, since no further
restricted vertex is possible. But then the second edge also has
exactly one and requires two length-two lists in the third triangle,
where at most one entry in total can be missing. Thus both edges
require at least two restricted vertices each. Since c + s ≤ 1
there can be at most two restricted vertices, both served by a
single edge counted by c. Both would have to lie in the central
triangle, impossible for such an edge.

For r = 3 the inactive vertices form a clique. If one of the three
edges had just one restricted vertex in its two triangles, no other
restricted vertex could occur, so the two triangles avoiding that
vertex would have none. Thus each pair of triangles has at least
two restricted vertices. There are at most three altogether, so
each triangle has exactly one. These three cost nine missing entries,
leaving the three other active vertices with at most one omission
in total.

Since c + s ≤ 2, two of the three restricted vertices must be
joined by an edge counted by c. Use this pair as one class and
the inactive triangle as another. The last restricted vertex can
join its sole listed class in I. The three other active vertices
can be assigned to the three remaining classes of I, since at most
one of the nine possible incidences is missing. This completes
the partition and the proof.

# When deleting one triangle leaves no triangle

Consider a graph G on thirteen vertices with at least 34 edges,
maximum degree at most six and no independent seven. Suppose it
contains a triangle T whose deletion leaves a triangle-free graph M.
Here is a proposed finite proof that G can be partitioned into at
most six cliques. This would be impossible for the complement of
a nine-chromatic J with two isolated vertices of the complement
removed.

## A cover of four vertices

M has ten vertices and at least 19 edges since T accounts for at
most 3 + 3·4 = 15. If M has a perfect matching, use the five pairs
and T. Otherwise by the [Berge–Tutte formula](STRUCTURE.md#structure-of-one-side)
there is a set of s vertices whose removal leaves at least s+2
odd components. Hence 0 ≤ s ≤ 4.

* For s = 1,2 there are at most 18 edges in M. Allow six for each
  removed vertex, then apply Mantel's bound ⌊k²/4⌋ to each component
  of order k. The sum is maximized by giving one vertex to each
  required component and putting all extra vertices into one of
  them, by the nondecreasing increments of the bound.
* For s = 3 or 4, the seven or six remaining vertices have a cover
  of at most one or zero respectively. In the first case, there
  are at least five odd components, leaving room for at most one
  nonsingleton component on at most three vertices. This component
  is triangle-free.
* For s = 0 the only possible component sizes are 9 and 1 since a
  largest part of size at most eight gives at most 16 + 1 edges.
  A triangle-free graph on nine vertices with at least 19 edges
  must be bipartite. A shortest odd cycle of length five, seven or
  nine would be chordless and each outside vertex could hit at most
  half the cycle rounded down. Including outside edges by Mantel's
  bound gives at most 5 + 4·2 + 4 = 17, 7 + 2·3 + 1 = 14 or 9.
  Use the smaller part as a cover.

Thus M has a vertex cover S of size four, enlarging if needed.
The other six vertices I are independent. Edges in S cannot contain
two disjoint pairs. Such pairs allow at most twelve edges from I to S
by triangle-freeness and at most four within S. With no triangle,
the edges in S therefore form a star with r = 0,1,2,3 edges.

## Enumeration and checks

The [Makoto calculation](triangles1/main.mkt) labels I first, then
S with the center first. The six neighborhoods into S are sorted
as four-bit masks, allowing repetitions. They cannot contain an
edge in S. Reject degree above six or a branch that cannot reach 19
edges. Each vertex of T must see I, since otherwise there is an
independent seven. Try all three neighborhoods in M, sorted as
ten-bit masks with repeats, with at most four entries each, checking
the remaining degree limits and at least 34 edges. Extra triangles
elsewhere in G are allowed. Sorting only permutes vertices within
I or within T.

First reserve two members of I. Match all four vertices of S into
the other four. Verify the four distinct adjacencies and the two
unused slots for each cached matching. If each vertex of T touches
one of these two slots, put it there. They can share since T is a
clique. The fast check intersects three bit sets of possible reserved
pairs, one per triangle vertex.

Otherwise assign the four members of S individually to the six
cliques anchored on I, checking adjacency to every previous member.
For each of the three vertices of T, require a clique that it sees
in full. The verifier reconstructs the six cliques, checks disjointness,
coverage and all internal pairs in M, then checks the three remaining
vertices against their options. Tests include a missing contact, an
assignment that requires a shared clique and an invalid duplicate.

| r | Rows for M | Attachments | Required second check | No cover found |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 530 | 77,297,439 | 179,360 | 0 |
| 1 | 5 | 119,960 | 0 | 0 |
| 2 | 1 | 7,770 | 0 | 0 |
| 3 | 1 | 6,230 | 0 | 0 |

These are counts with the stated symmetries removed. The same graph
can occur more than once. Compare [the output](triangles1/expected.txt)
with a fresh run of `sh examples/learn-prizes/check.sh earth-moon`
from the repository root with a self-hosted seed. The last column
must be zero. This calculation concerns the stated triangle deletion
only.

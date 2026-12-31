# A reduction at order eighteen

Assume B is biplanar, has chromatic number nine, minimum degree at
least eight and 92 edges on eighteen vertices. Let S be a nine-set
receiving all nine colors in every nine-coloring. This is what the
[separate-edge case](SEPARATE.md) requires at the first size left
by the [seventeen-vertex exclusion](RAINBOW17.md).

**Proposed reduction.** The minimum degree is exactly nine. Every
nonedge pq in S leaves an induced vertex-minimal nine-chromatic
graph on deletion. The nonedges within S form a bipartite graph,
and the endpoints of each nonedge have degree sum at most 22 in B.
A vertex of degree at least sixteen is required. The [next argument](TRIANGLE18.md)
uses the critical deletions to exclude the remaining case.

## The price of eight forced colors

First consider a biplanar A on seventeen vertices with minimum
degree seven or more, at most 84 edges and eight specified vertices
taking distinct colors in every nine-coloring. Suppose A admits
such a coloring. We show that the eight-set must be a clique.
Suppose instead that p,q in the set are nonadjacent.

Then A − {p,q} needs nine colors or both could take a fresh color.
Take a vertex-minimal induced nine-chromatic J there, and write R
for the r remaining vertices, including p and q. Let e count edges
incident to R. Use the bounds from [the order argument](ORDERS.md).

* At orders 12, 13 and 14 of J, r is 5, 4 or 3, and e is at most
  28, 23 or 19. Each vertex in R has at most six J neighbors by
  reserving 7(r−1) − (r−1)(r−2)/2 edges for the rest. The degree
  sum on R is at most 37, 28 or 21, so at most one degree exceeds
  eight. The J neighborhoods of p and q have total size at most
  10, 10 or 12 by reserving edges for r−2 vertices. Expose a vertex
  missed by both as a singleton in J, by eight-coloring its deletion.
  Give p and q its color, then color the possible high-degree vertex
  first and finish greedily.
* At order fifteen use [the matching argument](CORE15.md). Only
  the upper bound of 85 edges on A is used there.
* At order eleven use the coloring part of the
  [eleven-vertex argument](CORE11.md#the-six-vertices-outside-j).
  Here e ≤ 34. If no member of R sees eight vertices of J, the
  removal argument there extends any J coloring with either a
  single prescription on R or the same color on p and q. Thus
  p,q cover J between them and see the at least two members of
  the eight-set in J. This costs at least 13 edges, but reserving
  28 − 6 for the other four leaves at most 12.

  If t in R has k ≥ 8 neighbors in J, set H = J + t and L = R − {t}.
  Then k ≤ 9 and at most 34 − k edges touch L. The
  [extension and singleton observations](CORE11.md#a-vertex-with-many-neighbors-in-j)
  hold with this smaller budget. In particular any coloring of H
  extends after a compatible prescription on one member of L or
  a common color at two nonadjacent ones. If p,q both lie in L they
  see at most 34 − k − 18 ≤ 8 vertices of H in total, and can share
  a missing color. Otherwise take t = q. All J colorings extend
  to H, and t can take the singleton color of any one of its 11 − k
  nonneighbors in J. Both p,t must see all the specified vertices
  of J, and p sees every nonneighbor of t in J. Thus p needs at
  least 2 + 11 − k neighbors in H but can have at most 34 − k − 22.

These are all possible orders of J. The eight-set must therefore
be a clique. This auxiliary result needs neither contacts to a second
side nor any drawing augmentation.

## Deleting a vertex of degree eight

Suppose p in B has degree eight. If p belongs to S, every coloring
of B − p gives eight distinct colors on N(p), since two available
colors for p would let it spoil the rainbow. The auxiliary result
forces N(p) to be a clique, impossible by the
[biplanar K₉ bound](GENERAL.md#cut-bounds). If p is outside S,
every coloring of B − p extends, so every eight-subset of S is a
clique, again impossible. Here B − p has 84 edges, minimum degree
at least seven and admits nine colors. Thus B has minimum degree
at least nine.

## Critical deletions

Take any nonedge pq inside S. Again choose an induced vertex-minimal
nine-chromatic J in B − {p,q}. For its lower edge bounds one can
use Gallai's theorem as stated in [Kostochka and Yancey, Theorem 1](https://kostochk.web.illinois.edu/docs/2016/cca14-y.pdf#page=2).
An edge-minimal nine-chromatic subgraph of J must use all its vertices
by vertex-minimality. For j = |J| between eleven and sixteen the
bound is (8j + (j−9)(18−j))/2 − 1. Write r = 18 − j. The remaining
vertices cost at least 9r − r(r−1)/2 + 1 edges by the degree bound
and the missing edge pq.

| j | Minimum edges of J | Additional cost | Total at least |
| ---: | ---: | ---: | ---: |
| 11 | 50 | 43 | 93 |
| 12 | 56 | 40 | 96 |
| 13 | 61 | 36 | 97 |
| 14 | 65 | 31 | 96 |
| 15 | 68 | 25 | 93 |
| 16 | 70 | 18 | 88 |

Thus J = B − {p,q}, with 70 to 74 edges. Its vertices must be
covered by the neighborhoods of p and q. Otherwise expose a missed
singleton and give them both its color. As d(p) + d(q) ≤ 22, they
have at most six common neighbors. In particular one of the seven
other members of S misses one endpoint, so there is always a second
deletion. No vertex can have degree nine in B and be adjacent to
both endpoints, since J has minimum degree eight.

## A large degree and a bipartition

The complement of J is disconnected by [Gallai's theorem on critical
graphs, Theorem 3.30](https://kostochk.web.illinois.edu/math581/581Lec22-F23.pdf#page=13).
Apply it to the edge-minimal spanning subgraph just used. Restoring
edges to J only deletes edges from its complement. In a clique
partition of the complement we save seven classes over singletons.
As in the [component argument](SPLIT-A.md#isolated-vertices), each
component with edges saves at least two classes and has maximum
degree at most its saving. With two such components or more,
all degrees would be at most five and there would be at most
forty edges. But the complement has at least 120 − 74 = 46 edges.
Hence there is an isolate.

This vertex has degree fifteen in J and by coverage at least
sixteen in B. There is a degree-nine vertex b in B, since otherwise
the degree sum would be at least 16 + 17·10 = 186 > 184. For every
nonedge pq in S avoiding b, the vertex b is adjacent to exactly
one endpoint by coverage and the degree condition on J. Thus
partition S into its neighbors and nonneighbors of b, placing b
itself on the neighbors' side if it belongs to S. Every missing
edge crosses this partition, including any at b.

Consequently both forced sets in the [four patterns](SEPARATE.md)
must admit these bipartitions for the same degree-nine vertices.
The [exclusion at order eighteen](TRIANGLE18.md) uses these
deletions together with others outside the forced set.

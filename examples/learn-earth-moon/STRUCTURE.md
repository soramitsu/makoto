# Coupling dense nine-critical graphs with no independent triple

**Proposed theorem.** Let a finite simple biplanar graph have its vertices
partitioned into two sets inducing graphs A and B. Biplanar means that
the edges can be partitioned between two planar layers on the same
vertices. Assume each side

* has chromatic number nine, dropping to eight on deletion of any vertex,
* has no independent set of size three, and
* has deficit at most four.

The deficit of a side of order n and size m is 6n − 12 − m.
Then **the whole graph has chromatic number nine**, with no further
condition on which edges cross the cut. The coloring on each side may
change.

This gives a hand argument for the [four examples](BEYOND.md) and
allows other sides satisfying the hypotheses. The [Makoto checks](src/coupled.mkt)
on the four examples are independent of the proof below. We make no
priority claim. The hypotheses exclude many potential constructions for
the Earth–Moon problem, including a third group of vertices outside the
two induced graphs.

## Structure of one side

Write G for a side and n for its order. Call its universal vertices
**hubs**. In every optimal coloring the classes are singletons or pairs.
Any specified vertex can be a singleton, by coloring its deletion with
eight colors. Any specified nonadjacent pair can also form a class.
Make one endpoint a singleton and move the other to it. The old class
of the moved endpoint cannot become empty since eight colors do not suffice.

We show that **11 ≤ n ≤ 17 and G has exactly 17 − n hubs**. This part
uses biplanarity, criticality and the absence of independent triples,
without a deficit restriction.

The complement H is triangle-free. A matching of size r in H gives
n − r classes in G and conversely, so a maximum matching has n − 9
edges. Every vertex is missed by some maximum matching. In particular
n − 1 ≤ 16 by considering the eight classes after a deletion.

By the [Berge–Tutte formula, Theorem 4 in West (2011)](https://doi.org/10.1016/j.ejc.2011.01.009),
the number of vertices missed by a maximum matching is the maximum
of `odd(H − S) − |S|` over subsets S, where odd counts components
of odd order. A maximizing S must be empty. Indeed each odd component
needs an edge to S to be fully matched. Leaving any vertex of S unmatched
would force at least `odd(H − S) − |S| + 1` misses in those components
alone, contradicting that this vertex can be missed by a maximum matching.
Consequently each maximum matching covers every even component
perfectly and misses exactly one
vertex in each odd component. There can be no even component. Every
component is factor-critical, meaning that deleting any one vertex from
it leaves a perfect matching.

A nontrivial component is nonbipartite, since deleting a vertex from
the smaller part of a connected bipartite graph of odd order leaves
unequal parts. Thus such a component has order 2k + 1 with k ≥ 2.
It has **at most k² + 1 edges**. To see this, take a shortest odd cycle
of length 2ℓ + 1, where ℓ ≥ 2. A chord would give a shorter odd cycle.
Each outside vertex has at most ℓ neighbors on the cycle since no two
can be consecutive. The 2(k − ℓ) outside vertices span at most (k − ℓ)²
edges. Indeed in a triangle-free graph of order r each edge has endpoint
degree sum at most r. Summing gives a sum of squared degrees at most
r times the edge count, and Cauchy–Schwarz gives at most r²/4 edges
when r is positive. The empty graph satisfies the bound as well. Thus

```text
edges ≤ 2ℓ + 1 + 2ℓ(k − ℓ) + (k − ℓ)²
      = k² + 2 − (ℓ − 1)² ≤ k² + 1.
```

For the planar edge bounds, connect the components in a plane drawing
if needed. With n vertices, m edges and f faces, n − m + f = 2.
Indeed deleting an edge of a cycle merges two faces and preserves the
quantity until a tree remains. For n ≥ 3 in a simple connected graph
each face uses at least three edge sides. Hence 3f ≤ 2m, giving at
most 3n − 6 edges in the original graph. Applied to both layers,
this gives a lower bound on the number of complement edges.
H has at least n(n − 1)/2 − (6n − 12) edges. Its nontrivial components
have parameters k summing to n − 9. If there are at least two, n ≥ 13,
and their edge bounds sum to at most 5 + (n − 11)² + 1. Indeed merging
two parameters increases the sum of the bounds, and with two left the
largest sum occurs with the smaller parameter equal to two.

| n | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|
| Maximum with at least two nontrivial components | 10 | 15 | 22 | 31 | 42 |
| Minimum by biplanarity | 12 | 19 | 27 | 36 | 46 |

There must be at least one nontrivial component. Otherwise G is K₉,
which is not biplanar by the result of Battle, Harary and Kodama,
also proved by [Tutte (1963), pp. 319–330](https://doi.org/10.4153/CMB-1963-026-x).
So there is exactly one, of order 2(n − 9) + 1 ≥ 5. The other 17 − n
vertices are isolated in H, proving the assertion. If n = 11 the
component is a chordless five-cycle, whose complement is also a
five-cycle. Thus the side is K₆ joined to a five-cycle, with 50 edges
and deficit four. We call this the **pentagon case**.

## Geometry of the cut

Fix any planar decomposition. Write a and b for the deficits of A and B,
t for the number of cross edges, and d(x) for the number at x. Both
deficits are nonnegative and at most four. Applying the two planar edge
bounds to the whole graph and to B with one or two vertices of A gives

```text
t ≤ 12 + a + b ≤ 20,
d(x) ≤ 6 + b,
d(x) + d(y) + [xy is an edge] ≤ 12 + b ≤ 16.
```

The same applies on exchanging sides. A set in A **touches** the vertices
in B incident to its cross edges. If it is connected within each
restricted layer, contract it separately in the two layers, keeping
only B and the resulting vertex and discarding loops and duplicate edges.
Its contact set has size at most 6 + b and contains no K₈. Otherwise the
contractions would give a biplanar K₉.

Call a side **split** if a layer restricted to it is disconnected.
In a layer on n ≥ 11 vertices, two components of order at least two
cost at least five edges relative to 3n − 6, by separating one such
component from the rest and using the one-edge bound at order two.
One isolate costs at least three, two at least six. Thus a split side
has one isolated vertex z in one layer and its remaining vertices are
connected there. The other layer has deficit at most one from its
planar bound and remains connected on deleting z. Indeed a cut vertex
costs at least two edges by summing the planar bounds on two parts
meeting in that vertex, again using the one-edge bound at order two.
So both {z} and the remainder are connected in each layer.

If B is split, a set connected in both layers of A touches at most
**4 + b ≤ 8** vertices of B. Let the two layer deficits on B be u and v,
with u + v = b and the isolate in the first layer. After contraction,
delete the isolate from that layer. The new vertex has at most u
neighbors left there by the planar bound on |B| vertices, plus at most
the isolate before deletion. In the other layer it has at most 3 + v
neighbors. These bounds add to 4 + b.

## Matching the colors

Choose a partition into nine classes on each side. A class **meets**
an opposite class if there is a cross edge between them. Match the
classes across the cut using pairs that do not meet. A perfect matching
gives a coloring. By [Hall's theorem, as stated in West (2011)](https://doi.org/10.1016/j.ejc.2011.01.009),
failure yields r classes with at most r − 1 allowed partners in total.
Those r classes meet every one of at least 10 − r opposite classes.
This rectangle costs at least r(10 − r) edges. Since t ≤ 20, up to
exchanging sides only **1 by 9** and **2 by 8** are possible.

Call a class **heavy** if the sum of d on it is at least eight.
If nine or more vertices on a side are touched, no partition there has
two heavy classes. They would use at least sixteen edges on at most
four vertices, leaving at least five other touched vertices.

We can also choose a partition with at most one heavy class on a side
with fewer touched vertices, subject to one exception.

* If two vertices have d ≥ 8 they are nonadjacent by the two-vertex
  bound. Make them a pair, leaving at most four edges elsewhere.
* If exactly one vertex has d ≥ 8, the others have total at most twelve.
  Among these others make a largest-degree vertex a singleton. For a
  second heavy class the next two largest degrees must sum to at least
  eight. Hence the three largest among the others are all four and the
  rest zero. Two of those three are adjacent. Make the third a singleton
  instead, preventing a second heavy class.
* If every d is below eight, make a largest-degree vertex a singleton.
  Two heavy pairs would need sixteen edges elsewhere, forcing the largest
  degree to be at most four. This requires t = 20 and exactly five
  vertices with degree four. Call their set S. If every partition has
  two heavy classes, making any s in S a singleton forces the other
  four members of S to pair among themselves. So the complement on S
  is factor-critical and triangle-free. Every component must be odd
  and factor-critical, since any vertex deletion leaves a perfect
  matching. The only possibility on five vertices is a five-cycle,
  by the odd-cycle argument above. We call the profile **exceptional**
  only when every partition forces two heavy classes.

## When each side has an untouched vertex

Choose on each side a partition with an untouched class and at most
one heavy class. With at most eight touched vertices every partition
has an untouched class. With more, make an untouched vertex a singleton
and use the observation on nine touched vertices. These choices prevent
both rectangles unless the exceptional profile intervenes.

If both sides have the exception, expose a vertex of positive cross
degree as a singleton on each. Only three classes on each side then
have any contacts. If just A has it, fix B's partition as above. No A class
can meet nine opposite classes. A failure requires the two cycle pairs
to meet all eight touched B classes, so we may assume exactly eight are
touched. For every A partition to fail, every nonadjacent pair of cycle
vertices must together meet those eight classes, since each such pair
occurs in some partition. Their sets of contacts among the eight classes
must then be complementary four-sets. The nonadjacencies form a five-cycle,
on which alternating complements cannot return to the starting set.

## When a whole side is touched

Exchange sides so that every vertex of B is touched. A must be split,
since otherwise contraction touches at most 6 + b ≤ 10 < |B|.
If A has at least nine touched vertices then B must also be split,
by the bound 4 + a for contacts into a split side. Make both isolates
singletons. Every class is contained in one of the two connected pieces
on its side, so meets at most eight opposite classes. Neither side has
two heavy classes, completing this case.

Now at most eight vertices of A are touched. No class of B can meet all
nine A classes, and B has no two heavy classes. Make A's isolate z a
singleton. Let X and Z be the contact sets in B of A minus z and of z,
respectively. They cover B, have size at most 6 + b, and contain no K₈.

**First choose a B partition in which both X and Z miss a class.**
Contract A minus z to one vertex in each layer, this time retaining z.
There is an edge between the two resulting vertices since z is not an
isolate of A itself. The bound for adding two vertices to B gives
|X| + |Z| + 1 ≤ 12 + b ≤ 16. Hence at least one set has size at most
seven, and the other at most ten by the single-vertex bound. Make a
vertex outside the latter set a singleton.

This rules out 1 by 9. A 2 by 8 involving z would force X and Z to
meet the same eight classes and both miss the ninth, contradicting
their union. It remains to handle **two heavy classes in A minus z**.
There are at most two for this A partition. Their presence implies
1 ≤ d(z) ≤ 4 since z must touch every vertex outside X. Also for every
v other than z at least one of these two heavy classes avoids v, so
d(z) + d(v) ≤ t − 8 ≤ 12.

**Order at least thirteen on B.** Rechoose A's partition to avoid two
heavy classes if possible. Its only possible heavy class either avoids
z and touches only X, or contains z and touches at most twelve vertices
by the preceding bound. In either case make a vertex of B missed by
that class a singleton. A still has at most eight touched vertices,
and B still has no two heavy classes. If A has the exceptional profile,
retain the partition with z a singleton. Each of the two heavy classes
in A minus z has load exactly eight. If either touches fewer than eight
vertices, there is no obstruction. Otherwise its eight contacts lie in
X, so contain two nonadjacent vertices. Put those two into one B class,
preventing a 2 by 8. No class in A has load nine.

**Orders eleven and twelve on B.** Keep z a singleton. Since d(z) ≤ 4,
we may change the B partition freely provided X still misses a class.
It suffices to make the contacts Y of the lighter heavy class miss at
least two classes. We have

```text
Y ⊆ X,     |Y| ≤ (20 − d(z))/2 ≤ (20 + |X| − |B|)/2.
```

In particular |Y| ≤ 9. If X misses a hub, that hub is always a
singleton. Make any other vertex outside Y a singleton too, giving
both omissions. Assume then that X contains all hubs.

* For order eleven, |X| ≤ 8 since the six hubs plus any three cycle
  vertices contain a K₈. For order twelve with |X| ≤ 9, the bound on
  |Y| gives |Y| ≤ 8. In either case, if |Y| = 8 put two nonadjacent
  vertices in Y together. This makes Y use at most seven classes and
  X at most eight. For |Y| < 8 the first partition suffices.
* For order twelve with |X| = 10, necessarily b = 4. There are five
  hubs, so the other five vertices of X induce a five-cycle in the
  complement H of B. Indeed they have no triangle in H and no
  independent triple there, since such a triple together with the
  hubs would give a K₈ in X. In a graph on five vertices with those
  two properties every degree equals two, by applying the triangle
  restriction to both the graph and its complement.

  Now H has 66 − (6·12 − 12 − 4) = 10 edges, and each of the two
  vertices outside X has at most two neighbors on the cycle. Hence
  those two vertices are adjacent in H. Pair them in B, giving a
  class outside X. Choose a vertex of X outside Y and make it a
  singleton too. If it is on the cycle, pair the remaining four along
  the resulting path in H. If it is a hub, expose any one cycle
  vertex and pair the other four in the same way. With the five hub
  singletons this gives nine classes and both required omissions.

This defeats the last rectangle. The resulting matching gives nine
colors, and either side needs all nine.

## Scope

The cut bound and the geometry of the two connected pieces both use
the deficit limit. At total deficit nine the edge count alone already
allows a 3 by 7 rectangle. The argument gives no extension guarantee
for a prescribed coloring and no upper bound for unrestricted biplanar
graphs.

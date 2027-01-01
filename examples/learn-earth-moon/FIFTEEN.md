# A forced set of nine colors on fifteen vertices

**Proposed lemma.** Let B be a nine-chromatic biplanar graph with
fifteen vertices and at most 74 edges. Suppose its minimum degree
is at least eight. No nine specified vertices receive nine different
colors in every proper nine-coloring of B.

This eliminates |B| = 15 in the [separate-edge case](SEPARATE.md).
The proof ends with a small [finite calculation](fifteen/main.mkt).
Here a rainbow set means nine vertices with the stated property.

## Reduction to a critical subgraph

If B were vertex-minimal nine-chromatic, any vertex outside the set
could be given a singleton color. Thus choose a proper induced
vertex-minimal nine-chromatic subgraph J. Its order is at least
eleven by [the small-order bounds](SEVEN-WALKS.md#small-critical-graphs).
Orders 11, 12 and 13 require at least 50, 56 and 61 edges respectively.
With r vertices outside J add at least 8r−r(r−1)/2 edges. Each such
order exceeds 74 edges in B.

By the [order-fourteen lemma](FOURTEEN.md), J now has fourteen
vertices and at least 65 edges. Write v for the remaining vertex.
It has degree eight or nine. If eight, any coloring of J extends.
Expose a vertex of J outside the set as a singleton. Its color must
occur on the rainbow set, so v must belong to the set and avoid
adjacency to every such vertex. Thus its eight neighbors are the
other eight members. These must form a clique. Indeed in J any
two nonadjacent vertices can be given the same color. Expose one
as a singleton and move the other to it. This would give a
biplanar K₉ with v, impossible by
[the complete graph bound](GENERAL.md#cut-bounds).
We may therefore take d(v) = 9 and |E(J)| = 65.

## Equality at order fourteen excludes triangles in the complement

The complement D of J has 26 edges and maximum degree at most
five. Partitioning D into cliques is equivalent to coloring J. As
in the [65-edge proof](FOURTEEN.md), saving six colors relative
to all singleton classes is impossible.

### Two disjoint triangles

If T and T′ are disjoint triangles of D, the other eight vertices
induce a star with center z, r leaves and possibly isolates. Write
U for the seven vertices outside the triangles other than z. As
in the [star argument](FOURTEEN.md#two-disjoint-triangles), 2 ≤ r ≤ 5.
Let W be the sum of the degree deficits from five at the six triangle
vertices plus the number of edges between the triangles. Counting
edges gives 26 = 24 + r − W.

At least one triangle, say T′, has all three vertices with neighbors
in U. Otherwise select a vertex in each triangle without such a
neighbor. Each needs at least two units of deficit or intertriangle
incidences since only one edge can go to z. At most one edge is
counted for both vertices. This requires W ≥ 3, impossible for
r ≤ 4. If r = 5 then z is saturated, so each needs at least three
units and W ≥ 5, again impossible.

Use seven classes on U and an eighth on T. Put z with one of its
leaves. When r = 2 each vertex of T′ has at least two neighbors
in U since W = 0. For r = 3 at most one has only one such neighbor
since W = 1. For r ≥ 4 at most three leaves can be the sole U
neighbor of any vertex of T′. In each case one can choose the
leaf leaving a neighbor for each vertex of T′ away from the class
of z. The triangle vertices can share their choices, so eight
classes suffice, a contradiction.

### A single triangle and a cover

Suppose D has a triangle T but no two disjoint triangles. Remove T.
The remaining graph L is triangle-free on eleven vertices, with
at least fourteen edges and matching number at most three.

We first show L has a vertex cover of at most three. In the bipartite
case use [Hall's theorem as before](FOURTEEN.md#only-one-disjoint-triangle-at-a-time).
Otherwise a shortest odd cycle is chordless of length five or seven.
Length seven leaves room for no further edge by the matching bound.
For length five the six outside vertices induce at most a star.
Any outside edge forbids contacts to the cycle from vertices other
than its endpoints, by using this edge, such a contact and two cycle
edges. With one outside edge, there are at most four contacts. With
two or more, only the star center can give contacts, hence at most
two. Either way L has fewer than fourteen edges.

Thus the six outside vertices are independent and there are at least
nine contacts. The five cycle vertices have outside degrees at most
three each. Three consecutive cycle vertices with positive outside
degrees summing to at least six have distinct outside representatives.
Indeed at most one degree is one, and the union has size at least
three since an outside vertex touches at most two cycle vertices.
This proves Hall's conditions. The two remaining cycle vertices
are adjacent, giving a fourth match.

If all five degrees are positive, the average sum on a consecutive
triple is at least 27/5, so some triple works. If four are positive,
omit one end of their consecutive block and the other three still
sum to at least six. Hence there are exactly three positive degrees,
all three. The positive positions cannot be consecutive. The other
two are nonadjacent, so the three positive vertices cover every edge
of L, as required.

Write C for a three-vertex cover and U for the other eight vertices
of L. We seek representatives in U for C and T. Each vertex of C
has at least four neighbors in U. Indeed the sum of the L degrees
on C is the edge count of L plus the number of edges internal to C.
Thus there is at most one such edge. If present, its endpoints have
four neighbors each in U and these lists are disjoint by triangle-
freeness. If absent, at least two vertices of C have five neighbors
in U. The three vertices of T each have three neighbors in U except
for at most one vertex with two. To see this, if L has fourteen
edges then T contributes the full twelve edges and at most one can
go to C by its degree budget. If L has fifteen edges, C is saturated
and T contributes eleven edges.

Every subset of C ∪ T of size at most three satisfies Hall's condition
by the list sizes. A subset of size four contains a vertex of C.
A subset of size five contains at least two of C and has at least
five neighbors by the preceding list description. If the full union
has size at least six, there is a forbidden matching of size six.
Otherwise it has size five. C has no internal edge, and at least
two of its vertices see all five. Two three-element lists of T must
intersect. Place their vertices together with a common representative,
and the third with another representative. Match C to the other
three, choosing first for the vertex with the shortest list. These
classes save six colors, another contradiction.

Thus D is triangle-free.

## The four templates

Apply the [triangle-free structure proof](STRUCTURE.md#structure-of-one-side).
D has three isolates and a factor-critical component on eleven vertices.
All inequalities in its edge bound 5²+1 = 26 are tight. Thus the
shortest odd cycle has length five. The other six vertices each have
two contacts on the cycle and induce a triangle-free graph with
nine edges. Equality in the squared-degree bound makes the graph
3-regular. The three neighbors of any vertex are independent and
must each see every remaining vertex. Thus the graph is K₃,₃.

The two parts use disjoint subsets of cycle vertices as contacts,
since adjacent vertices have no common neighbor. One part therefore
uses just two cycle vertices. Up to relabeling call them 0 and 2
around the cycle 0,1,2,3,4. Each vertex of the other part uses either
1 and 3 or 1 and 4. Let r count the former. This gives four templates,
including mirror images.

## Checking the possible attachments

Let T be the five nonneighbors of v in J. If T contains an isolate
of D, every coloring of J extends by giving v the isolate's color.
Every pair of nonadjacent vertices in J can share a color by
criticality. Also v can share a color with any member of T by
exposing that vertex as a singleton. A rainbow set would be a
clique of order nine, impossible.

It remains to consider the 462 choices of T in the eleven-vertex
component. The three isolates of D are universal in B and take three
distinct singleton colors. On the other twelve vertices we use six
colors. If the six component neighbors of v include five independent
vertices of D, they give a K₉ with v and the three universal vertices.
The calculation checks this obstruction in two ways, by independent
set recursion and by trying each omission from the six vertices.

The [Makoto calculation](fifteen/main.mkt) determines which pairs of
vertices can share a color, including for the forbidden attachments.

1. Partition the eleven vertices into five edges of D and a singleton.
   This is exhaustive since D is triangle-free. Enumerate the singleton
   and pair the first free vertex recursively. A partition extends
   exactly if some class lies inside T. Record all pairs in each
   extendible partition. Each t in T can be the singleton, so v can
   share its color as well.
2. Color the twelve vertices directly, starting with v, trying all
   existing colors and one new color up to six. Enforce properness
   on the original graph and record every same-color pair at the
   leaves. The two pair tables must agree for every attachment.

The [output](fifteen/expected.txt) counts attachments losing some
possible pair before and after excluding K₉. Different choices of a
class for v can extend the same partition.

| r | Choices | Losing a pair before exclusion | Contain K₉ | Remaining | Extendible partitions remaining | Extensions remaining | Losing a pair after exclusion |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 462 | 12 | 22 | 440 | 138,624 | 205,824 | 0 |
| 1 | 462 | 8 | 17 | 445 | 160,008 | 236,808 | 0 |
| 2 | 462 | 8 | 17 | 445 | 160,008 | 236,808 | 0 |
| 3 | 462 | 12 | 22 | 440 | 138,624 | 205,824 | 0 |

In all remaining attachments every nonadjacent pair can share a color.
Thus a rainbow set would again induce K₉. As a second check the
program seeks six vertices among the twelve no two of which can
share a color, and finds none after excluding K₉. The controls
include an attachment where such a set exists and a specific pair
really is lost. Run `sh examples/learn-prizes/check.sh earth-moon`
with a self-hosted seed to repeat the tests and exact output comparison.

This proves the proposed bound subject to the preceding arguments
and finite calculation. In the [separate-edge case](SEPARATE.md)
we now have **|B| ≥ 16**. This result applies to a particular
density and minimum degree and does not settle the full conjecture.

## Restrictions at order sixteen

In the separate-edge setting, suppose B has order sixteen. It has
80 edges, minimum degree eight and a prescribed rainbow set S of
nine vertices. Again choose a proper induced critical J and put
r = 16 − |J|. For r = 2,3,4,5 the minimum edge totals from J and the
other vertices are 65+15, 61+21, 56+26 and 50+30 respectively.
Thus only r = 2 and 5 are possible in this range. Each requires
equality, so the vertices outside J form a clique and have degree
eight. Then any nonadjacent pair in B can share a color. For a pair
inside J use criticality and extend greedily. For one vertex outside
J expose its partner as a singleton in J, give the outside vertex
its color, and extend greedily. This contradicts S since B has no K₉.

Thus only one vertex v lies outside J. By the same extension argument
it has degree at least nine. By the [complement bound](SPLIT-A.md#a-complement-bound)
a critical J of order fifteen with at most 69 edges has triangle-free
complement, hence at least 68 edges by the component bound there.
Consequently J has 68 through 71 edges, v has degree 9 through 12,
and its set T of nonneighbors in J has size 3 through 6.

A core vertex in T can be exposed and its color assigned to v. Thus
T avoids S if v belongs to S, and T is contained in S otherwise.
In the latter case T is a clique in J. Indeed if two of its members
are nonadjacent, expose one, give the other its color, and extend
by assigning that color to v. In either case T avoids universal
vertices of J, since any such vertex in T would allow all colorings
of J to extend, as in the order-fifteen argument.

If v belongs to S, every coloring of J has at most one class entirely
in T. Otherwise v could choose either of two colors with the other
eight vertices of S fixed. These conditions apply to both forced
sets in the separate-edge problem.

## Excluding order sixteen

The hypotheses here are biplanarity, chromatic number nine, order
sixteen, 80 edges, minimum degree eight and one prescribed rainbow
set of size nine. The reduction above leaves the critical graph J
of order fifteen with 68 to 71 edges and one additional vertex v.

* For 68 or 69 edges the [matching argument](CORE15.md#application-to-one-extra-vertex-on-b)
  allows every nonadjacent pair in B to share a color in some coloring.
  The [denser triangle-free case](CORE15.md#denser-cores-with-triangle-free-complement)
  gives the same result at 70 and 71 edges whenever the complement
  of J has no triangle. In either case a rainbow set would give K₉.
* Suppose the complement D of J has a triangle and 34 or 35 edges.
  Its maximum degree is at most six by criticality. The
  [isolate calculation](SPLIT-A.md#isolated-vertices) only needs
  more than 33 edges to force at least two isolates, as detailed
  in the [degree-nine argument](DEGREE9.md#a-matching-avoiding-one-specified-vertex).
  Remove two isolates, leaving G of order thirteen with all the edges.
  An independent seven would form a clique in J with those two
  vertices, impossible. A partition of G into six or fewer cliques
  would yield an eight-coloring of J by restoring the two singletons.

  If G has three disjoint triangles, the [three-triangle lemma](TRIANGLES3.md)
  supplies this partition. With exactly two in a maximum family,
  there is both a [hand proof](TRIANGLES2-HAND.md) and an
  [enumeration](TRIANGLES2.md). With only one, deleting it leaves a
  triangle-free graph, covered by the [single-triangle calculation](TRIANGLES1.md).
  All possibilities contradict criticality or chromatic number.

Thus the proposed lower bound for B in the four separate-edge
patterns is **17**. With [|A| ≥ 18](SPLIT-A.md) this gives **35
vertices overall**. The [degree-nine check](DEGREE9.md) is a separate
argument for the 71-edge case. No bound here applies to all cuts.

# Restrictions on the seven surviving eight-position walks

**Proposed conditional bound.** Use the minimum-order counterexample,
the four connectivity assumptions and the 22-edge cut of
[the preceding argument](TWENTYTWO.md). In each of the seven remaining
cases below, **both sides have order at least fifteen**. Such a
counterexample with this cut has order at least 30. Each side requires
nine colors, and neither side is vertex-critical.

This is a restriction on these cuts. The seven inputs come from the
[octagon study](octagon/expected.txt). All deductions below from those
inputs are by hand. The [follow-up](ORDERS.md) raises both bounds to 18.
The [next argument](RUNS18.md) raises the proposed bound on B to 19.

## Setup

The side deficits are five each, so a side of order n has 6n − 17
internal edges. Each layer of the whole graph is a triangulation.
As in [the completion argument](CONNECTED.md), we can count two
copies of a cross edge in different layers separately for loads and
only once for coloring. The internal layers on each side are
edge-disjoint. Indeed starting from two deficits at most five,
completing to 22 cross edges leaves both internal deficits exactly
five, so no internal edge was added.

Use the A coloring frozen in the [two-by-eight reduction](TWENTYTWO.md#remaining-obstruction).
Every nine-coloring of B has two classes each meeting all eight
active A classes. A position means one occurrence on a face walk.
The A classes use exactly eleven positions. Three use a single
position in layer one, two use a single position in layer two, and
three use two positions apiece. All eleven positions carry contacts.

Write b₀ through b₇ for the vertices in order on the first B walk.
The runs below are the three sets of B neighbors of the three
single-position A vertices in layer one. Indices in a run denote
positions. The last column gives the **vertex** common to the three
runs, if any. In a walk string equal digits mean equal vertices.

| Case | Walk | Runs | Common vertex |
| ---: | --- | --- | --- |
| 1 | 01210345 | 012, 2345, 5670 | b₀ |
| 1 | 01230456 | 012, 2345, 5670 | b₀ |
| 1 | 01234521 | 012, 2345, 5670 | b₂ |
| 1 | 01234526 | 012, 2345, 5670 | b₂ |
| 2 | 01210345 | 012, 234, 4567 | b₀ |
| 2 | 01213456 | 012, 234, 4567 | none |
| 2 | 01230456 | 012, 234, 4567 | b₀ |

The second B walk is a triangle. The two single-position A classes
there use all three steps of the triangle by the
[triangle argument](FOUR.md#where-the-contacts-go). One sees exactly
two B vertices u,v and the other sees all three. The required colors
on B are therefore always the colors of **u and v**. These are
distinct. Every further A position in layer two has just one edge.

Two observations will be used throughout.

1. If a first-walk vertex has a required color in **every** B
   coloring, it must be common to all three runs. Contract A onto
   that vertex in layer one and delete A in layer two. In a coloring
   of the smaller graph the center is unique in color among the
   layer-one contacts. In particular at most one of u,v occurs
   anywhere on that walk.
2. A class using two positions with one edge at each must see both
   required colors. Any of its layer-one endpoints on B must thus
   be common to the runs. Such a class cannot lie wholly in layer
   one. In layer two each one-edge position has endpoint u or v
   whenever that edge must carry a required color, since the three
   vertices of the B triangle have distinct colors.

Call a class **mixed** if it uses one position in each layer. All
classes using just one edge at each of two positions and confined
to layer two see u once and v once. For mixed classes with just
one edge at each position the first endpoint must be the same
common vertex. Their layer-two
endpoints coincide, since the other required color is the same in
each class.

## A reverse-coloring observation

We will choose a B coloring such that its two required classes touch
exactly eight distinct A vertices each. Denote their two A neighbor
sets by S and T. Each set contains exactly one representative of
each of the eight active classes of the original A partition.

**In every nine-coloring of A, each of S and T uses eight different
colors and their palettes agree.** Indeed at most six of the 22 cross
edges are outside the two fixed B classes. B has at most eight active
classes. A one-by-nine failure is impossible in either direction.
Two A classes meeting eight B classes would require at least twelve
edges at six other B classes. Three-by-seven was already excluded in
[the 22-edge argument](TWENTYTWO.md#excluding-the-three-by-seven-obstruction).
The only remaining Hall failure uses the two fixed B classes and the
same eight A colors.

Suppose every vertex of T outside S is incident to a layer-two cross
edge. If a class with both positions in layer two sees the two
required colors at different vertices m in S and n in T, contract
B onto m in layer two and delete B in layer one. The resulting A
coloring makes m unique in color among all layer-two contacts. Its
color is absent from S ∩ T by distinctness on S, and from the rest
of T by the contraction. Indeed m itself is absent from T because
that set represents its original class by n. This contradicts
palette agreement.

Thus each such layer-two pair of positions repeats a vertex. If
all three pairs lie in layer two with one edge at each position,
S and T share all the single-position vertices and the argument
applies. The second A walk would have length eight on five vertices.
That is impossible by the
[face-walk bound](BOUNDARY.md#reversing-the-argument). Here neither
A layer is a tree, since each has at least 3|A| − 11 edges and the
orders are at least ten by the complete graph bound.

## No gap between the runs

In case 1 all eight steps on B in layer one belong to the displayed
runs. Every other position in that layer has one cross edge. Thus
the three classes using two positions each have load two. At least
one must be mixed by the preceding observation. Name u,v so that
the common first-layer endpoint of the mixed classes carries the
color of u, and their layer-two endpoint is v. This naming works
in every B coloring, since the first endpoint must always carry
the color different from that of the fixed second endpoint.

Take any B coloring and let S correspond to u and T to v. The
five single-position classes contribute the same five vertices to
both sets, regardless of how many edges arrive there. Each other
class contributes one vertex to each set. Hence these are exactly
eight-element sets, and all members of T outside S are layer-two
contacts. The reverse-coloring observation applies.

## One gap between the runs

In case 2 the only unused step is 7–0 on the B walk in layer one.
A position of one two-position class E has edges to b₇ and b₀.
The other position of E and all positions of the other two pairs
have one edge each. We first show that **E must be mixed**.

Suppose its second position is also in layer one. Its B endpoint
must be among b₀,b₂,b₄,b₇, since those are the junctions between
the runs and the one gap. It cannot be b₀ or b₇. Otherwise those
two distinct vertices would have to supply both required colors in
every coloring, contradicting observation 1. Thus the second endpoint
is noncommon in all three walks.

* If neither other pair is mixed, contract A onto this noncommon
  endpoint in layer one, deleting A in layer two. It cannot have
  either required color in the resulting B coloring, by uniqueness
  among the first-layer contacts and failure to occur in every run.
  Both required colors thus occur at the **same gap position** of E.
  The sets S,T have eight members each, sharing that A vertex and
  the five single-position vertices. The two remaining pairs must
  each repeat a vertex in layer two by the reverse observation. This
  gives a length-six walk on four vertices, again impossible.
* If another pair is mixed, the common vertex b₀ exists and always
  carries a required color. In these walks b₄ = b₀, so the second
  endpoint of E is b₂. The other required color must occur in
  {b₁,b₂} by the first run, in {b₅,b₆,b₇} by the third, and in
  {b₂,b₇} by E. Add chords 17, 25, 26 and 27 on the B walk, using
  indices for the endpoints. These are noncrossing in the indicated
  order and none is a loop in either walk. Use a boundary circle
  and discard duplicate adjacencies as in the
  [heptagon argument](HEPTAGON.md). Now b₂ cannot carry this color
  because it sees b₅,b₆,b₇. Nor can b₇ since it sees b₁,b₂.
  This contradicts the coloring of the smaller augmented B.

Thus E is mixed. Name v as the endpoint of its layer-two edge.
Indeed a star contraction onto b₇ in layer one makes b₇ unique among
the first-layer contacts and therefore prevents it carrying either
required color. The layer-two edge must then carry a required color
and so its endpoint is u or v, allowing this naming. The gap must
supply the color of u in every B coloring.

In this same star coloring b₀ carries the color of u. Any other
mixed class has first endpoint b₀ and second endpoint v, by the two
observations. Fix this B coloring. Every mixed class, including E,
contributes one vertex in layer one to S and one in layer two to T.
The extra edge from E to b₇ contributes neither. The other classes
are as in case 1. Consequently the reverse observation applies here
as well. In walk 01213456 there is no common vertex, so E is the
only mixed class.

## Internal chromatic numbers and degrees

In both cases S has eight different colors in **every** nine-coloring
of A. The same holds for T. Neither set can be a clique, since
contracting the connected B in both layers would give a biplanar K₉,
contrary to [Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).
If A were eight-colorable, two nonadjacent members of S could be
recolored with the ninth color. Likewise, if A were vertex-critical
nine-chromatic, delete those two vertices, use eight colors and
give them the ninth. Both contradict the eight different colors on S.

Each vertex of A has internal degree at least seven. Every contact
belongs to S or T, since the chosen sets cover the five single
positions and all positions of the other three classes. A vertex
in either set with at most six neighbors could be recolored with a
color of another member of that set. For noncontacts the minimum
degree of G is at least nine by minimality.

Similarly B requires nine colors and is not vertex-critical. If it
had eight colors, giving either u or v a fresh ninth color forces
that vertex to occur in all three runs. The same follows from
criticality by giving the deleted vertex a fresh color. Both
vertices cannot be common.

Each vertex of B has at least six distinct internal neighbors.

* A vertex common to the three runs has at least three different
  neighbors on the first walk, by inspection of the table. The
  triangulated second layer adds at least three other neighbors.
* If u or v is noncommon, it is absent from the first walk. Hold
  all other B colors fixed. Any available color for that vertex
  must occur in the first run 012, which uses at most three colors.
  A vertex of degree at most five would have at least four choices.
* Every other vertex receives at most two cross edges in layer one
  and at most one in layer two. In layer one a noncommon vertex lies
  in at most two runs. The extra one-edge positions there can use
  only a common vertex. In case 2 the gap adds an edge at b₇ and
  at b₀, but each of these when noncommon occurs in only one run.
  In layer two only u and v can be used by the additional positions.
  The third vertex of the B triangle receives only one edge.
  Minimum degree nine in the whole graph now gives the bound.

## Small critical graphs

Here are the needed [small critical graph bounds](GENERAL.md#cut-bounds).
An induced vertex-minimal nine-chromatic subgraph J has order at least
eleven. At order eleven it has 50 edges. At order twelve it has at
least 56. On either side J must be proper by the preceding arguments.

**At order thirteen J has at least 61 edges.** Its complement D has
maximum degree at most four, since every vertex of J has degree at
least eight. If D is triangle-free, the
[structure calculation](STRUCTURE.md#structure-of-one-side) gives
four isolates and a component of order nine with at most 4² + 1 = 17
edges.

Otherwise remove a triangle of D to get a graph L. It has no matching
of size three and no clique of order four. Either would save three
colors in addition to the two saved by the removed triple, giving
an eight-coloring of J. We show that L has at most eight edges.

* If L is bipartite it has a vertex cover of size at most two.
  Indeed, for a part P of size at least three add |P| − 3 new
  vertices to the other part adjacent to all of P. A matching
  covering P would include three original edges. Thus by Hall's
  theorem some nonempty subset U of P satisfies
  |N(U)| + |P| − 3 < |U|, with N taken in the original L.
  The original neighbors of U together with P minus U give the cover.
  A smaller P already suffices. The degree bound gives at most eight edges.
* If L is triangle-free and nonbipartite, a shortest odd cycle has
  length five by the matching bound. It has no chord, and an edge
  outside it or meeting just one cycle vertex would give a matching
  of size three. Thus there are just five edges.
* If L contains a triangle, all edges touch it. Otherwise the two
  disjoint triangles and an extra disjoint edge in D would already
  save five colors in J.
  Each triangle vertex has at most two outside neighbors. Nine edges
  would require two each, with no three distinct representatives.
  By Hall's theorem these three two-element sets would coincide,
  giving a forbidden clique of order four.

The removed triangle accounts for at most three internal and six
outgoing edges. Thus D again has at most seventeen edges, giving
78 − 17 = 61 as claimed.

## Order bounds

Suppose a side has order at most fourteen. Let R be the set left
after removing J. The side has 6n − 17 edges. Subtracting the bounds
above gives the following maxima, including edges within R.

| Number of vertices in R | Possible orders of J | At most this many edges incident to R |
| ---: | --- | ---: |
| 1 | 11, 12, 13 | 6 |
| 2 | 11, 12 | 11 |
| 3 | 11 | 17 |

On A the degree bound of seven requires at least
7|R| − |R|(|R| − 1)/2 such edges, giving seven, thirteen or eighteen
respectively. This proves |A| ≥ 15.

On B the degree bound is six. Each vertex of R has at most six
neighbors in J. Indeed with two vertices in R the other one requires
at least six incident edges. With three, the other two need at least
eleven between them. Also at least one vertex in R has total internal
degree at most six, since the sum of their degrees is at most six,
twelve or twenty respectively. Any nine-coloring of J therefore
extends while avoiding a specified color on all of R. Save a vertex
of degree at most six for last. Each earlier vertex has at most six
neighbors in J and at most one already colored in R.

Choose one of u,v that is absent from at least one run. Call it y.
By observation 1 it is absent from the entire first B walk. If it
belongs to J, expose it as a singleton in J by vertex-criticality
and extend avoiding its color. This contradicts the requirement
that the color of y occur on every run. Thus y lies outside J.
For any nonneighbor h of y in J, expose h as a singleton in J and
give y its color. Color the remaining vertices of R avoiding that
color. Each sees at most six neighbors in J and at most one other
vertex of R besides y, which already uses the forbidden color.
Now h must occur in all three runs. At most one vertex can do so,
but y has at most six neighbors in J of order at least eleven.
This contradiction proves |B| ≥ 15.

## Remaining configurations

Let k be the number of mixed classes. We have 1 ≤ k ≤ 3. The first
A walk has length 3 + k and the second has length 8 − k. Its 3 − k
unmixed pairs repeat vertices, so exactly five distinct A vertices
occur in layer two. For k = 1 the length-seven walk is a triangle
with two doubled edges. Indeed the face-walk bound is tight, so
there is precisely one cycle piece of length three. The two positions
of the mixed class must have the same color in every A coloring,
since S,T have seven common representatives outside that class.
For larger k, the sets of colors on the first and second positions
of the mixed classes agree in every A coloring, after removing the
common representatives of the other classes.

These are necessary conditions. We have not excluded the seven
walks, constructed a counterexample, or established that an actual
graph can meet these conditions.

# Four remaining patterns for a separate edge

**Proposed conditional bound.** Consider a smallest counterexample to
nine-colorability of a biplanar graph. Suppose the two sides of a cut
have at least three vertices each, with deficits five and at most four.
The deficit of a side of order n is 6n − 12 minus its internal edge count.
Under the [one-sided reductions](ONE.md), suppose A is the side of
deficit five and has a separate edge xy in its first layer after
completion. B is connected in both layers. Then B has deficit exactly
four, the cut has 21 edges counting copies in the completion, and
**|A| ≥ 17 and |B| ≥ 15**. Four local patterns remain.

The [isolated vertex](ISOLATE.md) is a different case. The first
part below uses finite enumeration. The steps after the seven-row
table are hand arguments. Neither part establishes that these four
patterns occur.

## Data and augmentations

Use [independent completion](ONE.md#completion-and-notation). This
leaves a triangle F on A facing B in the first layer, in addition
to the separate edge. H is the corresponding triangle on A in the
second layer. Write P,Q,R for the walks on B facing F,xy,H. Their
lengths are 3+i, 3+j, 3+k with i+j+k ≤ 4. Use the sorted lists of
numbers of incident cross edges, called loads.

| Group | Positions | Sorted loads | Total | Maximum |
| --- | --- | --- | ---: | ---: |
| F | f₀, f₁, f₂ | a ≤ b ≤ c | 6+i | 3+i |
| xy | x, y | g ≤ g′ | 5+j | 3+j |
| H | l, m, h | d ≤ e ≤ s | 6+k | 3+k |

Each position has positive load. The endpoints of xy each have
load at least two by minimum degree three in a triangulation.
At a position of load r the contacts form a consecutive run of r
visits to the opposite walk and advance r−1 steps. The maxima follow
from simplicity. Three or two positions can be put in sorted order
by rotating and reflecting each walk independently. A vertex can be
counted in different groups. We keep separate positions even then.

A color class of A is heavy if its positions send at least eight
edges to B. There are at most two heavy classes. The
[inactive class argument](ONE.md#when-a-has-an-inactive-color)
applies since A has at most eight active colors. For every pair of
colorings we need a class seeing all nine B colors or two seeing the
same eight. Furthermore some heavy class W must contain both an F
corner and an endpoint of xy. Otherwise the
[terminal construction](ONE.md#reserving-colors) works since
alternation on a triangle is impossible.

We use the following auxiliary graphs on A. The union of each pair
of drawings is smaller than the whole graph and thus nine-colorable.
An added adjacency already present causes no problem for coloring.

1. Choose a corner f and an endpoint t. In the first layer put
   the opposite endpoint inside F, joined to all three corners.
   Put t inside the new triangle opposite f and join it to that
   triangle. In every coloring the only possible W contains f and t.
   A second class can use at most one of the other F corners **or**
   the other endpoint, as well as a possible H position. This
   construction works for all six choices.
2. If h is neither endpoint, draw the triangle hxy inside any
   incident face at h of the first main part. Now neither endpoint
   can use the color of h. The mixed class W may use any corner and
   either endpoint. A second class may also use a corner and the
   other endpoint together.
3. If h is endpoint q, use construction 1 with t opposite q, for
   all three choices of f. W cannot include h. A second class must
   take q and h together or neither.

## Finite check

There are 489 sorted lists with these totals and bounds. A quick
necessary load check keeps 60. In construction 1, r = load(f) +
load(t) must have r+s ≥ 8. At equality a second class of load at
least eight is required and can use at most e from H. Also c+g′+e
must be at least eight, by construction 2 or 3.

On B two colorings exist, possibly different. One omits a color on
P and R together, the other on Q and R together. In the first
layer contract the first main part or xy respectively to a terminal,
deleting the other component. Contract A to that same terminal in
the second layer. Its color gives the omission by minimality.

The [Makoto enumeration](separate/main.mkt) tests these two existence
conditions. For each it tries all partitions of the walk positions
into at most nine colors up to renaming, requiring cyclic neighbors
to differ. Extra adjacencies and identities of repeated vertices are
ignored. For each partition it requires the possible failure of
matching for all six choices in construction 1, and also either
construction 2 or all three tests of construction 3 for some q.
These choices can differ across the two witnesses. The relaxations
can only add survivors.

* The forward calculation stores the colors seen from each A
  position. It can pad W and its partner by unused positions since
  adding colors preserves the condition that one sees nine or both
  see at least eight common colors. There are always enough distinct
  H positions for the two classes, using the two lower ones when
  neither can use h. In construction 3 a partner not containing q
  may be enlarged by another F corner and the other lower H position.
* The reverse calculation enumerates disjoint subsets of positions
  for W and a possible partner without padding. It requires load
  eight for both or nine for W alone. It labels pairs by the
  augmentations permitting them, traverses the walks backwards
  and records which A positions see each B color. It counts missing
  colors and common colors directly. It skips branches unable to
  reach eight colors. It does not use the quick load check.

Both procedures stop a row once both omissions have witnesses.
Their verdicts must agree **for each of the 489 rows**. From the
repository root, with the self-hosted compiler available, run
`sh examples/learn-prizes/check.sh earth-moon`. The runner tests
positive and negative controls and compares the entire output to the
[expected list](separate/expected.txt). The seven rows are as follows.

| ijk | F | xy | H |
| --- | --- | --- | --- |
| 004 | 123 | 23 | 136 |
| 013 | 123 | 24 | 126 |
| 013 | 123 | 33 | 135 |
| 022 | 123 | 34 | 125 |
| 031 | 123 | 44 | 124 |
| 103 | 124 | 23 | 126 |
| 112 | 124 | 33 | 125 |

In particular i+j+k = 4. The initial deficits were at most five and
four and neither could increase, so **no internal edge was added**
in completion. Internal edges in the two layers of each side are
disjoint. A cross edge could have a copy in each layer.

## A rainbow set and three exclusions

Let w be the unique B contact at f₀. Its run visits w and
advances zero steps, so all F corners see w and f₂ sees every position of P.
Write X,Y for the B neighbors of x,y in layer one and U,V for those
of h,m in layer two. In every row l has a single contact common to
U and V. We use the word palette for the set of colors on specified
vertices. A rainbow set has all its vertices differently colored.

Take construction 1 with f = f₀ and t = x, then with t = y.
In either coloring W must use h since 1+g′+e ≤ 7. All other classes
have load at most max(c,g′)+e ≤ 7. Therefore W must see all nine
colors against **every** B coloring. In particular h is neither
endpoint, since it can share a color with each, and x and y are
adjacent. We obtain

* **{w}, X, U** form a disjoint union of nine vertices, rainbow in
  every B coloring, since 1+g+s = 9.
* **{w}, Y, U** together always see all nine colors, so the palette
  of X is contained in that of Y.

Thus X ⊆ Y as vertex sets. Otherwise contract xy onto a vertex of
X outside Y, deleting the other A vertices in layer one and all of
A in layer two. In a coloring of this smaller graph that vertex is
unique in color among X ∪ Y, a contradiction.

If g = g′ we now have X = Y, so Q has length 2g−2 on g distinct
vertices. This violates the [face-walk bound](BOUNDARY.md#reversing-the-argument)
for a connected non-tree. Thus only the following rows remain.

| ijk | F | xy | H | c+g′+e | b+c+g+g′+d+e |
| --- | --- | --- | --- | ---: | ---: |
| 004 | 123 | 23 | 136 | 9 | 14 |
| 013 | 123 | 24 | 126 | 9 | 14 |
| 022 | 123 | 34 | 125 | 9 | 15 |
| 103 | 124 | 23 | 126 | 9 | 14 |

## A second rainbow set

Use construction 2, so h differs in color from both endpoints. Fix
one such A coloring. Start with the B coloring omitting a color τ
on P and R. By the first rainbow set τ occurs on X and hence on Y.
Every class containing an endpoint sees τ and no other class sees it.
Two classes containing endpoints cannot both be heavy by the last
column of the table. Since at least one such mixed class is heavy,
a class avoiding both endpoints cannot join it on eight identical
colors, nor see all nine itself. Thus the mixed class must see nine.
The unique way to reach that load is **f₂, y, m**, since each of
the three maxima c,g′,e available to it is strict.

Keep this A coloring and now take any B coloring. A second class
avoiding the endpoints has load at most b+s ≤ 8. If heavy it must
use h. Its palette together with that of the mixed class contains
all of {w}, X, U, so they cannot see identical sets of eight.
Consequently the mixed class must again see nine. It has just nine
edges. Hence **P, Y, V** form a disjoint union of nine vertices,
rainbow in every B coloring. Here P denotes the vertex set on that
walk, whose 3+i positions are all seen by f₂.

By the first rainbow set, every color of V belongs to the palette
of U since it avoids w and X. Contract A onto any position of V
in layer two, deleting A in layer one. That color is unique among
the layer-two contacts, so V ⊆ U as vertex sets.

## Consequences for every A coloring

In any B coloring, the colors outside X and {w} are precisely those
of U. Thus a class avoiding both endpoints sees at most 1+s ≤ 7
colors. Indeed its F contacts avoid the colors of X, and all H
contacts are in U. An endpoint together with any H corner misses
the color of w. These facts force one of two triples to be
monochromatic in **every** nine-coloring of A.

1. Some F corner, an endpoint and h.
2. The vertices f₂, y and m.

To prove this, a mixed heavy class always sees the color of w, so
a partner seeing the same eight would also require an F corner.
Both would require endpoints. If either uses h, that class sees
all nine by the first rainbow set and X ⊆ Y. If neither does, their
combined load is at most fifteen by the table. This leaves only
a class seeing nine. It needs both an F corner and an endpoint,
and without h it needs all three strict maxima as above.

## Order bounds

In construction 1 with t = x the first alternative is forced for
every f, with f, x, h together in color. For t = y and either
lower corner f, the same holds for f, y, h. The vertex h therefore
cannot be an F corner. It is nonadjacent to all three corners
and to x,y. Both endpoints are nonadjacent to all F corners, since
construction 1 always forces f and t together. Neither endpoint is
m or l since each can share a color with h.

Return to the original internal graph on A. In the coloring from
construction 1 with t = x, recoloring x alone to any other color
would destroy both alternatives. Here y avoids F and h retains
its color. Thus x has at least eight internal neighbors. In the
coloring from construction 2, both endpoints avoid h and y shares
its color with m. Recoloring y alone can at most give it the color
of h, so y has at least seven internal neighbors.

The six distinct vertices of F, xy and h are independent in the
second layer. The three F edges and xy are already in the first.
In layer two the endpoints have degrees at least seven and six,
and the other four vertices have degree at least three since it
is a triangulation. Their incident edges form a simple bipartite
planar graph. Thus 25 ≤ 2|A|−4, giving **|A| ≥ 15**.

A stronger bound follows by deleting y and h. In fact **A − {y,h} requires nine colors**. An eight-coloring would allow both deleted
vertices to use a fresh ninth color, since they are nonadjacent.
Neither alternative can hold. No F corner shares the color of h,
and m cannot share the color of y.

Moreover h itself has at least eight internal neighbors. In
construction 1 with t = x and f = f₀, recoloring h alone in A
would destroy both alternatives since x retains the color of f₀
and y avoids F. Every vertex of A has internal degree at least six.
For the main part this follows from the two edge-disjoint
triangulations, and x,y satisfy stronger bounds above.

Suppose |A| = 15. Then A has 73 edges. Removing nonadjacent y,h
leaves at most 73 − 7 − 8 = 58 edges on thirteen vertices.
Choose a vertex-minimal induced nine-chromatic subgraph J in this
remainder. By the [small critical bounds](SEVEN-WALKS.md#small-critical-graphs)
it has order at least eleven. Orders eleven, twelve and thirteen
need at least 50, 56 and 61 edges respectively. The remainder
has minimum degree at least five. Indeed no F corner loses an
edge, x retains at least six neighbors, and m loses only h since
it shares a color with y in construction 2. All other remaining
vertices have at most one cross edge, hence internal degree at
least eight in A by minimum degree nine in the original graph.
Thus J of order eleven would require at least 50+5+5−1 = 59
edges in the remainder. Order twelve requires at least 56+5 = 61,
and thirteen already requires 61. This proves **|A| ≥ 16**.

If |A| = 16, the remainder has fourteen vertices and at most
79 − 15 = 64 edges. The same lower bounds on degrees hold.
In fact only m can have degree below six, and only m, l and f₂
can have degree below seven. The two smaller F corners lose no
edge and have loads one and two. The vertex x loses only y.
Apart from the listed vertices all others have no cross edges
and lose at most two neighbors. The vertices m and f₂ are distinct
since m is adjacent to h and f₂ is not. They are nonadjacent to
one another by construction 2.

A core J of order fourteen needs at least 65 edges by the
[order-fourteen lemma](FOURTEEN.md). Orders thirteen and twelve
need a total of at least 61+5 = 66 or 56+5+6−1 = 66 respectively.
At order eleven the extra three vertices have degree sum at least
seventeen. If it is exactly seventeen the vertices must be m, l, f₂
and they span at most two edges. Otherwise their degree sum is at
least eighteen and they span at most three edges. Either way there
are at least 50+15 = 65 edges, too many. Hence **|A| ≥ 17**.

On B the two fixed rainbow sets require nine colors. Every vertex
of either set has at least eight internal neighbors, since otherwise
it could change color and spoil the set. Every other vertex is
internal to B with no cross edge, since P, X, Y, U, V cover all
contacts. It has degree at least nine by minimality. B cannot be
vertex-critical. A vertex outside a fixed rainbow set could then
appear as a singleton color, impossible.

Choose a proper induced vertex-minimal nine-chromatic subgraph J
of B. By the [small critical bounds](SEVEN-WALKS.md#small-critical-graphs)
it has order at least eleven, and at orders eleven, twelve and
thirteen needs at least 50, 56 and 61 edges respectively. If B had
at most fourteen vertices, with r = |B| − |J|, we obtain the following
bounds on the edges of B incident to vertices outside J.

| r | At most, from 6n − 16 and J | At least, from 8r − r(r−1)/2 |
| ---: | ---: | ---: |
| 1 | 7 | 8 |
| 2 | 12 | 15 |
| 3 | 18 | 21 |

Each row is impossible. Hence **|B| ≥ 15**.

## What equality would require

For |A| = 17 the remainder D = A − {y,h} must itself be a
vertex-minimal nine-chromatic graph on fifteen vertices. Indeed m
and f₂ each have degree at least eight in A. Recoloring either
alone in construction 2 destroys the second alternative and neither
endpoint has the color of h. Thus every vertex of D has degree at
least seven except possibly l, which has at least six. A proper
critical core of order 11, 12, 13 or 14 would require respectively
at least 71, 73, 73 or 71 edges in D. This counts r extra vertices
with degree sum at least 7r−1 and subtracts at most r(r−1)/2.
But D has at most 85−15 = 70 edges.

In this equality case y must have at least eight neighbors in A.
Expose x as a singleton color in D by criticality and give h that
color. If y has only seven neighbors, at least two colors remain
available to it. Choose one different from the color of m. No F
corner shares the color of h and the second alternative fails too.
It follows that D has at most **69 edges**.

For |B| = 15 the edge budget is 74. The same count as in the table,
using minimum degree eight, rules out critical cores on 11, 12 or
13 vertices. Thus B would consist of a critical graph J on fourteen
vertices plus a vertex v with degree eight or nine by the
[14-vertex bound](FOURTEEN.md).

Degree eight is impossible. Fix either of the two rainbow sets S.
Every coloring of J extends over v. Expose any vertex of J outside
S as a singleton. That color must appear on S, so v belongs to S
and must be nonadjacent to the exposed vertex. It follows that v's
eight neighbors are precisely S without v. They have distinct colors
in every coloring of J. Any nonadjacent pair in J could share a
color by exposing one as a singleton and moving the other to that
color. Thus the eight neighbors form a clique, giving a forbidden
biplanar K₉ with v. Consequently v has degree nine and J must
attain **exactly 65 edges**.

The [split-side analysis](SPLIT-A.md) excludes equality on A.
The [rainbow-set lemma](FIFTEEN.md) excludes equality on B.
The [order-sixteen argument](FIFTEEN.md#excluding-order-sixteen)
and the [seventeen-vertex argument](RAINBOW17.md) raise the
proposed bounds to |A| ≥ 18 and |B| ≥ 18. The
[critical deletion conditions](RAINBOW18.md) and a
[triangle exclusion](TRIANGLE18.md) then rule out equality
on B. On A the [deletion argument](SPLIT18.md) leaves two
critical orders. Excluding [sixteen](EQUALITY18.md) and
[fifteen](MIDDLE18.md) gives **|A| ≥ 19, |B| ≥ 19 and |A| + |B| ≥ 38**.
The arguments do not cover arbitrary larger deficits or establish
a ten-chromatic example.

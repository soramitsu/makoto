# Two disconnected sides at total deficit nine

**Proposed exclusion.** In a smallest counterexample G as in
[the cut argument](CUT.md), take sides A and B of order at least
two, with deficits a = 5 and b ≤ 4. Then at least one side is
connected in both planar layers. The final step uses a second
coloring of B and a new terminal on A to handle the
[separated faces](#the-separated-faces).

This note works with the original layers, without completing them to
triangulations. In particular it allows fewer than 21 cross edges.

## Components and notation

Use the planar edge bound, Hall rectangles and convention on
augmentations from [the cut proof](CUT.md). There are t ≤ 12 + a + b
≤ 21 cross edges. Order two on A is incompatible with a = 5.
At order three the minimum degree of nine requires at least 21
cross edges, with
equality only for a triangle. Such a side has deficit three, leaving
at most 20 cross edges here. Orders four through nine give too few
possible internal edges. At ten vertices the required 44 edges on B
would contain a K₉. Thus A has order at least ten and B has order at
least eleven unless B is a pair.

On a disconnected layer of a side of order at least ten remove its
small component and call the remaining graph its **main part**.
On a connected layer the entire
side is its main part. Two isolates cost at least six edges relative
to the planar bound. Two components of order at least three also cost
at least six. A separate edge costs five, so it can occur only on A
and leaves both its main parts triangulated. Otherwise the small
component is a single isolate, costing three. The remaining deficits
are at most two in total on A and one on B if it has order at least
eleven.

If B is a pair without an edge, minimum degree gives t ≥ 18 while
b = 0 gives t ≤ 17. If the pair is adjacent it needs at least sixteen
cross edges. Adding the two vertices to the main parts of A allows
at most 6 + 6 − 1 edges to those parts plus the sum of their deficits.
The subtraction counts the edge within B. If the small component of A
has order s = 1 or 2 it permits at most 2s further contacts, while the
sum of the main deficits is two or zero respectively. Thus at most
fifteen cross edges are possible in either case.

Hence both sides split in just one layer each, with isolate w on B.

Let αᵢ,βᵢ be the deficits of the respective main parts relative to
their individual planar bounds. In each main part mark the face
containing the opposite main part. Call the boundary walks Fᵢ on A
and Hᵢ on B. By Euler's formula their lengths are at most 3 + αᵢ
and 3 + βᵢ. Each Hᵢ is a triangle or quadrilateral. We use the
[empty-disc estimate](GENERAL.md#when-every-vertex-of-b-is-touched)
for cross edges from k positions on Fᵢ to B's main part,

```text
edges ≤ 3 + βᵢ + k.
```

For repeated vertices use one copy per retained position as in
[the position argument](CUT.md#counting-boundary-positions). For one
vertex alone the sharper bound is 3 + βᵢ. All bounds also hold with
sides exchanged.

## Excluding three by seven

Such a rectangle requires t = 21, so both whole layers are
triangulations. Freeze the side supplying seven classes. The only
active classes there are those seven, each of load three, where
load counts incident cross edges. Hall's theorem leaves the same
obstruction for every coloring of the opposite side, which must
therefore have just three active classes in every coloring.

In the split layer of that opposite side choose a vertex of its small
component and three distinct vertices on its marked main face.
They all have cross edges. Indeed the small component has internal
degrees at most one there, while a triangulation has minimum degree
at least three. Every marked boundary edge has a triangular face on
the marked side whose third vertex lies across the cut. Otherwise
the triangle would already be a face of the main part or would join
its two components. Delete the other side and add a triangle at the
three chosen corners through the face. Place the chosen small-component
vertex inside and join it to all three, retaining its pendant neighbor
if present. A coloring of the smaller biplanar graph forces four
active classes, a contradiction.

## A fixed coloring of B

After temporarily deleting A, put w in the marked face in its layer
and join it to every corner. In the other layer of B add a diagonal
if the marked face is quadrilateral. Take a nine-coloring of this
smaller biplanar graph. Use its partition on the original B.

In each layer, a B class touches at most 3 + αᵢ vertices of the main
part of A. Indeed its sources lie within a connected piece, either
w alone or B's main part, by the added star. Contract that piece.

There is also a bound for **two** B classes, counting a neighbor of
both once for each class. Unless the two classes alternate around a
marked quadrilateral, contract disjoint arcs as in
[the terminal argument](CUT.md#reserving-colors-for-heavy-classes).
In the connected layer we may use adjacent terminals, allowing at
most 5 + αᵢ contacts with the main part of A. In the split layer use
separate terminals, with w on its own when needed, allowing at most
6 + αᵢ. The diagonal excludes alternation in the connected layer.

## A separate edge on A

Number layers so the separate edge is in layer one. Here α₁ = α₂ = 0.
Every B class touches at most eight A vertices, allowing the two
extra endpoints. Two B classes cannot each touch eight, as they
would each need three in the connected layer of B, where together
they have at most five. This conclusion allows either ordering of
the split layers.

Among the three vertices of F₁ choose t₀ with the fewest layer-one
edges to the main part of B. Similarly choose z among the endpoints
of the separate edge. Write f and g for their respective counts.
Adding the triangle or the separate edge to the main part of B gives

```text
3f ≤ 6 + β₁,      2g ≤ 5 + β₁.
```

Thus f ≤ 2 and g ≤ 2 unless β₁ = 1, when g ≤ 3. After deleting B,
put the other endpoint inside F₁ and join it to all three corners.
Put z inside the new triangle avoiding t₀ and join it to its corners.
Color this smaller graph. Only the class W of z can now use two
sources in layer one, namely z and possibly t₀. In layer two every
class uses at most one corner of the triangle F₂.

Every class other than W thus touches at most 6 + β₁ + β₂ ≤ 7 main
vertices of B, plus possibly w. If one reaches eight, it needs the
full 3 + βᵢ in both layers. In layer two its source and W's possible
source are adjacent, so W can then reach at most two main vertices
there by the two-vertex bound. For W also to reach eight we need
f + g ≥ 5. This forces β₁ = 1, f = 2 and g = 3. But then no first-layer
source has four contacts. The triangle total is at most seven and
the pair total at most six. If two classes other than W both reached
eight the same layer-two bound would already contradict this.

Only W meeting all nine colors remains possible. It needs at least
eight main vertices, forcing f = 2, g = 2 + β₁, β₁ + β₂ = 1, and
3 + β₂ main contacts in layer two. Only one corner of F₂ can attain
that last count by the adjacent-pair bound. The neighbors on the
main part in layer one from z and t₀ must be distinct.

The main face on B containing F₁ must be triangular. This is immediate
when β₁ = 0. When β₁ = 1 the separate edge has six contacts to the
main part and must occupy the unique quadrilateral. Indeed each
endpoint sees three distinct vertices, and on a triangle two such
vertices on the same side are impossible by the planar bound after
retaining their joining edge. If F₁ lay in that same quadrilateral,
W could not reach five distinct main vertices in layer one.

Consequently each corner of F₁ has exactly two contacts there. The
upper bound of six on their total follows by retaining the two
triangles and their cross edges. Their three pairs of neighbors are
different. Indeed the two triangles and six cross edges form a
triangulation. Along the facing B triangle
each of its three edges has an incident triangle with third vertex
on F₁, giving the three different pairs.

Repeat the augmentation for each choice of t₀ with the same z and
fixed coloring of B. To meet all nine colors W needs the same two
missing colors from t₀ each time. All its other contacts are fixed,
namely the main contacts of z, those of the unique corner in layer
two and w. Different pairs on a triangle have different color sets,
giving the contradiction.

## Isolates on both sides

Now let z be A's isolate. Each B class touches at most nine A vertices,
namely at most 6 + α₁ + α₂ ≤ 8 main vertices and possibly z in its
split layer. Call a B class large if it touches at least eight
distinct A vertices. There can be at most two.

### Two large classes

If there are two, they need at least fourteen main contacts between
them. The two-terminal bounds give at most 11 + α₁ + α₂ ≤ 13 unless
the classes C,D alternate around a quadrilateral in B's split layer.
For this paragraph number that layer first. The empty-disc estimate
on four corners in layer one and two in layer two gives at most
14 main edges, so equality holds. Both classes have seven distinct
main contacts plus z. They see the same eight colors in **every**
coloring of A. Indeed B has at most seven active classes, since C,D
use at least sixteen of the 21 available cross edges. There are no
other possible Hall obstructions. Thus in every A coloring each of
the eight classes met by C,D has at least two edges and at most seven, and
any remaining class has at most five. No A coloring can supply a
one-by-nine or two-by-eight obstruction against any new B partition.

As in [the quadrilateral calculation](CUT.md#equality-on-the-quadrilateral),
each corner of H₁ sends at least two edges to the main part of A.
Indeed equality after adding the quadrilateral and a diagonal on its
empty side gives a triangulation. A single contact would duplicate a
neighbor at the two adjacent corners of the same class. Write P ≤ Q
for the two first-layer totals and U,V for the second-layer totals.
Then

```text
4 ≤ P ≤ Q,    P + Q = 7 + α₁ ≤ 9,    U = 7 − P,    V = 7 − Q.
```

Thus P = 4, Q ≤ 5, U = 3 and V is two or three. The third corner
of H₂ has at most one main contact. Adding it back to the saturated
drawing with the two used corners already requires two edges to
them. Similarly w has at most three first-layer main contacts by
adding it back on the side of H₁ containing the main part of A.

Replace the star at w with the diagonal between the two Q corners
and put w inside the resulting triangle that avoids a chosen P
corner v, joined to the three corners. If w and v receive distinct
colors, w's class has at most six main contacts. Two other large
classes cannot coexist, by the two-terminal bounds and the diagonal.
A single large class can always be made to miss a color on A. In
each layer contract its connected source piece to one terminal,
retaining contacts to A's main part. Add z next to the terminal
in A's split layer, where it is otherwise isolated. A coloring of
this smaller graph gives the required omission. As shown above
there is no reverse obstruction from A.

Thus w and v must share a class. Every other class has at most one
corner in each layer and hence at most six main contacts. The shared
class has at most 2 + 3 + 3 = 8 main contacts. It must meet all nine
colors, so it uses z and full equality in these three counts. The
two choices of v are both possible. Fix any A coloring. The original
C,D see the same eight colors, one at z and seven at main contacts.
If Q = 4 their layer-one contacts coincide, since the four triangles
on the main side of the quadrilateral edges give four distinct common
neighbors. So U,V then have identical palettes. When Q = 5 only U
can give three colors. Thus each choice of v omits a different pair
from the original seven main colors. The three edges from w must
supply both disjoint pairs and the ninth color, impossible.

### No large class on B

Return to the original B partition and number A's split layer first.
Augment A by placing z inside the marked face at F₁ and joining it
to all its corners. Each A class now has at most 6 + β₁ + β₂ ≤ 7 main
contacts and possibly w. We check that two classes cannot reach eight.

If F₂ is a quadrilateral add a diagonal before coloring. If it is
a triangle or a quadrilateral, at least one of two classes reaching
eight would need to obtain all 3 + β₂ main contacts from one vertex
x there. Adding x to B's main part makes a triangulation. The
remaining corners of F₂ are connected along the boundary avoiding x,
in a triangular face incident to x. Thus the other class can reach
at most two main vertices, impossible.

If F₂ has length five then α₁ = 0. The first-layer triangle and
the added star allow at most one first-layer source per class.
Two classes reaching eight require 6 + 2β₁ ≤ 6 + β₁ in that layer,
so β₁ = 0 and β₂ = 1. Each needs four second-layer contacts. If
the walk repeats a vertex it is a triangle with a pendant edge.
Join the pendant vertex to the two other triangle vertices, making
a K₄. Two classes then use at most three positions, which send at
most 3 + 1 + 3 = 7 edges by the empty-disc bound. For a simple
pentagon instead triangulate by a fan centered at the corner with
the most main contacts. Two classes together with that corner can
use at most three positions if one is its color. Otherwise they
omit it. The total number of edges is at most nine, leaving at
most ⌊4·9/5⌋ = 7 away from the center. Again eight are impossible.

### One large class C on B

If C touches only eight A vertices, the same A augmentation suffices.
Otherwise C touches z in A's split layer and the full 3 + αᵢ main
vertices in each layer. Contract its source piece to a terminal T
in each layer, retaining these contacts with the main parts. In layer
one place z next to T, joining them. A coloring of the resulting
smaller graph makes C miss a color. A reverse two-by-eight rectangle
is impossible because C uses at least nine edges and any such
rectangle requires at least fourteen more at other B classes.

Only a class of A meeting all nine B colors can now obstruct the
matching. This class must contain z and also obtain some B color
other than C from F₁ at a vertex of B's first main part. Without
z it can meet at most eight vertices by contracting the main parts.
Without the extra first-layer color it reaches at most 3 + β₁ main
vertices from z and 3 + β₂ in layer two, plus w. Those eight or
fewer vertices already include one in C because z itself meets C.
Likewise z must lie in a different face of the main part of B from
the main part of A, since otherwise all contacts use at most the
two marked B walks plus w.

The C sources of contacts on F₁'s side, meaning the vertices in B
sending C edges to the first main part of A, cannot include two
corners of H₁. If so H₁ is a quadrilateral and the different face
containing z and the marked face in layer two are triangles. At most
two colors other than C come from H₁ and two more from the face
containing z. Indeed w cannot supply C at z in layer one, since if
isolated there the added star separates it from the C corners of H₁.
The second triangle plus the possible extra w supply at most three
other colors together, since C has a main contact in layer two.
This leaves at most seven other colors.

Thus a single vertex x of B sends all first-layer C contacts to the
main part of A. Keep x itself as T. The first main part of A with
T is a triangulation by equality. If x is in the main part of B,
that part minus x is connected, since β₁ ≤ 1. It lies in a triangle
incident to T. The only first-layer contacts from F₁ to other colors
in B's main part can therefore come from the other two vertices of
this triangle. Place z inside it, joining z to all three vertices
in the auxiliary graph. This blocks both sources for z's class.
Here w, when isolated in layer one, was already allowed separately
in the preceding contact count. More precisely, if no other main
color comes from F₁, the remaining sources z, the second layer and
possibly w together supply at most eight colors **including C**.

The same blocking argument works if x is the isolate w and the main
part of B lies in a triangle incident to T. If instead that triangle
is disjoint from T, then w and the main part of B were in different
faces of the first main part of A. In particular zw is absent in layer one. Such
an edge would give a path from z through w to the first main part of
A avoiding the first main part of B, contrary to the separation at z.

All nine colors must now be seen among the two different face walks
in the first main part of B and the marked walk in layer two. Indeed
w itself in layer one adds only C, already seen by z. The color C
occurs both on the first-layer face containing z and on the second
marked walk, by the full main contact count. The three lengths total
at most 9 + β₁ + β₂ by Euler's formula. Hence β₁ + β₂ = 1 and b = 4.

## The separated faces

Retain the last configuration. Write W for the first-layer face
boundary of the main part of A containing w, and Z for its counterpart
in B containing z. They differ from F₁ and H₁ respectively.
Write A₀ for the coloring obtained with terminal T adjacent to z,
and B₀ for the original coloring in which w was placed at H₁.
In A₀ the class D of z meets all nine colors of B₀.

### Two full fans

The three walks Z, H₁ and H₂ in B₀ have total length ten and display
all nine colors, with C on Z and H₂. Thus C occurs exactly once on
each of those two walks, and the eight other positions have distinct
colors different from C. In particular there is just one source h
on H₂ for the second-layer contacts of C.

With w added to the first main part of A the layer triangulates.
Therefore W has 3 + α₁ distinct vertices, all adjacent to w.
F₁ is a triangle, since it lies away from the added vertex. Similarly,
adding h with its 3 + α₂ edges to A in layer two gives a triangulation.
F₂ has 3 + α₂ distinct vertices, all adjacent to h. The sets

```text
W,     F₂,     {z}
```

are disjoint, with nine vertices in total, exactly the neighbors of
C across the cut. In particular z has no second-layer cross edge.
In layer two the graph B minus h is connected, since a cut vertex
would cost at least two edges relative to triangulation. It occupies
a single triangular face incident to h in the drawing of A plus h.
Thus **all second-layer sources except h together touch at most two
vertices of A**.

### Change the coloring on A

Use the augmentation of [the no-large-class case](#no-large-class-on-b)
to get A₁′, with z joined to F₁ in the first layer and the prescribed
extra edges in the second. In that argument the bound on A classes
uses only the drawing and the A coloring. No A class touches nine B
vertices, and no two touch eight each. These bounds apply against
every B coloring.

Compare A₁′ with B₀. Since C was the sole large class and the
three-by-seven case was excluded, C must meet all nine colors.
Consequently the nine vertices displayed above have distinct colors
in A₁′. In particular W and F₂ account for the eight colors other
than that of z, and F₁ avoids the color of z by construction.

### Move w to Z

In the first layer of B place w inside Z and join it to all its
corners. If H₁ is a quadrilateral add a diagonal inside its face,
which is different from Z. Keep the second layer unchanged. Take a coloring B₁′
by minimality. Write X for the class of w and Y for the class
of h in this coloring. Against A₁′ we have the following bounds.

* X misses the color of z. It cannot reach z in layer one since
  no vertex on Z is in X. All other contacts are in W, F₁ or F₂.
* A class other than X and Y has contacts only at z, on the triangle
  F₁, and on at most two vertices of F₂. It meets at most six colors.
* If X and Y are different, Y has contacts only at z, on F₁ and on F₂.

The first two bounds immediately force X and Y to be different,
since a one-by-nine or two-by-eight obstruction is needed on B.
If both classes met the same eight colors, these colors would
omit the color of z. Y would have to obtain every color of W from
F₁, since F₂ has none of those colors. Thus W has size three
and its colors exhaust F₁. But X can then reach only those three
colors and at most two more on F₂, impossible.

It follows that Y meets all nine colors. This needs all three
vertices of F₁, all five possible vertices of F₂ and z. Hence
α₂ = 2 and α₁ = 0. The class Y occurs on **each** of H₁, H₂ and Z,
by the locations of the edges to F₁, F₂ and z respectively.

### Reserve a color for Y

The class X now touches at most seven vertices of A. To see this,
consider just the edges from H₁ to F₁. The sources of X and Y do
not alternate on H₁ because of the added diagonal when necessary.
If X uses H₁, contract two disjoint arcs containing the two sets of
sources, keeping an edge between them. On the A side keep the
triangle F₁. Planarity on five vertices permits at most five edges
from the terminals to F₁, and Y already uses three. Thus X touches
at most two vertices via H₁, at most three via w in layer one and
at most two in layer two. It has no edge to z. All other classes
except Y touch at most six vertices.

Choose a corner g of F₁ with at most one edge to vertices of H₁
outside Y. Such a corner exists since the two boundaries support
at most 6 + β₁ ≤ 7 cross edges, at least three used by Y. Construct
a new smaller graph on A plus a terminal R. In the first layer
put R inside F₁ and join it to the three corners. Put z inside the
triangle bounded by R and the two corners other than g, joining z
to all three. This is possible since z was isolated in this layer.
In the second layer use the fan of h for R, joining it to all of F₂.
By minimality take a nine-coloring and restrict it to A. Y cannot
meet the color of R since R is adjacent to every neighbor of Y.

Compare this coloring with B₁′. Only Y on B could meet eight colors,
and it misses at least one. Two A classes cannot each meet the same
eight B colors because Y uses at least nine edges, leaving at most
twelve in place of the fourteen needed outside Y. The three-by-seven
obstruction was excluded above.

Finally an A class without z can touch only H₁, H₂ and w, at most
eight vertices. The class of z has access to Z and H₂, which together
supply at most six colors. Their total length is at most seven, and
both include Y. Besides w, the only other possible sources are the
contacts from F₁ to H₁. Only g can share the color of z there, and
it adds at most one color outside Y. This gives at most eight colors
again. Thus the matching exists, a contradiction.

This excludes the case with both sides disconnected in some layer.
It leaves the cuts where just one side is disconnected to analyze
separately.

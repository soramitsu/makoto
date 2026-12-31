# A cut obstruction in a smallest Earth–Moon counterexample

**Proposed theorem.** Suppose G has the fewest vertices among finite simple
biplanar graphs requiring more than nine colors. In every partition of
its vertices into two sides with at least two vertices each, **some
side of order n induces at most 6n − 17 edges**. Here a biplanar graph
has an edge partition into two planar graphs on the same vertex set.

The sides can have any chromatic numbers. The theorem uses the minimality
of the **whole** graph among biplanar graphs. It complements the
[coupling result for nine-critical sides](GENERAL.md), where the whole
graph need not be minimal.

The proof is by hand. It leaves open whether such a counterexample
exists and makes no priority claim.

**Consequence for the size of a cut.** If G has 6|V(G)| − 12 − δ edges,
every cut with at least three vertices on each side has at least
**17 − δ** edges. In particular it needs at least seventeen when both
layers are triangulations. For a side of order two the direct minimum
degree bound gives at least sixteen cross edges.

## Two terminal contractions

Every biplanar graph on fewer vertices is nine-colorable. In particular,
delete a vertex of G and then give it a fresh color to see that G itself
requires exactly ten colors.

Fix an edge partition into two planar layers and a vertex partition
into sides A and B of order at least two. Call edges between sides
cross edges and let t be their number. G has minimum degree at least
nine, since otherwise a coloring after a vertex deletion extends greedily.

First consider A of order n and size e, assuming B has at least
6|B| − 16 edges. Summing degrees in A and bounding the total size of G
by 6|V(G)| − 12 gives

```text
9n − 2e ≤ t ≤ 6n + 4 − e,     so e ≥ 3n − 4.
```

This is impossible for n = 2 or 3. The lower bound on t itself gives
sixteen for n = 2 even without the density assumption on B.

From now on both sides have order at least three. The deficit a of A
is 6|A| − 12 minus its internal edge count. Write aᵢ for
3|A| − 6 minus its edge count in layer i, and define b and bᵢ similarly
for B. The planar edge bound in each layer gives

```text
a = a₁ + a₂ ≥ 0,     b = b₁ + b₂ ≥ 0,     t ≤ 12 + a + b.
```

In fact t = 12 + a + b − δ by subtraction. Once we show that at least
one deficit is at least five, the stated cut bound follows.

We will rule out a,b ≤ 4. Under these bounds t ≤ 20 and both sides
have order at least eleven. Indeed order three is excluded above and
orders four through nine have too few possible edges by the complete
graph bound. Even order ten is
impossible, since 44 edges give a K₉, excluded by
[Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).

**First suppose both sides are connected in both layers.**
Contract A to one terminal in each layer, identifying the two copies of
the terminal. Discard loops and repeated edges, keeping every adjacency.
The resulting graph is smaller and biplanar. Restrict a nine-coloring
to B. Its color classes, padded with empty classes to a total of nine,
include at least one **inactive** class, meaning a class incident to no
cross edge in G. Indeed no neighbor of A uses the terminal color.
Independently contract B to obtain such a partition on A as well.

Match classes on opposite sides, allowing a pair exactly when no cross
edge joins it. A perfect matching gives G nine colors. By
[Hall's theorem](https://doi.org/10.1016/j.ejc.2011.01.009), failure
requires r classes each meeting all of some 10 − r classes on the other
side, where meeting means having at least one joining edge. This needs
at least r(10 − r) cross edges. Inactive classes exclude 1 by 9 and
9 by 1. In particular t ≥ 16.

Suppose henceforth that t ≤ 20. Up to exchange there must be **two
classes on B each meeting eight classes on A**. Those eight are exactly
the active classes on A. Each has at least two cross edges and at most
20 − 2·7 = 6.

**Freeze this partition on A.** In every nine-coloring of B, even one
with no inactive class, two B classes must still each meet all eight
active A classes. Indeed the inactive A class and the bound of six per
A class exclude every other Hall obstruction.

## Counting boundary positions

In each layer i the connected drawing of B lies in a single face of A.
The sum over faces of boundary length minus three is aᵢ by Euler's
formula, counting each appearance of an edge along a face. Every face
has length at least three since A is simple, connected and of order at
least three. Thus the face containing B has length at most 3 + aᵢ.

Use **positions** along this face walk. An appearance of a cut vertex
between two consecutive edge sides counts as one position. At a leaf
the two sides can belong to the same edge. Each cross edge leaves A at
one such position. Counts in the two layers are separate.

Here is a way to see the geometry, also for repeated vertices. Work on
the sphere and thicken the drawing of A slightly using small discs at
vertices and thin strips along edges. A boundary circle facing B traces
the walk in its order. Each position has a short arc through which its
cross edges leave, in a consecutive group. Take the thickening small
enough that B lies outside it and the edges cross its boundary only at
their starts. This is possible in a polygonal drawing of the finite
plane graph. If we keep cross edges from distinct vertices each at just
one position, delete A, and discard the other cross edges, we may place
each retained starting vertex at its arc on the circle. Join its edges
to it in their previous order locally. B and these edges lie on one
side of the circle. The other disc is free for new edges between the
retained starting vertices.

There are at most 6 + a positions available in total. The eight active
A classes each use at least one. Let rᵢ count the classes using **exactly
one position in total**, with that position in layer i. Counting at
least twice for every other active class gives

```text
r₁ + r₂ ≥ 16 − (6 + a) = 10 − a.
```

Each of the rᵢ classes sends all its cross edges from a single vertex
and in layer i only. Those vertices are distinct and each has at least
two distinct B neighbors there.

## The star argument

Fix layer i and write r = rᵢ. Suppose one of the r classes has exactly
two cross edges, with endpoints u and v in B. In **every** nine-coloring
of B, the two classes required by the frozen partition must be the
colors of u and v, which must be different.

In this layer contract A onto u, using the edge to u and connectivity
inside A. In the other layer delete A. This gives a smaller biplanar
graph on B containing all its edges and joining u to every other B
vertex that had a cross edge in layer i. It is a star obtained by
contraction, so even repeated vertices on the boundary of a face of B
cause no problem. Discard duplicate edges. In a nine-coloring of this
graph, u is the only endpoint of a layer-i cross edge in B with its
color. Thus all r selected vertices of A must be adjacent to u. Repeat
the argument with v, using a separate coloring, to force adjacency of
all r to v.

It follows that r ≤ 2. Otherwise keep three such vertices and their six
edges to u,v. Add a triangle on the three vertices through the empty
disc described above. Inside B retain a path from u to v by connectivity
and contract it to an edge. This would give a planar K₅, exceeding the
planar edge bound.

If there is no class with exactly two cross edges, every selected vertex
has at least three. When r ≥ 3 keep B and these cross edges, adding a
polygon and triangulating it through the empty disc. There are now at
least

```text
(3|B| − 6 − bᵢ) + 3r + (2r − 3)
```

edges on |B| + r vertices in this layer. The planar bound gives 2r ≤ 3 + bᵢ.
Combining both cases,

```text
rᵢ ≤ max(2, floor((3 + bᵢ)/2)).
```

If b ≤ 4, at most one layer can have bᵢ ≥ 3 and neither can have bᵢ ≥ 5.
Thus r₁ + r₂ ≤ 5. If a ≤ 4 we needed at least six, a contradiction.
This proves the connected case since the two deficit bounds imply t ≤ 20.

## Quantitative form

For any cut with the four connectivity assumptions and t ≤ 20, one
orientation of its sides must satisfy

```text
10 − a ≤ max(2, floor((3 + b₁)/2)) + max(2, floor((3 + b₂)/2)).
```

This can be used with the actual layer deficits. For example, if one
side has deficit at most two, the other may have deficit five and the
inequality still fails in both orientations. A side of deficit at most
one has at most seven positions and thus cannot supply the eight
classes. It could still supply the two. This is why an application
must check both orientations.

## The first 21-edge case

Here is a further restriction when **both sides are connected in both
layers**. Retain minimality of G. Suppose t = 21, a + b = 9 and a ≤ 5.
There is no pair of nine-colorings in which three classes of B each
meet all of the same seven classes of A. This assertion is directional.
If both deficits are at most five it applies in either direction.

For a contradiction, freeze such a coloring of A. The rectangle uses
all 21 cross edges. The seven classes are the only active classes and
each has load three. For any nine-coloring of B, matching must still
fail, and the only possible obstruction has the same seven classes
of A meeting three classes of B. Indeed A has too few active classes
to supply eight or nine, and no class of A has more than three edges.
Consequently **exactly three B classes are active in every coloring**.

The seven classes use at most 6 + a ≤ 11 positions, so at least
14 − 11 = 3 classes use just one position each. Two of these occur
in the same layer i, at distinct vertices x and y. For any B endpoint
w of a layer-i cross edge, contract A onto w in that layer and delete
A in the other layer. As in the star argument, a coloring of the
resulting smaller graph makes w unique in its color among those
endpoints. Both x and y must see that color in layer i. Thus **every**
such w is adjacent to both x and y. There are exactly three such
vertices since x has exactly three cross edges, all in this layer.

The count t = 12 + a + b forces equality in both planar edge bounds
for the whole graph. Thus each layer is a triangulation. In layer i
every vertex on the boundary of the face of B containing A has an
edge to A. In fact the triangle incident to each boundary edge on the
side of that face must have its third vertex in A. Otherwise its three
edges would already belong to B and its empty interior would be a
face of B containing no A. All contacts are on that boundary, which
therefore has exactly three distinct vertices.

A face of a connected simple plane graph of order at least four on
only three distinct boundary vertices must be a triangle. In a tree
the unique face visits every vertex. Otherwise each face boundary
contains a cycle, as can also be seen by deleting bridges. Here this
cycle already uses all three vertices, leaving no possible extra edge
on the boundary. Retain the triangle, the six edges to x and y and
a simple path inside A joining x to y. Contracting all but one edge
of the path produces a planar K₅, a contradiction.

This excludes the three-by-seven obstruction under the stated
conditions. The [connected cut argument](CONNECTED.md) treats
the two-by-eight obstruction with deficits five and four in both
directions, using [the boundary analysis](BOUNDARY.md) and its
[seven-position continuation](FOUR.md).

## One side splits

Keep a,b ≤ 4 and suppose B is connected in both layers while A is
disconnected in at least one.

By the [split calculation](GENERAL.md#splits-in-the-planar-layers),
in the first layer of A there is one isolate z, and A minus z is
connected there. In the second layer A is connected. The faces of
the first layer of A minus z and the second layer of A are triangles,
with at most one quadrilateral in total. Call the two face boundaries
containing B in these respective drawings F and H. All cross edges
start at vertices of F or at z in layer one and at vertices of H in
layer two. Thus every A partition has at most eight active classes.

First, for **any** partition of A, a Hall failure with two classes
of B meeting eight of A is impossible. Otherwise freeze the A
partition as before. The eight classes require all eight available
positions, so the vertices of F and H yield seven classes using just
one position each. The star argument applies to these seven. In
layer one use only A minus z in the contraction onto u or v, deleting
z. It is enough that all B endpoints from F other than the center
avoid its color. The same bound of five in total applies to F and H,
a contradiction.

For an A class call its number of cross edges its load, and call it
heavy if its load is at least eight. At most two classes can be heavy.
Henceforth only Hall obstructions supplied by those classes of A
are possible.

### Reserving colors for heavy classes

Suppose we have an A coloring in which, in the first layer, the class
of z contains no vertex of F. Suppose also that on neither F nor H
do two heavy classes occupy all four vertices of a quadrilateral in
alternating order. Then the heavy classes can each reserve a different
available color on B.

Indeed, in each layer replace the source vertices of the cross edges
of a heavy class by a single terminal. On a boundary cycle of length
three or four we can contract disjoint arcs containing the positions
of the respective heavy classes, discarding all irrelevant edges first.
The only way two sets of positions would interlace is the excluded
alternation. Use z separately in layer one if its class is heavy.
An absent terminal can be added as an isolated vertex. If there are
two terminals, make them adjacent in layer two. When both use H the
arcs can be extended up to a separating cycle edge. When one or both
are absent, add a pendant edge or an isolated edge instead.

The resulting graph on B with at most two terminals is smaller and
biplanar. A nine-coloring gives each terminal a color missed by the
contacts of its class. Two terminals have distinct colors. Thus no
heavy class meets nine opposite classes, and no two both meet the
same eight. This rules out the remaining Hall obstructions.

Delete B and in layer one draw edges from the isolate z to all corners
of F, placing z inside the face. In layer two draw a diagonal in H if
it is a quadrilateral. Keep a single copy of any duplicate adjacency.
Color the resulting smaller biplanar graph with nine colors. The
terminal argument applies unless **F is a quadrilateral with two
alternating heavy classes C and D**, neither containing z.

### Equality on the quadrilateral

Consider that remaining coloring. The cycle H is a triangle. The
classes C,D use four positions on F and at most two on H. By the
empty-disc bound in [the coupling proof](GENERAL.md#when-every-vertex-of-b-is-touched),
k positions in layer i send at most 3 + bᵢ + k edges to B. Consequently

```text
16 ≤ load(C) + load(D) ≤ 6 + b + 4 + 2 ≤ 16.
```

All bounds are equalities. The two classes have eight edges each
and use two vertices on H, one per class. For **every** coloring of
B they must both meet precisely the same eight B colors, or the
matching would exist. In particular each class has eight distinct
neighbors in B.

The four first-layer corners each have at least two cross edges.
To see this, keep the edges of B in layer one, the four corners and
their cross edges. Add the quadrilateral and one diagonal through
the empty disc. Equality in the bound gives a plane triangulation.
On the side of the quadrilateral containing B, each boundary edge
borders a triangle with third vertex in B. There is no diagonal on
that side. A corner with only one cross edge would force its two
adjacent corners to share that B endpoint. They belong to the same
class, which has eight distinct neighbors on eight edges. This is
impossible. Also z has at most three first-layer cross edges. Indeed
if it has any, z lies on the side containing B, so these edges can be
retained when adding the diagonal on the other side. Adding one vertex
to the triangulation allows at most three edges.

Write P and Q for the first-layer loads of C and D, exchanging names
so P ≤ Q. The loads of their vertices on H in layer two are
U = 8 − P and V = 8 − Q. Then

```text
4 ≤ P ≤ Q,     P + Q = 7 + b₁ ≤ 11,     P ≤ 5.
```

One C corner v of F therefore has first-layer load two. Start afresh
from the original A, replacing the four added edges from z. In
layer one draw the diagonal joining the two D corners and put z in the
triangle avoiding v, joined to its three corners. This is again a
smaller biplanar graph. If the
new coloring separates z from v, the terminal argument applies, since
the diagonal prevents alternation. Hence z and v share a new class W
that contains no other corner of F.

Every other new class contains at most one first-layer corner and
at most one vertex of H. The first assertion follows because only
the two former C corners could still share a class, and one is in W.
There are two points to check about the new loads.

* If W has load below eight, the terminal argument still works. The
  heavy classes all avoid z, their first-layer contacts lie on F and
  they can be contracted as disjoint arcs. The diagonal prevents
  alternation.
* Suppose W has load at least eight. It must use one of the two
  positive positions of H belonging originally to C and D. Otherwise
  it uses at most two edges at v in layer one and the edges outside
  the original C and D, of which there are at most four. If W uses
  such a position, z contributes no second-layer edges. In fact z
  cannot be that vertex and the vertices of H form a triangle. Thus
  W has load at most 3 + 2 + U. The third vertex of H sends at most
  4 − d₁(z) edges, where d₁(z) counts the first-layer edges from z
  to B. Those two groups of edges lie outside the original C,D.

  No other class reaches eight in this case. The largest first-layer
  load of any corner is at most Q − 2. If W uses U, the remaining V
  gives at most Q − 2 + V = 6 with any single corner. If W uses V,
  it needs V ≥ 3, hence Q ≤ 5 and even Q − 2 + U ≤ 7. For the third
  vertex of H, W needs d₁(z) ≥ 2 since U ≤ 4. Thus the third vertex
  sends at most two edges in layer two, and Q ≤ 7 since V is positive.
  It too gives at most seven with a single corner.

Only W can now obstruct the matching, and only by meeting all nine
colors. This requires d₁(z) = 3, P = 4, and a second-layer contribution
of four. In particular **both** C corners have load two in layer one,
so the same argument applies whichever of them is v.

Fix any nine-coloring of B throughout these two choices. If Q > 4
the contribution of four must be U. If Q = 4 the two contributions
U,V meet identical sets of four colors. Indeed the four edges of F
have four different third vertices in their triangles on the B side.
Consecutive ones must differ by distinctness of the eight neighbors
in each class, and so must opposite ones. These are all four
first-layer neighbors of both classes, so their remaining colors
agree too.

For each choice of v, the edges of v and the four second-layer edges
therefore meet precisely the original C palette except for the two
colors of the opposite C corner. For W to meet all nine, the three
edges from z must supply these two omitted colors and the ninth.
The two choices omit disjoint pairs. The same three edges cannot
supply five distinct colors. This proves the one-split assertion.

## Both sides split

We may have the isolates in the same layer or in different layers.
In each layer of each side call the graph remaining after removing the
isolate, **only if present in that layer**, the main part. It is
connected, and its two deficits on a side sum to at most one by the
split calculation. In each main part mark the face containing the
opposite main part.

Color each side separately, after deleting the opposite side and
augmenting as follows. In its layer with an isolate, put that vertex
inside the marked face and join it to every corner. In the connected
layer add a diagonal if the marked face is a quadrilateral. As before,
these smaller graphs have nine-colorings. Keep the resulting partitions
on both sides.

Number the layers so A has isolate z in layer one. Let βᵢ be the
deficits of the main parts of B. Each A class touches at most
3 + βᵢ vertices of the main part of B in layer i. In layer two this
follows by contracting A to one terminal. In layer one the edges of
the class to the opposite main part come either from z or from the
main part of A. They cannot come from both because of the added star.
Contract the relevant connected piece and apply the same planar bound.

Allowing also the isolate of B in its disconnected layer, a class thus
touches at most 7 + β₁ + β₂ ≤ 8 vertices of B. This is symmetric, so
1 by 9 is excluded. Exchange the names of sides and layers if necessary
so two A classes C,D each meet eight B classes. Then β₁ + β₂ = 1 and
each of C,D must reach the full 3 + βᵢ vertices in each main part of B
in the corresponding layer.

In layer two let k be the number of corners of A used by the cross
edges from C,D to the main part of B. There are at most three by the
added diagonal in case of a quadrilateral. The empty-disc edge bound
gives

```text
6 + 2β₂ ≤ 3 + β₂ + k ≤ 6 + β₂.
```

Thus β₂ = 0 and k = 3. Two classes cannot use all three corners of
a triangle, so the marked face on A in layer two is a quadrilateral.
This leaves only triangles in the first main part of A. The added
star there guarantees that each of C and D sends edges to the first
main part of B from at most one vertex. Each needs four such edges
since β₁ = 1. But adding two vertices to that planar main part allows
at most 6 + β₁ = 7 edges. This contradiction completes the last case.

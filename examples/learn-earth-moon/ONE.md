# Cuts with a split on only one side

Take a smallest counterexample as in [the cut argument](CUT.md),
with both sides of order at least three. Let A have a disconnected
layer and B be connected in both. Let a and b denote the deficits
of A and B. Take a,b ≤ 5 and a + b ≤ 9.

## Completion and notation

For a side of order three the cut needs at least 21 edges, with
equality only for a triangle, which would instead give deficit three
and t ≤ 20. Orders four through nine cannot attain the required
internal edge count by the complete graph bound. Thus both sides
have order at least ten.

Complete both layers to triangulations independently, as in the
[connected proof](CONNECTED.md#why-it-suffices-to-treat-triangulations).
If A becomes connected in both layers, the connected proof applies.
Otherwise each side still has its specified connectivity properties.
Use a,b henceforth for the completed deficits, counting copies in
the two layers separately. They have not increased. Thus

```text
t = 12 + a + b ≤ 21.
```

For a disconnected layer of A, the only possible small components
are a single isolate z, costing three edges, or a single separate
edge, costing five. The calculation is in the
[component argument](BOTH.md#components-and-notation). This is
layer one. A in layer two is connected. Let F be the marked boundary
walk of the main part of A in layer one and H that of A in layer two.
They face B. With an isolate their lengths total 6 + a − 3 ≤ 8.
With a separate edge they are both triangles.

In each layer each face of B containing vertices of A contains
**exactly one component of A**. To see this, the triangles in the face
are connected by crossings of their common sides. Join interior
points by a path in the open face avoiding vertices, crossing edges
transversely. No crossed edge has both endpoints in B, since
the layer on B is induced. Each triangle therefore contains a vertex
in A, and adjacent triangles in the face share at least one such
vertex. This proves the assertion even with repeated vertices on the
boundary. In particular the two components in layer one occupy
different faces. Conversely each marked face of the main part of
A has a cross edge at each position. Its boundary edges on this
side have a third vertex in B in their incident triangles. The same
argument holds for H and each occupied B face. All unoccupied faces
are triangles, giving the stated lengths by Euler's formula.

Write 3+i, 3+j and 3+k for the respective lengths on B opposite
the main part of A, the small component, and the second layer of A.
Thus i+j+k=b. At the two boundaries between connected pieces the
contact counts are the sums of the two lengths, one triangle per
boundary edge side, each with two cross edges. This is also the
[consecutive-run description](FOUR.md#where-the-contacts-go).
The isolated vertex has 3+j contacts, or the two endpoints of
the separate edge have a total of 5+j. For the edge case its two
sides count as two boundary steps.

## No three-by-seven obstruction

The proof is for any pair of colorings. Such a failure needs t = 21.
Freeze the side with seven classes. Each has load three and these
are all the active classes on its side. As in the
[three-by-seven argument](CUT.md#the-first-21-edge-case), exactly
three classes must be active in every coloring of the other side.

If the other side is A, choose three distinct vertices on F.
There are at least three since the main part is not a tree by
its edge count. Place a triangle on these vertices in the face
and put one vertex of the small component inside it, joined to
all three. Keep its partner, if any, on a pendant edge.
The second layer is unchanged. By minimality this gives a coloring
in which four active vertices have different colors, impossible.

Otherwise A supplies seven classes. They use at most nine positions
(counting one per vertex of the small component). Thus at least
five classes use a single position. With an isolate at least four
of these are on F or H. With a separate edge there are only eight
positions in total, giving at least six single positions, again
at least four on F or H.

Two of them lie in the same main part. Contract just this main part
onto any of its B contacts in this layer, deleting the other A
vertices, and delete A in the other layer. This gives a coloring in
which that B endpoint is unique in color among these contacts. Both
single-position classes must see this color. Thus both see every
vertex on the corresponding B face, by the component observation.
Each has three cross edges, so this face has just three distinct
vertices. As B is connected and not a tree in this layer, this
is a triangle by the [face-walk bound](BOUNDARY.md#reversing-the-argument). Neither
layer of B is a tree, since each has at least 3|B| − 11 edges.
Retain it and shorten a path inside this main part of A joining
the two chosen vertices. We get a planar K₅, impossible.

## When A has an inactive color

Assume at most eight A classes are active. No two B classes can
meet eight A classes. Indeed if they do, the frozen A partition
forces such a pair in every B coloring. Each of the eight has load
at least two and at most 21 − 14 = 7, and three by seven was excluded.

If a ≤ 4 there are at most eight A positions in total. At least
seven classes have a single position on F or H. For a = 5 and a
separate edge at least six do. For a = 5 and an isolate the nine
positions imply at least seven single-position classes, again at
least six on F or H. But the [star bound](CUT.md#the-star-argument)
permits at most

```text
max(2, floor((3+i)/2)) + max(2, floor((3+k)/2)).
```

In applying the star in layer one contract only the main part,
deleting the small component. When at least three positions are
selected in the same layer, each must have at least three edges
by that argument, so each costs at least two steps of its B walk.
The displayed quantity is at most six for b ≤ 5 and at most five
for b ≤ 4. Since a = 5 forces b ≤ 4, we have a contradiction.

### Reserving colors

Thus whenever A has an inactive class, only a class of A meeting
all nine B classes, or two meeting the same eight, can obstruct
matching. Call an A class heavy if it has at least eight cross
edges. There are at most two. Suppose no heavy class uses both
components in layer one and no two heavy classes alternate on F
or H. Then the [terminal construction](CUT.md#reserving-colors-for-heavy-classes)
gives a B coloring avoiding both obstructions. On a walk with
repeats one may do this on a boundary circle with one copy per
position, as in the [disc argument](CUT.md#counting-boundary-positions).
Contract disjoint consecutive arcs containing the two sets of
heavy positions, deleting unused edges first. Keep the terminals
adjacent in layer two. If two occur at the small component use
the two endpoints of its edge. The auxiliary graph has at most
|B| + 2 vertices. Its coloring supplies distinct available colors
for the two heavy classes, or a single available color if there is
only one.

## Consequence for the orientation of a split

The completed split side A cannot have deficit at most four. With
an isolate put z inside F, joined to all corners, and triangulate H
if necessary. There are at most eight active positions. The preceding
argument works unless F is a quadrilateral with alternating heavy
classes. This requires a = 4. For b ≤ 4 this case was excluded by
[the quadrilateral calculation](CUT.md#equality-on-the-quadrilateral),
which counts edges within each layer and still holds with copies
in separate layers. For b = 5 see [the 21-edge proof](SPLIT-FOUR.md).
That proof relies only on the reductions above.

In particular, in the original graph with deficits five and at
most four and side orders at least three, the **only** possible
orientation is that the side of deficit five splits and the other
is connected in both layers. This uses the [both-split proof](BOTH.md)
and the [connected proof](CONNECTED.md). Completion can add no
internal edge on the split side in this remaining case.

## A separate edge with three equal loads on F

Here is a further exclusion within the remaining orientation.
Suppose A has a separate edge in layer one, and each corner of F
sends two cross edges in that layer. Thus i = 0. The B walk facing F
is a triangle. The three pairs of neighbors of the F corners are
the three different pairs on it. Indeed the three edges on the B
triangle each have an incident triangle with third vertex on F,
and each F corner accounts for just one of them.

Write x,y for the endpoints of the separate edge, ordered by
first-layer loads g ≤ g′. So g+g′ = 5+j and j+k ≤ 4. In particular g ≤ 4.
In layer two any two corners of H together have at most 5+k
cross edges by retaining the two corners and their edge with B.

For each corner f of F put y in the triangle F after deleting B
and join y to its corners. Put x in the triangle opposite f at y,
joining x to all three corners there, including y. Take a coloring
of this smaller graph. Neither F nor H permits alternation. The
only possible heavy class using both components is the class W of x,
and this requires x and f to have the same color. By the terminal
construction this must happen for each f, and W has load at least
eight. There are at most eight active classes. All other classes use
at most one position each in layer one and layer two.

No class containing a different F corner can be heavy together
with W. The two loads sum to at most

```text
4 + g + 5 + k ≤ 4 + floor((5+j)/2) + 5 + 4 − j ≤ 15.
```

The same holds for a class using only H. With the class of y the
sum is at most 2 + (5+j) + (5+k) ≤ 16. Fix the A coloring for
each choice of f. If W has load at least nine it is the only heavy
class. If it has load eight, it cannot meet nine colors, so a
second heavy class is necessary and only the class of y qualifies.
The loads thus decide between two alternatives independently of the
coloring on B.

* W must meet all nine colors in every B coloring.
* W and the class of y both have load eight and meet identical
  sets of eight colors in every B coloring. In this case j+k = 4.
  W uses a corner of H of load 6 − g ≥ 2, the class of y uses one
  of load 8 − g′, and the remaining load on H is one. Both used
  positions exist since g′ ≤ 7 by adding one endpoint to the B
  layer, or by the length of its face.

Contract the edge xy to a terminal in layer one, deleting the
main part of A. Contract all of A in layer two to the same terminal.
Use one resulting B coloring for the three choices of f. The terminal
color is absent at all B contacts of x,y in layer one and of H in
layer two.

If that color is missing also from the B triangle facing F, all
three choices require the second alternative. For a given H corner
used by W the six colors from x and that corner are fixed and
distinct. Its pair from f must be exactly the two remaining colors
other than the terminal color. At most two H corners can be used
by W, since one has load one. They cannot account for three
different pairs. Thus the terminal color occurs on the B triangle.
The two choices of f that see it cannot have the second alternative
since the class of y misses that color. The third cannot have the
first alternative.

Fix this third choice, and call the H corners used by W and by
the class of y respectively p and q. For either of the other
choices W needs a contribution of at least 7 − g from H. Only q
can supply this, since the other two loads are 6 − g and one.

Take **any** B coloring again. Denote the common eight colors
for the third choice by S. All first-layer contacts of x and y
and the second-layer contacts of q have colors in S. For the two
other choices the pairs at f have only one color in common, since
they are distinct pairs on a triangle. The contacts of x and q
must therefore supply at least eight colors in total. They can
supply at most g + 8 − g′ ≤ 8. Equality forces g = g′ and the
first-layer palettes of x and y to be identical, each the colors
of S outside the palette at q. This holds in every B coloring.

On the B walk opposite xy, each endpoint uses g distinct neighbors.
If those two vertex sets were identical the walk would have
5+j−2 = 2g−2 positions on g vertices, violating the
[face-walk bound](BOUNDARY.md#reversing-the-argument).
Thus we can contract xy onto a neighbor of x missed by y, removing
the rest of A. This gives a coloring in which that neighbor is
unique among the contacts of x and y, contradicting the identical
palettes.

## Further reductions

The [isolated-vertex proof](ISOLATE.md) includes the possibility of
a ninth active class. For the [separate edge](SEPARATE.md), two
Makoto enumerations and the forced color sets leave four patterns
at 21 cross edges. They remain open. These are conditional restrictions
on cuts and do not exclude a graph without such a cut.

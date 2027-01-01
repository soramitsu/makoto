# The split side of deficit four

This is a hand argument for one case of [the one-sided split](ONE.md).
Use the completed layers there, counting edges in the two layers
separately. Suppose the split side A has deficit four, the connected
side B has deficit five, and there are 21 cross edges. In layer one
A consists of its connected main part and an isolate z. In layer two
A is connected. In these two connected drawings on the A side let F
and H respectively be the face boundaries containing B. The main
parts have total deficit one, so the boundaries are triangles with
at most one quadrilateral.

We use the following reductions from the one-sided split argument.

* In any two nine-colorings of the sides, a failure to match classes
  must have one A class meeting all nine B colors or two A classes
  both meeting the same eight B colors. Indeed A has at most eight
  active positions including z. The reverse two-by-eight obstruction
  and both three-by-seven obstructions have been excluded.
* Call an A class heavy if its load, the number of incident cross
  edges, is at least eight. When z shares no class with a corner of F
  and two heavy classes alternate on neither boundary, the
  [terminal construction](CUT.md#reserving-colors-for-heavy-classes)
  produces a coloring of B avoiding both remaining obstructions.

In particular, take a coloring on A after joining z to all corners
of F in the first layer and inserting a diagonal of H if H is a
quadrilateral. As throughout, an already present adjacency suffices,
and minimality gives the coloring. The second reduction forces F to
be a quadrilateral with **two alternating heavy classes C and D**.
Neither contains z. Now H is a triangle.

## One fixed coloring of B

Contract the main part of A in layer one, deleting z there, and
contract all of A in layer two, using the same terminal. The smaller
biplanar graph has a nine-coloring. Fix its restriction to B for
the entire argument. Let S be the eight colors other than the terminal
color. Every contact from F in layer one or H in layer two reaches a
color in S. Only first-layer edges of z can reach the ninth color.

Since the combined load of C and D is at least sixteen, every other
class, including that of z, has load at most five. The matching
obstruction therefore requires C and D each to meet **every** color
in S.

Both C and D use a vertex on H. To see this write b₁ + b₂ = 5 for
the deficits of B. All four corners of F together send at most
7 + b₁ edges to B. Retain B and the four corners with their cross
edges, the cycle and one diagonal on its free side, and use the
planar edge bound. A single vertex of H sends at most 3 + b₂ edges,
by adding it to B. The two bounds sum to only fifteen.

Write r for the load of z in layer one and T for the second-layer
load of the third vertex of H, outside C and D. We have r ≥ 3 by
minimum degree in a triangulation, and T ≥ 1. In fact every edge
of F and of H has a triangle on the B side with third vertex in B.
An A vertex there would either give an A edge within the marked
face, make the whole face an empty triangle, or join z to the main
part in layer one.

Thus 4 ≤ r + T ≤ 5. Name the classes so D has load eight. Put
m = 5 − r − T, either zero or one. Denote the first-layer loads of
C and D by P and Q, and those of their respective H vertices in the
second layer by U and V.
Then

```text
P + U = 8 + m,      Q + V = 8,       U,V ≥ 1.
P + Q = 10 + b₁ − r ≤ 12.
```

The second line counts cross edges in layer one by subtracting the
two internal edge counts from the triangulation. The first-layer
deficit of A is four, since F uses the extra unit beyond the isolate.
If z lies on H it is the third vertex. Its two groups of edges are
then counted separately in r and T, just as above.

## Colors at the four edges of F

For each edge of F mark the B color of its third vertex in the
incident triangle on the B side. A corner of F has a consecutive
fan of edges to B in this face, beginning and ending at the third
vertices for its two cycle edges. The fan has at least one edge.
If it has at least two, its first and last neighbors differ by
simplicity of the layer.

The eight contacts of D have distinct colors. **Each C corner has
at least two edges to B**, since a single one would force its two
adjacent D corners to hit the same neighbor. The first-layer load
of any single corner is at most 5 + m. Indeed P ≤ 7 + m and the
other C corner uses at least two. For D we have Q ≤ 7, with each
corner using at least one, and when m = 0 both use at least two by
the same argument with C and D exchanged.

We distinguish two possibilities for the marks.

1. **Both D corners have at least two edges.** The four marks are
   distinct, since at each D corner they use different edges and
   all D colors are distinct. At least 4 − m of the four colors
   occur exactly once among all C contacts, since C has only m
   edges beyond the eight needed for S. Let K consist of those
   marks occurring exactly once on C. Each color of K occurs on
   exactly one corner of each pair of opposite corners.
2. **A D corner has only one edge.** Its two marks coincide, forcing
   a repeat on C. Thus m = 1 and this uses C's sole repetition.
   The other D corner has at least two edges. Its two marks differ
   from each other and from the first by distinctness on D. Let K
   be these three colors. Each occurs at just one of the D corners.
   The repeated mark occurs at both C corners, and each of the
   other two marks occurs at just one of them.

In both cases neither the H vertex of load U nor the one of load V
reaches any color in K in layer two. Each corner of F reaches at most
two colors in K in layer one. These assertions count all contacts,
since the marks already account for every occurrence of K on C and D.

## Changing the coloring of A

Choose any corner v of F. Start again on A, replacing the star at z.
Draw the diagonal between the two neighbors of v on F, and put z in
the resulting triangle away from v, joined to its three corners.
Color this smaller biplanar graph. If z and v have different colors
then the terminal construction applies, since the diagonal prevents
alternation. Thus they share a class W. The other three F corners
form a triangle and have distinct colors. Every class now contains
at most one F corner and at most one H vertex.

Against the fixed coloring of B **only W can meet eight colors**.
Indeed any other class using the H vertex of load U or V misses the
ninth color and at least one of the three or more colors in K.
Otherwise its load is at most

```text
5 + m + T = 10 − r ≤ 7.
```

Consequently W must reach all nine. This holds for each choice of v,
always with the same coloring of B and the same first-layer contacts
of z. Write d(v) for the number of first-layer cross edges of v.
If d(v) + r + T ≤ 8 then W must use the H vertex of load U or V.
In particular, if z is itself on H this inequality yields an immediate
contradiction, since W already contains the third H vertex.

Suppose two opposite choices of v satisfy this inequality and each
color of K occurs on just one of those two corners. In each choice
the first-layer contacts of z must supply every color of K missed
by v, as well as the ninth color. Across both choices z therefore
needs at least |K| + 1 colors. In case 1 this is at least 5 − m,
whereas r ≤ 4 − m. In case 2 it is four, whereas r = 3.

## Finishing the two cases

In case 1 choose the pair of opposite corners with smaller total
load in layer one. Its total is at most six, so each has at most
four. This suffices when m = 1, since r + T = 4. When m = 0 it
suffices if the smaller total is at most five, since each corner
then has at most three. The only other possibility is P = Q = 6.
Now U = V = 2, and P + Q = 10 + b₁ − r forces r = 3 and T = 2.
Choosing a corner with at most three edges gives W at most
3 + 3 + 2 = 8 edges even with its best H vertex.

In case 2 choose the two D corners. The same argument works unless
the larger one has at least five edges. In this last situation
Q ≥ 6 and V ≤ 2. Choosing the smaller D corner gives only one edge
besides the three of z in layer one. Reaching all nine requires U ≥ 5.
Thus P ≤ 4, so both C corners have exactly two edges and U = 5.

Now choose each C corner in turn. For either, W again needs the H
vertex of load U, which supplies none of K. One of the two
nonrepeated marks is missing at each C corner, a different one in
the two choices. The three edges of z must therefore supply exactly
the two nonrepeated marks and the ninth color.

Finally choose the larger D corner. Its contacts include both
nonrepeated marks and omit the repeated mark. So W cannot reach the
repeated mark using either H vertex of load U or V. With the third
vertex of load T = 1 or no H vertex, W meets at most
6 + 3 + 1 − 2 = 8 colors because two hits duplicate colors of z.
This contradicts the required nine and excludes the split side of
deficit four under the stated reductions.

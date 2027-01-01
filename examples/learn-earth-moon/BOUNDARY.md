# A directional restriction on 21 cross edges

Use the hypotheses and notation of [the cut argument](CUT.md). Suppose
both sides are connected in both layers, t = 21, a = 5 and b = 4.
Suppose further that in a pair of nine-colorings **two classes on B
each meet the same eight classes on A**. This note rules out one distribution of layer deficits.
The [combined argument](CONNECTED.md) covers the other distributions.

The eight classes on A need to be the only active ones for the following
argument. We assume this explicitly, as holds for the initial partitions
obtained by the two terminal contractions. Freeze that A partition.
Each active class has load at least two and at most 21 − 14 = 7.
A three-by-seven rectangle would use all 21 edges, forcing exactly
three or seven active classes of A. Thus for **every** nine-coloring
of B, two B classes must still meet all eight active A classes.

## Required shape

Let rᵢ count active A classes using a single boundary position in total,
in layer i. The position count and [star argument](CUT.md#the-star-argument)
apply unchanged once the two-by-eight obstruction is frozen. They give

```text
5 ≤ r₁ + r₂,     rᵢ ≤ max(2, floor((3 + bᵢ)/2)).
```

Thus after ordering the layers r₁ = 3 and r₂ = 2, with b₁ equal to
three or four. Equality in the position count means the remaining
three active A classes each use two positions and all eleven available
positions are used. In layer one all three selected classes have load
at least three, by the star argument.

**The case b₁ = 3 is impossible.** First we show it would force the
face of A containing B in layer one to be a triangle and the boundary
in layer two to have length eight. The three classes using two
positions would each have both positions in layer two with one cross
edge at each. We then freeze the opposite coloring.

## Proof for b₁ = 3

In layer one retain B and the cross edges from the three selected
positions. Add a triangle on their starting vertices x,y,z through
the empty disc on the A side as in the cut argument. The planar bound
allows exactly nine cross edges at most. Thus all three vertices have
three B neighbors each and this drawing is a triangulation.

Along the boundary of B facing this triangle the three neighbor triples
are consecutive runs of length two in edges, meeting at the ends.
Indeed each side of the added triangle has a common B neighbor at its
ends. At each starting vertex the three neighbors in order are joined
by two B edges by triangulation. These three walks form the boundary
of the face of B upon deleting the added triangle and its vertices.
Label its positions cyclically 0 through 5 so the triples use
(0,1,2), (2,3,4), (4,5,0). Positions need not have different vertices
across triples.

Every other active position of A in this layer has just one edge to
B. To see this in general, for k selected positions on the A boundary
with distinct starting vertices, the empty-disc bound allows at most
3 + bᵢ + k edges. The same bound applies if a starting vertex is used
twice, by placing a separate copy at each retained position on the
boundary circle, keeping only the outgoing edges there. Here the
three triples already use all six edges above one per position.

In layer two we have b₂ = 1. If both selected positions have load at
least three they use the entire allowance of four edges above one per
position. Otherwise one has exactly two neighbors u,v. The star
argument forces both selected vertices to see both u,v. Again every
other position has just one cross edge. Indeed, if a third position
had two distinct neighbors, keep those two edges and the four edges
to u,v. The B face boundary is a cycle, since a layer with deficit
one has no cut vertex. Partition this cycle into two connected arcs
separating u from v and also separating the other pair. Such arcs
exist by cutting once in each direction between u and v, placing
the cuts on opposite sides of the other pair if it is on one arc.
Equivalently, if four endpoints are distinct, pair consecutive
endpoints in a way that avoids both given pairs. A shared endpoint
can be isolated. Contract the arcs and retain an edge between them.
Adding a triangle among the three A positions in the empty disc
would then give a planar K₅.

Consequently each double-position class has load two. If any has
an edge in layer one, let w be its B endpoint there. In every
nine-coloring of B the two required colors must include the color
of w. Contract A onto w in this layer and delete A in the other
layer. A coloring of the smaller graph makes w unique among the
layer-one endpoints. Thus w belongs to **all three** neighbor triples
of x,y,z.

There cannot be three occurrences of w at the middle positions 1,3,5.
That walk would traverse just three bridges twice each. A connected
plane graph with such a face is a tree on four vertices, impossible
here since B has deficit four and is connected in both layers.
So w is a shared endpoint of two runs, and must occur again in the
middle of the third run. Up to symmetry the boundary walk is

```text
w, p, q, w, s, t, w
```

where the last w closes the walk. The two triangles share only w.
Indeed a repeated vertex on a facial walk of a connected plane graph
is a cut vertex separating the two intervals, and these two intervals
are triangles. The triples are {w,p,q}, {q,w,s}, {s,t,w}.

Reflect one part of the drawing of B about the cut vertex w, reversing
the boundary order of its triangle. The face now reads w,p,q,w,t,s,w.
Add edges p–s and q–t across the two gaps at w, then q–s inside the
resulting quadrilateral. Keep all original adjacencies of B, dropping
any duplicates across layers. By minimality this smaller biplanar graph
admits a nine-coloring. In this coloring a second color common to the
three triples would have to satisfy q = s, q = t or p = s in color,
as it must occur at q or s in the middle triple. The added edges
exclude all three. This is impossible.

Thus no double-position class uses layer one. Its only three active
positions are those of x,y,z, proving the face-length claims. Applying
the star argument separately to the two endpoints of any one double-
position class forces every other such class to see those very same
vertices, since all their edges are in layer two.

## Reversing the argument

The following contradiction works whenever there are three single-
position classes in layer one, two in layer two, and all three
double-position classes have both their positions in layer two
with one cross edge each. The first layer uses only its three
single-position classes.

Let u,v be the B endpoints of one double-position class. They must
be distinct, and their colors are the two required B colors in every
coloring. Contracting A in layer two onto u and then in a separate
coloring onto v forces every class supported in layer two to see
both those vertices. It suffices to make the center unique among
the layer-two contacts. In particular each double-position class
has one position seeing u and the other seeing v.

Now fix any nine-coloring of B. Its two required classes each touch
**exactly eight distinct vertices of A**. They see the three starting
vertices in layer one and the two single-position vertices in layer
two. Each sees exactly one of the two positions of each remaining
class. These eight vertices are distinct since they represent eight
different A classes. Additional edges of the two B classes at the
single-position vertices cannot add new neighbors.

In every nine-coloring of A the two fixed B classes must therefore
see identical sets of eight colors. To see why, the two B classes
already use at least sixteen edges, leaving at most five for all
others. There are at most seven active B classes. None can meet
nine A colors, and only the two fixed classes can meet eight.
A three-by-seven obstruction would use all edges with no B class of
load above seven. Hall's theorem leaves only the claimed matching
failure. In each of the two eight-vertex neighbor sets the colors
must be distinct.

Suppose the positions of some double-position class represent two
different vertices m and n of A, with m seeing u. In layer two
contract B onto m, deleting B in layer one. A coloring of this smaller
graph makes m unique in color among all layer-two contacts. Its color
also differs from those of the three first-layer starting vertices,
since all three occur with m in the neighbor set for the color of u.
But m itself is absent from the neighbor set for the color of v.
This contradicts equality of the two color sets.

Thus the three pairs of positions all repeat vertices. The layer-two
face has length eight on just five distinct vertices. This would force
A in that layer to be a tree on five vertices. To see the length
bound, split the face walk at repeated vertices into simple cycles and doubled single
edges. Each split separates two intervals with no common vertex
except the split vertex, by the cyclic order at a cut vertex.
For d distinct vertices, the resulting pieces have a total of d − 1
vertices after discounting one per piece. A doubled edge contributes
length two per new vertex and a cycle of order c contributes length
c ≤ 2(c − 1) − 1. Thus any cycle gives length at most 2d − 3.
In a connected non-tree each face contains a cycle, as seen by
deleting bridges. A tree's sole face visits every vertex. Here A has
more than five vertices by its density and the complete graph bound.
This proves the contradiction.

## A separate test on a simple hexagon

If all six positions in the layer-one B walk are distinct, opposite
vertices of that hexagon must be nonadjacent in B. They cannot even
be cofacial in layer two. For example suppose 2–5 exists, or can be
drawn in layer two. Add the noncrossing diagonals 1–4, 2–4 and 1–5
inside the hexagon of B in layer one. Color this smaller biplanar graph
as before. Every class meeting triples (0,1,2) and (4,5,0) must use
vertex 0, since all four edges from {1,2} to {4,5} are present.
Two distinct such classes are impossible. Rotation by two positions
covers the other opposite pairs.

The [next case](FOUR.md) has b₁ = 4. A [separate argument](REVERSE.md)
covers the opposite orientation.

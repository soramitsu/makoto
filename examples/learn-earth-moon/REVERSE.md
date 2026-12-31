# The 21-edge cut with the eight classes on the side of deficit four

Use the minimality assumption and notation of [the cut argument](CUT.md).
Both sides are connected in both planar layers. Suppose

```text
a = 4,     b = 5,     t = 21.
```

**Claim.** If a nine-coloring of A has exactly eight active classes,
no nine-coloring of B has two classes each meeting all eight. This
excludes one orientation of a Hall obstruction. The
[opposite orientation](BOUNDARY.md) has different face counts.

## Forced numbers of positions and contacts

Assume the obstruction occurs and fix the A coloring. Each active
class has at least two cross edges and at most 21 − 2·7 = 7. Every
nine-coloring of B must still have two classes meeting all eight.
Indeed no matching of the two colorings can succeed, a one-by-nine
obstruction in either direction is impossible, and a three-by-seven
obstruction would use all 21 edges with exactly three or seven active
A classes. Hall's theorem and the edge count leave no other case.

Let rᵢ count active A classes whose edges all use a single boundary
position, in layer i. The [star argument](CUT.md#the-star-argument)
uses only the last paragraph's requirement on every coloring of B.
It yields

```text
6 = 16 − (6 + a) ≤ r₁ + r₂,
rᵢ ≤ max(2, floor((3 + bᵢ)/2)).
```

Since b₁ + b₂ = 5, the only possibility after ordering the layers is
b₁ = 5, b₂ = 0, r₁ = 4 and r₂ = 2. The position count is tight.
The six indicated classes use one position apiece, and each of the
other two classes uses exactly two. All ten available A positions
are used.

Both layers of the whole graph are triangulations by equality in
t ≤ 12 + a + b. In each layer a position on A with k cross edges
sees a run of k distinct vertices along the B face walk. These runs
use k − 1 steps each and partition the steps of the walk in cyclic
order, as in [the seven-position argument](FOUR.md#where-the-contacts-go).
The B walks have lengths eight and three, respectively. Each face
away from the other side stays triangular.

In layer one all four selected classes have at least three edges by
the star argument. They use at least 4·2 = 8 steps, so each has three
edges exactly. They see the four triples at positions

```text
(0,1,2), (2,3,4), (4,5,6), (6,7,0)
```

on the first B walk. In layer two one of the two selected classes
must have exactly two edges since only three steps are available.
Call its B neighbors u,v. Both colors are required in every coloring
of B. Contract A onto u in this layer and delete A in the other.
A coloring of this smaller graph makes u unique among layer-two
contacts. Hence the other selected class in this layer also sees u,
and likewise v. It cannot use just the step uv, already used once
on the B triangle. It uses the two remaining steps.

Consequently **both classes using two positions have just one cross
edge at each position**. We next rule out either of them having even
one position in layer one.

## No common vertex of the four triples

Suppose a class using two positions has a layer-one edge to w in B.
The color of w is one of the two required colors in every B coloring,
since this class has only two edges. Contract A onto w in layer one
and delete A in layer two. Coloring this smaller graph forces **all
four triples to contain w**, since w is unique in color among the
layer-one contacts.

If w occurs only at odd positions, it occurs at all four of them.
The face walk would traverse only doubled edges. This forces a tree
on at most five vertices, since every face of a connected non-tree
contains a cycle. B has more vertices. Two edge-disjoint connected
layers require order at least four, and orders four and five have
too few possible edges for deficit five.

Otherwise rotate by an even number of steps to put w at position zero.
No triple repeats a vertex. Thus positions 1,2,6,7 differ from w and
the two triples still to be covered require either w at 4 or w at
both 3 and 5.

We add edges in the layer-one B face and color the resulting smaller
biplanar graph. Chords specified in noncrossing order on the boundary
walk can be drawn even if some vertices recur. Draw on the boundary
circle of a thin neighborhood as in [the position argument](CUT.md#counting-boundary-positions),
then lead each chord to its vertex through its indicated corner.
Intervals between successive visits to w belong to different components
of B in this layer after deleting w. Indeed a curve through w and
otherwise inside the face separates the intervals. Thus no chord
between those intervals is a loop. Keep only one copy of any repeated
adjacency.

**Position 4.** Write the walk as w,p,q,r,w,s,h,j,w. A second common
color must occur in each of

```text
{p,q}, {q,r}, {s,h}, {h,j}.
```

Add q–h, q–s, p–h and r–s. These chords are nested or share endpoints.
If the color occurs at q, neither s nor h can have it. Otherwise
both p and r must have it, again excluding h and s. The argument
allows p = r or s = j, using the indicated occurrences for the chords.

**Positions 3 and 5.** Write the walk as w,p,q,w,r,w,s,h,w. Now the
four sets are

```text
{p,q}, {q,r}, {r,s}, {s,h}.
```

Add q–s, q–r, r–s and p–h. The first three form a triangle inside
the last chord. If the color occurs at q, it cannot occur at r or s.
Otherwise it must occur at p and r, excluding h and s.

Both drawings give a B coloring with no second common color. Hence
the four triples exhaust the layer-one A positions.

## Freezing the other side

Both classes using two positions lie entirely in layer two. The same
stars at u and v force each such class to see these two vertices, one
per position. Now fix any nine-coloring of B. The classes of u and v
each touch exactly eight distinct A vertices. Each sees all six
single-position vertices and one vertex per remaining class. Extra
edges at the six vertices add no neighbors.

The two B classes already use at least sixteen edges, leaving at most
five for all others. Thus B has at most seven active classes, and no
B class can see nine A colors. A three-by-seven obstruction would
require all loads on B to be at most seven. It follows that in every
A coloring the eight vertices touched by the class of u have distinct
colors, and the same eight colors occur at the neighbors of the
class of v.

If one two-position class has different vertices m and n seeing u
and v respectively, contract B onto m in layer two and delete B in
layer one. Coloring this smaller graph makes m unique in color among
the layer-two contacts. Its color also differs from those of the four
first-layer starting vertices, since they occur together with m among
the neighbors of the class of u. Yet m is absent from the other
eight-vertex set. The two sets cannot have identical colors.

Both pairs of positions therefore repeat vertices. This gives a
layer-two A face of length six on four vertices. A face on four
vertices in a connected non-tree has length at most five by the
[face-walk bound](BOUNDARY.md#reversing-the-argument). A tree would
have order four, impossible for A of deficit four. This contradiction
proves the claim.

## Alternative using the first walk alone

Denote the vertex at position i by i, and an edge between two
positions by their two digits. Add 06 across the face, possible
since 6 and 0 lie together in the triple (6,7,0) and are distinct.
On the seven-position side of the chord try either of these reflected
sets of noncrossing chords, with the same conventions as above.

```text
04, 05, 13, 14
16, 25, 26, 35
```

In the first augmentation 0 is adjacent to all of (4,5,6), and 1 to
all of (2,3,4). Any color common to the first three triples must
therefore occur at 2. Reflection works the same way.

Failure of both attempts requires a loop in each set. Interleaved
loops would require four occurrences of the same vertex by the
cut-vertex property, impossible in three triples with distinct
vertices in each. The only pairs from different sets that do not
interleave share endpoints. Their possible loop equalities are

```text
0 = 2 = 5,     0 = 3 = 5,     1 = 3 = 6,
1 = 3 = 5,     1 = 4 = 6.
```

The first and last violate distinctness in a triple. One of the
remaining three possibilities must hold after each even rotation.

* If 0 = 3 = 5, rotating by four leaves only 4 = 7 = 1,
  since 5 cannot equal 7. But 0,1,3,4 would then interleave two
  distinct vertices. Reflection also excludes 1 = 3 = 6.
* If 1 = 3 = 5, rotating by two leaves only 3 = 5 = 7 since
  neither 0 nor 2 equals 1. All odd positions coincide, again
  giving the impossible tree on at most five vertices.

Thus one of the augmentations works.

# The seven-position face in the directional cut argument

Use the assumptions of [the 21-edge note](BOUNDARY.md), in particular
the frozen A partition with eight active classes. Suppose b₁ = 4,
b₂ = 0 and the three A classes confined to one position each in layer
one have loads **3, 3, 4** in some order. We exclude this case.

## Where the contacts go

In a triangulation the cross edges run between the two face walks.
Each edge side along one walk has a triangular face whose third vertex
is on the other walk. At a position the opposite neighbors therefore
form a consecutive run, with one step per edge after the first. These
runs in cyclic order use each edge side on the opposite walk once.
This description uses boundary positions, allowing a vertex to recur
in different runs. One can see the order by thickening the two connected
drawings and following the triangles between their facing circles.
The lengths of the B walks are seven and three. Indeed every other
face on B remains triangular in the whole drawing.

The three layer-one runs use 2 + 2 + 3 = 7 steps, so all other positions
in that layer have just one edge each. In layer two at least one of
the two selected positions has just two edges, since only three steps
are available. Its neighbors u,v must both be seen at the other
selected position by the [star argument](CUT.md#the-star-argument).
No further position there has two edges. If one did, its pair would
share a vertex with {u,v} on the B triangle. Contract the edge between
the other two triangle vertices, isolating that common vertex from the
contraction. This keeps both pairs separated. Joining the three retained
A positions by a triangle in the empty disc would give a planar K₅.

Each of the three double-position classes thus has load two. Suppose
one uses layer one and let w be its B endpoint there. Its color must
belong to the two B colors meeting all eight classes, in every B
coloring. Contract A onto w in layer one and delete A in layer two.
Coloring this smaller biplanar graph makes w unique among layer-one B
endpoints. Therefore all three selected runs must contain w.

## Three runs cannot share w

The three runs together divide the boundary into walks of lengths
two, two and three, including their endpoints. Each run has distinct
vertices, since its edges come from one A vertex. We show that when
they share w, there is a nine-coloring of B with no second color
common to all three runs.

We use the elementary cut-vertex property of a facial walk. Different
intervals between consecutive visits to w lie in distinct components
after deleting w. Indeed a simple closed curve through w and otherwise
inside the face can separate those intervals. In particular we can
reflect or reorder these parts at w. Added chords below are drawn
inside the resulting face using the specified positions, retaining all
edges of B and discarding duplicate adjacencies. Each augmented graph
is biplanar and smaller than the original graph.

**A shared endpoint.** If w is the endpoint shared by two runs, it
occurs again inside the third. Each interval between visits has length
at least three, so their lengths are three and four. Write the walk
as w,p,q,w,r,s,t,w. The last w closes it. The only possible further
repetition is r = t. Up to reversal the possibilities for the three
sets of neighbors are

* {w,p,q}, {w,s,t}, {q,w,r,s}
* {w,p,q}, {w,r,s,t}, {q,w,r}.

Reflect the second part so the order becomes w,p,q,w,t,s,r,w.
For the first possibility add p–s, q–s, q–t and p–r. The chords are
noncrossing in this order. A second color in the first two sets would
have to occur at p and t. Neither q nor r nor s can then supply it
in the third set, by adjacency to p. This works also for r = t,
when even the coincidence at p and t is excluded.

For the second possibility add q–r, q–s, q–t and p–r. Again the chords
are noncrossing. The color at q cannot occur in the second set and
the color at r cannot occur in the first.

**Only interior occurrences.** All three runs then have w in their
interiors. The gaps between visits to w have lengths two, two and
three. Thus the walk consists of two pendant edges and a triangle.
Label it w,a,w,b,w,c,d,w so that the sets of neighbors are
{a,w,b}, {b,w,c}, {c,d,w,a}. Draw the parts so a,b,d,c occur in
that order. Join a–b, b–d and c–a. With the existing edge d–c
they bound a quadrilateral in which we add the diagonal b–c.
There is no common color other than the
one at w. Indeed any such color must occur at b or c, but b is
adjacent to all of a,c,d and c to both a,b.

In each case coloring the augmented graph contradicts the requirement
of two common colors. Thus all double-position classes are confined
to layer two. The star argument at u and v forces every such class to
see that pair. The [reverse argument](BOUNDARY.md) now applies.

## Loads 3, 3, 3

For loads **3, 3, 3** there is one unused step, occupied by a position
of a double-position class. The [heptagon lemma](HEPTAGON.md) directly excludes two common
colors on the three runs. Start the numbering immediately after
the unused step to obtain 012, 234 and 456. This completes this
orientation for b₁ = 4.

There is also a weaker intermediate check. The common-vertex
exclusion still applies. Append that step to one of the adjacent runs,
keeping the vertices in each run distinct. If the step goes from X
to Y and neither extension worked, the first run would already visit
Y and the second would visit X. This gives interleaved visits
Y … X Y … X, impossible by the cut-vertex property. The proof above
applies to the enlarged runs and thus to the original ones.

Consequently a double-position class of load two cannot use layer one
even in this case. The stronger lemma above avoids having to analyze the remaining
class separately. See [the other orientation](REVERSE.md) and
[the combined density argument](CONNECTED.md).

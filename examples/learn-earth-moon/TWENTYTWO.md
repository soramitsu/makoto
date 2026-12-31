# What remains at 22 cross edges

Work under the original minimality and four connectivity hypotheses
in [the density argument](CONNECTED.md), now with both side deficits
equal to five and 22 cross edges. Both layers of the whole graph are
triangulations. Both sides have order at least ten by the complete
graph bound. In each layer all boundary positions see the other side.
The lengths of the two marked face walks on each side sum to eleven.

## Excluding the three-by-seven obstruction

Suppose some three B classes meet the same seven A classes. Freeze
the A coloring. The seven classes need at least three cross edges
each, so all have load three except for at most one of load four.
Outside the seven classes there is at most one cross edge. Every
coloring of B must still yield the same obstruction on the A side.
Indeed no A class has load five, only seven have load at least two,
and at most eight have positive load. These restrictions and the
edge budget leave only the same seven classes meeting three B
classes, by Hall's theorem. Each A class of load three therefore
sees precisely the three required B colors.

Call a position **selected** if its A class is one of the seven,
has load three and uses just that position for all its cross edges.
Among the seven classes at least 14 − 11 = 3 use just one position,
so there are at least two selected positions. Each sends three edges
from its vertex to three distinct B vertices.

In a layer with a selected position, let S be its three neighbors.
Every B endpoint of an edge from **any** load-three
class in this layer belongs to S. Indeed contract A in this layer
onto that endpoint, deleting A in the other layer. In a coloring
of the smaller graph its color is unique among the layer's B
endpoints. That color is required by all seven classes, in particular
at the selected position. This proves the assertion.

### Selected positions in both layers

For i = 1,2 write Sᵢ for the chosen triple in that layer and dᵢ for
the number of distinct vertices on the marked B walk. A position
outside Sᵢ can receive edges only from the exceptional load-four
class or from the single surplus edge outside the seven classes.
The latter alternative alone cannot support even one such position.
In fact, if there are k distinct vertices outside Sᵢ on the walk,
where k > 0, reaching these vertices costs at least k + 2 exceptional
cross edges in that layer.

To see the cost, mark all B walk positions outside the triple.
There are at least k of them and the marked set is nonempty and
proper. Thus at least k + 1 cyclic steps have a marked endpoint.
These steps belong to the runs of A positions described in the
[triangulation argument](FOUR.md#where-the-contacts-go). Such a run
with j steps costs j + 1 cross edges. Since a run touching a marked
endpoint belongs entirely to an exceptional class, its edges are
all charged to the exception. Summing gives at least k + 2.
This count works with repeated vertices.

Consequently only one layer can have any outside vertices and it can
have at most two of them. In the other layer dᵢ = 3 and in this layer
dᵢ ≤ 5. But a non-tree face on d vertices has length at most 2d − 3
by the [face-walk count](BOUNDARY.md#reversing-the-argument). Neither
B layer can be a tree, since it has at least 3|B| − 11 edges with
|B| ≥ 10. The lengths thus sum to at most 3 + 7 = 10, a contradiction.

### Selected positions in just one layer

If there are three of them in that layer, all three vertices see
the very same three B neighbors. This gives a planar K₃,₃, impossible.
There must therefore be precisely two selected positions, and the
third class using a single position has load four. There is no cross
edge left outside the seven classes.

If this load-four position is in the other layer, the B walk in
the selected layer uses only the three vertices of S. It has length
three, too few for two selected positions requiring two steps each.
Otherwise in a coloring obtained by contracting A onto any member
of S in the selected layer, that member's color is required by
the load-four position as well. Hence it sees all three members
of S. It has just one other neighbor, so the B walk has at most
four vertices, with length at most five. The two selected positions
and the load-four position need 2 + 2 + 3 = 7 distinct steps.
This proves impossibility in either case.

## Remaining obstruction

For the initial colorings obtained by contracting the opposite side,
each side has an inactive class. Only a two-by-eight obstruction
remains. Freeze the side A supplying eight classes. Each of them has
load at least two and at most eight. Two cannot each have load eight,
as the other six already need twelve edges. A three-by-seven failure
using these A classes would cost at least 21 + 2 edges, and its
reverse would need three classes of load seven. Thus two B classes
must still meet all eight in every B coloring.

The [star bounds](CUT.md#the-star-argument) give at least five
single-position A classes. Ordering by the larger layer count,
the two counts can only be (4,1), (4,2) or (3,2). The first two require the
eight-position B walk and are excluded by the
[alternative eight-position argument](REVERSE.md#alternative-using-the-first-walk-alone).
When the layer with three single positions has a B walk of length
seven, the other B walk has length four. The arguments of
[the seven-position note](FOUR.md) and the [heptagon lemma](HEPTAGON.md)
still apply. On the four-position walk use the
[cycle argument](BOUNDARY.md) to show all additional positions
have just one edge. If both selected second-layer positions have
load three, no initial load-two anchor is needed. The first-layer
argument puts every double-position class in layer two, where any
one of them then pins the required pair. The reverse coloring uses two heavy
classes and at most six other edges, hence at most eight active B
classes. To exclude a reverse two-by-eight in which A supplies the
two classes, note that two such classes on A would have to reach
eight B classes each. But the six nonheavy B edges allow at most
three additional classes with load two. The reverse matching proof
therefore still works.

## Six positions on the first B walk

This case has r₁ = 3, r₂ = 2 and B face lengths six and five.
The eight active A classes have precisely eleven positions between
them by the tight position count. Besides the five single-position
classes there are exactly three double-position classes.

All three selected first-layer positions have load at least three.
Their runs on the first B walk use all six steps, so the runs are
012, 234 and 450. Every other first-layer position has one edge.
There is **no vertex common to all three runs**. If one existed,
the [two-triangle reflection argument](BOUNDARY.md) would give a
B coloring with at most one common color. That proof uses only
the six-position walk and the three runs.

Write p,q for the selected second-layer vertices. We first find one
A class of load two. If neither p nor q has load two, their runs use
at least four of the five available steps. Thus among the three
double-position classes, at most one uses any step at all. In all
cases a load-two class exists. Neither of its two edges can be in
layer one. Its color at the B endpoint would be required by all
eight A classes in every coloring, so the star contraction there
would force a common vertex in the first three runs.

The load-two class thus sees two distinct B vertices u,v in layer
two. The two required B colors are always theirs. By contracting A
onto u or v in turn in layer two, we see that p,q each meet both
vertices, as does every A class wholly supported in that layer.

A double-position class cannot lie wholly in layer one, as that
would give a load-two class with a first-layer edge. If it has
one position in each layer, let w be its first B endpoint. Contract
A onto w in layer one and simultaneously onto u in layer two.
The resulting graph on B is biplanar, even if the centers coincide.
In its coloring w is unique among the first-layer contacts. It cannot
carry a required color, as then w would belong to all three runs.
The second position must therefore see the color of u, which is
unique at u among the second-layer contacts. Repeat with v. This
would give three distinct A vertices, including p and q, each
seeing both u and v in layer two. Add a triangle through the
empty disc and shorten a path inside B from u to v to an edge,
contradicting planarity of K₅.

Consequently all three double-position classes use only layer two.
Each sees u and v at different positions by the same K₅ argument.
If the B walk is a simple pentagon, the two runs from p and q
must use the two routes between u and v. As they share no step,
this exhausts the walk and the other positions have one edge each.
Otherwise the length-five boundary consists of a triangle with one
pendant edge on this face, by splitting at the repeated vertex.
Add edges in that face from the pendant endpoint to the other two
triangle vertices. This makes the four vertices a clique, and in
the resulting coloring the colors of u and v occur at no other
second-layer contacts.

In either case choose this B coloring, or any one in the pentagon
case. Each of the two heavy B classes sees exactly eight distinct A
vertices, the five single-position vertices and one from each
double-position class. Apply the reverse argument with the same
edge count adjustment as for the seven-position case. It forces
the second A walk to have length eight on only five vertices,
a contradiction.

## Eight positions on the first B walk

We now have r₁ = 3, r₂ = 2 and B face lengths eight and three.
The two single-position classes in layer two consume all three
steps by the [triangle argument](FOUR.md#where-the-contacts-go).
Each of the other positions in that layer has one edge.

On the first B walk the three selected runs each use at least two
steps. The [octagon check](octagon/main.mkt) considers their lengths
and the lengths of the three intervening gaps, up to rotation and
reflection. The six cases below use alternating run and gap lengths.
Each row counts normalized equality patterns of the eight positions,
after imposing the initial local conditions. Counts in different
rows can include the same walk.

| Case | Steps | Initially possible | After testing chords | After reversals |
| ---: | --- | ---: | ---: | ---: |
| 0 | 2,0,2,0,4,0 | 11 | 5 | 0 |
| 1 | 2,0,3,0,3,0 | 11 | 11 | 4 |
| 2 | 2,0,2,0,3,1 | 38 | 9 | 3 |
| 3 | 2,0,3,0,2,1 | 38 | 6 | 0 |
| 4 | 2,0,2,0,2,2 | 50 | 4 | 0 |
| 5 | 2,0,2,1,2,1 | 50 | 0 | 0 |

The initial filters are as follows.

1. A walk of length eight has at least six distinct vertices by the
   face-walk bound. Adjacent vertices differ, occurrences cannot
   interleave, and each run has distinct vertices.
2. Two disjoint independent sets must each meet all three selected
   runs. Think of the two required B colors.
3. If there is a positive gap, some position of a double-position
   class uses a gap step. At least one required color must occur
   somewhere on the gaps, including their ends. Otherwise a class
   using a gap step cannot see both colors. Any other position of
   that class either uses another gap step or has only one edge.
4. If there is no gap, all the double-position classes have load
   two. If they use only layer two, the same reverse argument as
   above applies. Otherwise one has a first-layer edge ending at
   a junction of consecutive runs. Contracting A onto that endpoint
   there forces it to belong to all three runs. Its color has to
   be one of the two required colors.

For each pattern the program tries the 132 triangulations of an
ordered octagon, discarding chords that become loops and keeping
each adjacency once. It also tries reversing intervals between
visits to the same vertex, to depth three. Each reversal reflects
the components in that interval at the cut vertex and reverses
their order there. Their original adjacencies are preserved. The
new chords must defeat the colors on the **original** runs, as
in the [heptagon lemma](HEPTAGON.md). The search tests disjoint
independent sets. A second calculation checks the initial condition
and every proposed exclusion by enumerating proper vertex partitions
and intersecting their palettes directly.

Seven case and walk combinations [remain](octagon/expected.txt).
The leading number is the case and the last number counts candidate
pairs of independent sets on the unaugmented walk. The surviving
rows need not occur in any biplanar graph with the other required
properties. Conversely an unsuccessful local augmentation search
does not prove that the global coloring is impossible. This part is
computational evidence. The 22-edge problem remains open here.
The [next argument](SEVEN-WALKS.md) uses the locations of the
double-position contacts and the second B triangle to obtain
conditional order bounds.

To reproduce, use the [heptagon commands](HEPTAGON.md#finite-check)
with `f=examples/learn-earth-moon/octagon`. Both normal and address
and undefined-behavior sanitizer builds gave the saved output.

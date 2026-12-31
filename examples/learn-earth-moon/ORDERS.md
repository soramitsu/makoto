# Larger sides in the seven remaining 22-edge cases

**Proposed bounds.** Under the hypotheses and labeling of the
[seven-walk argument](SEVEN-WALKS.md), **|A| ≥ 18 and |B| ≥ 18**.
Thus a counterexample with such a cut would require at least 36
vertices. A [further step](RUNS18.md) would give **|B| ≥ 19** and
**at least 37 overall**. The [later argument](PENDANTS.md) would
also give **|A| ≥ 19**, hence at least 38 overall. These are the connected cases with both deficits five.
The [separate edge](SEPARATE.md) uses different assumptions.

## Inputs from the seven walks

Each side on n vertices has 6n−17 edges, requires nine colors and
has order at least fifteen. Neither is vertex-minimal nine-chromatic.
We use the following additional consequences of the
[degree argument](SEVEN-WALKS.md#internal-chromatic-numbers-and-degrees).

* A has minimum degree seven and a specified set S of eight vertices
  with different colors in every nine-coloring. S is not a clique.
* B has minimum degree six and two adjacent vertices u,v. The colors
  of both must occur on each of three runs in every nine-coloring.
  There is at most one vertex common to all runs. A member of {u,v}
  appearing on any run must be common to all three. In particular
  at least one of u,v is absent from all three runs.

A core J will mean an induced vertex-minimal nine-chromatic subgraph.
Any vertex in J can be a singleton color by first coloring its
deletion. Any nonadjacent pair in J can share a color by moving
one to the singleton class of the other. The minimum possible order
of J is eleven. At orders 11, 12, 13 and 14 use the respective
[edge bounds](SEVEN-WALKS.md#small-critical-graphs) of 50, 56,
61 and [65](FOURTEEN.md).

## The side with eight fixed colors

Choose a nonadjacent pair p,q in S. The induced graph A − {p,q}
still needs nine colors. An eight-coloring would let p,q share a
fresh ninth color. Choose J in that graph. Let R consist of **all**
vertices of A outside J, including p,q, and put r = |R|. The number
e of edges incident to R obeys

```text
7r − r(r−1)/2 + 1 ≤ e ≤ 6|A| − 17 − |E(J)|.
```

The extra one is for the missing edge pq. For |A| = 15 or 16 the
only possibilities are in the following table.

| Order of A | Order of J | r | Lower bound | Upper bound |
| ---: | ---: | ---: | ---: | ---: |
| 15 | 11 | 4 | 23 | 23 |
| 16 | 11 | 5 | 26 | 29 |
| 16 | 12 | 4 | 23 | 23 |
| 16 | 14 | 2 | 14 | 14 |

For r = 4 or 5 at most one vertex of R has degree above eight
in A. Indeed the sum of degrees in R is at most e + r(r−1)/2 − 1,
which is at most 28 or 38 respectively. Every vertex of R has at
most seven neighbors in J. Subtract from e at least
7(r−1) − (r−1)(r−2)/2 edges incident to the other vertices of R.

Every coloring of J therefore extends even after prescribing one
compatible color in R, or the same compatible color at p and q.
Color the possible vertex of degree above eight first if still
uncolored. It sees at most seven colors in J and at most one
additional prescribed color. Finish greedily.

Hence every vertex of S in R must be adjacent to every vertex of
S in J. Otherwise expose the latter as a singleton and give the
former its color. In particular p and q have at least 8−r common
neighbors in J. Their two numbers of neighbors in J sum to at most
e − 7(r−2) + (r−2)(r−3)/2 by accounting for the other r−2 vertices.
This is at most ten for r = 4 or eleven for r = 5. After subtracting
the common neighbors the union cannot cover J. Expose a vertex
outside that union as a singleton and give p and q its color, a
contradiction.

For r = 2 both p and q have degree seven. The same extension
argument applies, so both are adjacent to all six members of S in J.
Their neighborhoods thus cover at most eight of J's fourteen vertices.
Again expose a vertex missed by both and give p and q its color.
This proves |A| ≥ 17. We handle equality below.

## The side with three runs

Suppose |B| = 15, so B has 73 edges. Take a proper core J and put
R = B − J. As before write r for the order of R and e for the
number of edges incident to R. Each vertex of R has at most
e − 6(r−1) + (r−1)(r−2)/2 neighbors in J.

| Order of J | r | Maximum e | Maximum number of neighbors in J |
| ---: | ---: | ---: | ---: |
| 11 | 4 | 23 | 8 |
| 12 | 3 | 17 | 6 |
| 13 | 2 | 12 | 6 |
| 14 | 1 | 8 | 8 |

### Extending while avoiding one color

Fix a color C. If every vertex in R has at most seven neighbors
in J, we can extend any coloring of J avoiding C on R. This works
also after giving a single vertex of R the color C if compatible
with J, avoiding it on the rest. In the unassigned set repeatedly
remove a vertex having at most seven neighbors in J and the current
set combined. Reinsert in reverse order, avoiding C. An already
prescribed vertex of color C costs no further color.

The process cannot get stuck on a singleton. If stuck on k ≥ 2
vertices, at least 8k−k(k−1)/2 edges go from those vertices to J
or stay among them. The other r−k vertices require at least
6(r−k)−(r−k)(r−k−1)/2 incident edges in addition. The resulting
minima for r = 2,3,4 are respectively 15,21,26, above the table.

Choose a member y of {u,v} absent from all three runs. If y is
in J, expose it as a singleton and extend avoiding its color, a
contradiction. If y is in R, expose in J a nonneighbor of y which
is not common to the three runs. Such a vertex exists since J has
at least eleven vertices. Give y its color and avoid it elsewhere
in R. At least one run misses this color, again impossible.

### An exceptional vertex

It remains that some z in R has eight neighbors in J. The table
forces equality at order 11 or 14 for J. At order 11 the other
three vertices of R have minimum degree six with only fifteen edges
incident to them. They must form a triangle, have degree exactly
six and have at most four neighbors each in J. Thus z can always
be colored first and the others can be colored avoiding one color.

For **each** y in {u,v} absent from all runs we claim that y lies
in J and is nonadjacent to z. It cannot be z, since we could expose
a nonneighbor of z in J not common to all runs, give z that color
and avoid it on the rest of R. Nor can it be one of the possible
three other vertices. Among the eight neighbors of z in J, at
least four are nonneighbors of y. Expose one not common to the
three runs, give y its color and avoid it on the rest. Indeed z
already avoids that color and assigning it to y blocks no extra
color there. This proves y belongs to J.

Now expose y itself in J. The only possible vertex in R forced to
carry its color is z. In **every** such coloring the eight neighbors
of z in J must therefore see all eight colors other than that of y,
or we could give z a different color. In particular y is nonadjacent
to z. Give z the color of y, avoiding it on the rest. Thus z must
be the common vertex. Neither u nor v can be z, as they are adjacent
to one another. It follows that both are absent from all three runs,
and the conclusion applies to both of them.

### Why two forced singleton colors are impossible

Write T for the nonneighbors of z in J. It contains u and v.
No universal vertex of J belongs to T. Otherwise its singleton color
is available to z even when exposing whichever of u,v differs from
that vertex.

At order eleven, J is the [six-clique joined to a pentagon](GENERAL.md#cut-bounds).
In the complement the three members of T lie on the five-cycle.
Number this cycle so u = 0 and v = 2, possible since u,v are
nonadjacent in the complement. If the third member is 1, use
complement pairs 12 and 34 with singleton 0. The color on 12
is available to z, impossible. If the third member is 3 or 4,
the two remaining cycle vertices are adjacent in J. They form
a nine-clique with z and the six universal vertices.

At order fourteen J has exactly 65 edges. By [the equality analysis](FIFTEEN.md)
its complement has three isolates and one of the four eleven-vertex
templates there. T consists of six vertices in this component. If
the other five are independent in the complement they give a
nine-clique with z and the three universal vertices.

For a member y of T, fix it as a singleton in J. We call it blocked
if in every such coloring z has to join its class. The other ten
component vertices must form five complement pairs. Thus y is
blocked exactly when no perfect matching on those ten vertices uses
an edge inside T. The [checker](fifteen/main.mkt) also enumerates
the six-color partitions on the component plus z directly. In this
enumeration y is blocked if it never remains a singleton. It checks
equality of the two blocked sets for every choice of T, including
those with a forbidden clique.

| Template | Choices | Contain K₉ | Zero blocked | One blocked | At least two blocked |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 462 | 4 | 440 | 18 | 0 |
| 1 | 462 | 3 | 445 | 14 | 0 |
| 2 | 462 | 3 | 445 | 14 | 0 |
| 3 | 462 | 4 | 440 | 18 | 0 |

See the [second output table](fifteen/expected.txt). Run
`sh examples/learn-prizes/check.sh earth-moon` with the self-hosted
seed to repeat this calculation. Both u and v must be blocked,
contradicting the table. This proves the claimed bound on B.

These conditional arguments do not decide existence at larger orders.
At this stage it remains to exclude order 17 on A. The [three-run proof](RUNS16.md) addresses B at orders 16 and 17.

## Cores at order seventeen on A

Take |A| = 17 and use p,q,J,R from the first part. If J has order
12, 13 or 14, then r is 5, 4 or 3 and e is at most 29, 24 or 20,
respectively. The degree sum in R is at most 38, 29 or 22, so at most
one vertex has degree above eight. Subtracting the edges required
by the other r−1 vertices gives at most seven neighbors in J per
vertex of R. The two neighborhood sizes of p and q in J sum to at
most 11, 11 or 13, respectively. As before, expose a vertex they
both miss and give them that color. Hence these orders are impossible.

Only cores of order eleven or fifteen remain. In the first case
the core is a six-clique joined to a pentagon. In the second case
the two extra vertices p,q have degree sum at most 17 by the
[order-fifteen complement analysis](SPLIT-A.md). They cannot both
have degree at most eight. Otherwise the extension argument forces
both adjacent to all six members of S in J, while their neighborhoods
must cover J. This leaves one degree seven or eight and the other
nine or ten. Thus J has at most 69 edges in this case and its
complement is triangle-free. The [split-side enumeration](SPLIT-A.md)
uses extra assumptions on the two deleted vertices, so its final
exclusion does not apply here.

The [eleven-vertex argument](CORE11.md) now excludes the smaller
core. It uses the two forced sets of colors and the planar drawings.
The [fifteen-vertex argument](CORE15.md) excludes the larger core
by finding colorings through matchings in its complement. This
exhausts the possible orders of J, proving the proposed **|A| ≥ 18**.
The [three-run proof](RUNS16.md) rules out orders sixteen and
seventeen on B, the last step using the walk lengths and an
extra coloring from the drawings. This gives at least 36 vertices.
The [order-eighteen argument](RUNS18.md) uses the three runs to
exclude one more order on B, leaving eighteen on A and nineteen
on B as the first open sizes for these seven patterns.

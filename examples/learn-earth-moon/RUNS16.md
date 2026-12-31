# Avoiding a required color on three runs

**Proposed lemma.** Let B be a nine-chromatic biplanar graph of
order n, minimum degree at least six and at most 6n − 17 edges.
Let u,v be adjacent vertices and let three subsets of V(B) be
called runs. Suppose that

* at most one vertex belongs to all three runs,
* each of u,v either belongs to all three or lies outside their union,
* in every proper nine-coloring of B, each run contains both the color
  of u and the color of v.

Then **n ≥ 17**. These hypotheses hold on the B side of the
[seven connected patterns](SEVEN-WALKS.md). The proof also covers
order fifteen without the attachment calculation there. The
[additional argument for the actual runs](#order-seventeen-with-the-walk-hypotheses)
uses two more properties to reach **n ≥ 18** in the seven patterns.

## Choose the critical graph after choosing the missing vertex

Call a vertex common if it belongs to all three runs. Choose
y in {u,v} absent from all runs. The graph B − y still needs nine
colors. Otherwise use a fresh ninth color on y, absent from every
run. Choose an induced vertex-minimal nine-chromatic J in B − y.
Every vertex of J can be exposed as a singleton color by giving
its deletion eight colors.

Suppose n ≤ 16. Write R = V(B) − V(J), r = |R| and let e count
edges with at least one end in R. In particular y lies in R.
Use the [small critical bounds](SEVEN-WALKS.md#small-critical-graphs),
the [order-fourteen bound](FOURTEEN.md) and the
[order-fifteen complement bound](SPLIT-A.md#a-complement-bound).
The latter gives at least 68 edges, since at 69 or fewer the
complement is triangle-free and has at most 37 edges.

| Order of J | At least this many edges in J | Maximum r | Upper bound on e |
| ---: | ---: | ---: | ---: |
| 11 | 50 | 5 | 6r − 1 |
| 12 | 56 | 4 | 6r − 1 |
| 13 | 61 | 3 | 6r |
| 14 | 65 | 2 | 6r + 2 |
| 15 | 68 | 1 | 6r + 5 |

Any set of h vertices in R requires at least
`f(h) = 6h − h(h−1)/2` incident edges by minimum degree.
Thus a specified vertex of R has at most e − f(r−1) neighbors
in J. Two specified vertices of R together have at most e − f(r−2)
edges to J. The maxima by r are as follows.

| r | Maximum e | One vertex to J | Two vertices to J |
| ---: | ---: | ---: | ---: |
| 1 | 11 | 11 | — |
| 2 | 14 | 8 | 14 |
| 3 | 18 | 7 | 12 |
| 4 | 23 | 8 | 12 |
| 5 | 29 | 11 | 14 |

## Extending away from y

We aim to give y the singleton color C of a noncommon nonneighbor
x in J, avoiding C on R − {y}. The only vertex of the runs that
could carry C would then be x, so some run would miss C.

In R − {y} repeatedly remove a vertex with at most seven neighbors
in J and the current set combined. Reinserting in reverse order
always permits avoidance of C, even for neighbors of y. If the
process stops with k ≥ 2 vertices, their edges to J and among
themselves number at least 8k − k(k−1)/2. The other r−k vertices
require at least f(r−k) additional edges. For 2 ≤ k ≤ r−1, the
minimum of the sum at r = 3,4,5 is respectively 21,26,30, exceeding
the table. So there can be at most one vertex left.

Suppose such a vertex z remains. It sees at least eight vertices
of J and y sees at most six, by the two-vertex bound. Choose
x among the at least two J neighbors of z missed by y, avoiding
the possible common vertex. Expose x and give y its color C.
If z has just eight neighbors in J, one of them already uses C,
so z can avoid C. If z has at least nine, the table forces r = 5
and J of order eleven. This graph is a
[six-clique joined to a five-cycle](GENERAL.md#cut-bounds).
Call the six universal vertices hubs. Any outside vertex with at
least nine neighbors in J misses a hub. Otherwise it sees at least
three cycle vertices, including an adjacent pair, forming a
forbidden nine-clique with it and the six hubs. Give z the color
of a missed hub. That color is a singleton on J and differs from
C since x is adjacent to z. In both cases the reinsertion works.

Thus the removal must end with the empty set and y can have no
noncommon nonneighbor in J.

## One possible common vertex

Now y sees at least |J|−1 vertices of J. The tables force r = 5
and |J| = 11. Again y misses a hub, necessarily the common vertex
h, and sees every other vertex of J. The other member w of {u,v}
is adjacent to y, so differs from h and is absent from all runs.

In either case below give y the color of h. Each of the four other
vertices in R has at most four neighbors in J by the two-vertex
bound. Together the four have at most 29−10 = 19 incident edges,
giving degree sum at most 19+6 = 25. Since the minimum degree
is six, each has degree at most seven in B.

If w belongs to J, expose w as a singleton in J and avoid its
color on the rest of R. The degree bound allows this greedily.

If w belongs to R, choose a nonneighbor x of w in J other than h,
possible since w sees at most four vertices of J. Expose x, give
w that color and avoid it on the rest of R, again greedily.
Only x could carry the color of w on the runs. In either case
some run misses the required color, the last contradiction.

## Order seventeen with the walk hypotheses

Assume in addition that

* each run contains at most four vertices and the first at most three,
* there is some nine-coloring of B in which a color occurring in the
  first run is absent from another run.

Both hold for the [seven walks](SEVEN-WALKS.md#setup). For the second
property contract the connected A onto any noncommon vertex of the
first run in layer one and delete A in layer two. In a nine-coloring
of this smaller graph the center has a color unique among the first
walk contacts. Thus that color is absent from a run missing the center.
The existence of this coloring uses the minimum-order counterexample
hypothesis of that setting.

We claim that **n = 17 is also impossible**. Suppose otherwise, so
B has at most 85 edges. Again call a member of {u,v} absent if it
lies outside all runs. Fix the coloring in the second property.
Each absent y has degree at least eight. Indeed keeping the other
vertices fixed, every color available to y has to occur in all three
runs. The first run has at most three colors, one of them absent from
another run. A second one belongs to the other member of {u,v},
adjacent to y. Thus just one color is available.

Here is a related observation. Suppose we retain a set W of
vertices other than y and can remove the remaining
vertices outside W ∪ {y} one at a time with at most seven neighbors
among W and the still unremoved vertices other than y. Then
**y has at least seven neighbors in W**, and at least eight unless
the other member w of {u,v} is absent and outside W.

In fact keep the fixed coloring on W. Give y any color C missing
from its neighbors in W and reinsert the other vertices avoiding
C. Then C must already be present on W in each of the runs, since
y is absent. At most two such colors exist by the fixed coloring.
If w is in W, its color is one of the two but is unavailable to y.
If w is common and outside W, it occupies one of the at most three
places of the first run. Another place carries the color missing
from some run. At most one place remains to supply a possible C
on W. In either case y has at least eight neighbors in W.

### Delete two vertices

Let y be **any** absent member of {u,v}. For **each** noncommon
nonneighbor x of y, B − {y,x} still needs nine colors. Otherwise
give both a fresh ninth color, missing a run that omits x. Choose
an induced vertex-minimal nine-chromatic J in B − {y,x}, and let
R,r,e have their earlier meanings, now with n = 17.

Remove vertices of R − {y} as in the observation, keeping J.
Let K be the set left when no further removal is possible, and
k its order. Thus W = V(J) ∪ K is a possible retained set.
The edges inside K and from K to J number at least
g(k) = 8k − k(k−1)/2. Count separately the edges from y to W.
The remaining r−k−1 vertices require at least f(r−k−1) additional
edges by minimum degree. If y has only seven neighbors in W,
these remaining vertices include w of degree at least eight, so
the last bound increases by two. Hence in all cases

```text
e ≥ g(k) + 8 + f(r−k−1).
```

Use the edge bounds on J from the first table. The last column
minimizes this lower bound on e over 2 ≤ k ≤ r−1.

| Order of J | r | Maximum e | Bound at k = 1 | Minimum at k ≥ 2 |
| ---: | ---: | ---: | ---: | ---: |
| 11 | 6 | 35 | 34 | 38 |
| 12 | 5 | 29 | 31 | 34 |
| 13 | 4 | 24 | 27 | 29 |
| 14 | 3 | 20 | 22 | 23 |
| 15 | 2 | 17 | 16 | — |

Thus k ≤ 1. For k = 0 any noncommon nonneighbor of y in J can
be exposed as a singleton, giving y that color and avoiding it on
the rest of R. The resulting color misses a run, impossible.
Hence y sees at least |J|−1 vertices in J. The bound e − f(r−1)
on this number is respectively 15,11,9,9,11 down the table.
Thus only orders eleven and twelve are possible if K is empty.

### An empty K

Suppose k = 0. In both possible orders of J, y misses exactly
one vertex h of J, necessarily common.
It cannot see all of J since B is nine-colorable. Write w for
the other member of {u,v}. Since w is adjacent to y it differs
from h, hence is absent.

In the order-eleven case h is a hub by the nine-clique argument
above. At order twelve we have e = 29 and J has 56 edges.
By [the small order analysis](GENERAL.md#cut-bounds)
the complement of J is triangle-free with five isolates and a
component on seven vertices. Again h must be a hub. Otherwise
y sees five hubs and six component vertices. If those six contain an
independent triple in the complement, this gives a nine-clique
with the hubs and y. Such a triple exists in any triangle-free
graph on six vertices. Indeed three neighbors of any vertex work,
or among three nonneighbors two are nonadjacent and work with
that vertex.

In each case assign y the singleton color of h in any coloring of
J. For order twelve the four vertices in R − {y} have at most
29 − 11 = 18 incident edges, so all have degree six. Thus w
belongs to J. Expose w as a singleton there and color the four
greedily avoiding its color, impossible.

For order eleven the five vertices in R − {y} have at most
35 − 10 = 25 incident edges. Each sees at most 25 − f(4) = 7
vertices of J ∪ {y}. They can be removed as before with J and y
retained. A stuck set of size j ≥ 1 would cost at least
g(j) + f(5−j), whose minimum for 1 ≤ j ≤ 5 is 26. The same
holds for any subset of these five. If w belongs to J, expose
w and extend avoiding its color. Otherwise expose a nonneighbor
of w in J other than h, give w that color and avoid it on the
other four. Both cases miss a run. This excludes k = 0.

### One vertex left at order eleven

Suppose J has order eleven and K = {z}. Write N for neighborhoods
restricted to J. Since the other four vertices need f(4) = 18
incident edges, we have

```text
|N(y)| + |N(z)| + [yz is an edge] ≤ 17,     |N(z)| ≥ 8.
```

If z misses a hub, it can always take that hub's color. Any
noncommon nonneighbor t of y in J other than this hub can be exposed
as a singleton, so y can take its color and avoid it on reinsertion.
If no such t exists, then y misses exactly two vertices in J, the
common vertex and that hub, since |N(y)| ≤ 9. Now |N(z)| = 8,
so expose a nonneighbor of z other than the missed hub, give z
that color and y the hub's color. Again y's color misses a run.

Thus z sees all six hubs and exactly two cycle vertices, which must
be adjacent in the **complement** by the nine-clique bound.
In the complement five-cycle, number the vertices 0,1,2,3,4 in
cyclic order so z sees 0 and 4 in J. We can expose any vertex t
of J **except possibly 2** and still color z differently from t.
For a hub, expose any cycle vertex missed by z and use its color
on z. For t = 0 or 4 use the singleton t and pair consecutively
along the remaining four-vertex path. One pair is contained in
{1,2,3} and supplies z. For t = 1 or 3 use the same path pairing,
which again contains a pair in {1,2,3}.

Consequently y sees all these vertices except possibly the common
one. Otherwise use the exposed color on y and avoid it on
reinsertion. As |N(y)| ≤ 9, the two vertices missed by y are 2
and the common vertex. The latter must be a hub h, since seeing
all hubs and three cycle vertices is impossible. Equality in the
displayed bound forces y,z nonadjacent and the four other vertices
to have degree six. Hence the other member w of {u,v} differs
from h, is absent, has degree at least eight, and lies in J.
It differs from 2 by adjacency to y. Expose w as above, color z
differently, give y the color of h and color the four others
avoiding the color of w. This is impossible.

### One vertex left at order fifteen

The only remaining case has R = {y,x} and K = {x}. Suppose x
has degree eight. If x has a noncommon neighbor t in J missed
by y, expose t and give y its color. Since x sees that color
already, it can avoid it. Thus all neighbors of x outside N(y)
are common, where N again refers to J. As y has degree at most
nine, the union of the neighborhoods has size at most ten.
There are at least five vertices missed by both. Choose a run
missing x. It has at most four vertices, so one vertex missed
by both is outside this run. Expose it and give x,y its color,
missing the run.

Thus x has degree nine, y has degree eight and J has 68 edges.
The complement of J is triangle-free with two isolates by the
[order-fifteen structure](SPLIT-A.md#the-possible-graphs-after-two-isolates-are-removed).
The two corresponding hubs are adjacent to x. If x missed a hub,
expose any noncommon nonneighbor of y in J other than that hub.
Give y its color and x the hub color, again impossible.

Recall that this conclusion holds for **every** noncommon
nonneighbor x of y. If there exists one, y has degree eight,
so there are at least seven choices of x. Let D be the complement
of B − y. Every such deletion D − x is triangle-free. Hence D is
triangle-free, since some choice avoids any specified triangle.
It has at least two isolates, since the two hubs for any one
deletion are also adjacent to x in B. A vertex of degree at least
seven in D would have seven independent neighbors, giving a
nine-clique in B with those isolates. Thus D has at most
14·6/2 = 42 edges. But B − y has at most 85−8 = 77 edges,
leaving at least 120−77 = 43 in D.

### If no such x exists

Every absent member y of {u,v} must therefore see every other
vertex except possibly the common vertex h. If y sees all others,
B − y admits an eight-coloring by restricting a nine-coloring of
B, already impossible. Hence h exists and is missed by y.
The other member w is adjacent to y, differs from h and is absent,
so also misses only h. In B − y give h the color of w. All vertices
other than h and y were adjacent to y in B, so this modification
of a nine-coloring uses at most eight colors. This last
contradiction proves **|B| ≥ 18**, hence **at least 36 vertices**
with [the bound on A](ORDERS.md#cores-at-order-seventeen-on-a).
The [next step](RUNS18.md) addresses order eighteen on B.

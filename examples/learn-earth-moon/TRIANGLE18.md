# Excluding the rainbow set at order eighteen

**Proposed theorem.** Suppose B is a nine-chromatic biplanar graph
of order eighteen with 92 edges and minimum degree at least eight.
There is no nine-set S using all nine colors in every nine-coloring.
This would give **|B| ≥ 19** and hence **at least 38 vertices** in
the [four separate-edge cases](SEPARATE.md), using the previous
[reductions on B](RAINBOW18.md) and the [bound on A](MIDDLE18.md).
The argument only needs one of the two sets.

We first prove a lemma about the critical deletions. The final
argument uses it for missing edges inside S **and** inside its
complementary nine-set.

## A critical graph on sixteen vertices

**Lemma.** Let J be a vertex-minimal nine-chromatic graph on
sixteen vertices, with at most 74 edges. Its complement has no
triangle.

Suppose instead that T is an independent triple in J. Then J − T
has chromatic number eight by criticality and the possibility of
using one further color on T. Take an induced vertex-minimal
eight-chromatic graph there. We claim it is a clique C on eight
vertices.

Indeed a vertex-minimal eight-chromatic graph cannot have order
nine. Its missing edges cannot contain two disjoint edges or a
triangle, so they form a star and it contains an eight-clique.
For larger orders use [Gallai’s edge bound](https://kostochk.web.illinois.edu/docs/2016/cca14-y.pdf#page=2) as in the [earlier reduction](RAINBOW18.md#critical-deletions),
now with chromatic number eight. As before, a minimal eight-chromatic
subgraph uses all the vertices of the critical graph. At order j
the bound is (7j + (j−8)(16−j))/2 − 1. The other r = 16−j vertices
of J require at least 8r − r(r−1)/2 + 3 incident edges since they
include T and J has minimum degree at least eight.

| j | Edges in the critical graph | Further edges | Total at least |
| ---: | ---: | ---: | ---: |
| 10 | 40 | 36 | 76 |
| 11 | 45 | 33 | 78 |
| 12 | 49 | 29 | 78 |
| 13 | 52 | 24 | 76 |

All exceed 74, proving the claim. Write U for the remaining five
vertices outside C and T. Use eight distinct colors on C and label
the colors by its vertices. Our goal is an eight-coloring of J.
The list of a vertex outside C consists of the colors of its
nonneighbors in C. No list is empty since a nine-clique would
use fewer vertices than J, contrary to vertex-minimality.

We will also use that any vertex of J has either zero or at least
two nonneighbors in J. If it has exactly one, deleting that
nonneighbor leaves a graph with an eight-coloring in which the
vertex is universal and has a singleton color. Its nonneighbor
can join that color, impossible.

### The budget

Write m for the number of edges within U and a(u) for the number
of neighbors of u in C. Let t₁,t₂,t₃ be the vertices of T with
lists L₁,L₂,L₃. Write bᵢ for the number of neighbors of tᵢ in U,
δᵢ for its degree minus eight in J and δ for the sum of the δᵢ.
The edges touching T number 24 + δ, so

```text
Σ a(u) + m ≤ 74 − 28 − 24 − δ = 22 − δ,
|Lᵢ| = bᵢ − δᵢ.
```

The degree sum on U is at least forty. Subtracting the first
inequality gives

```text
Σ |Lᵢ| ≥ 18 − m ≥ 8.
```

All lists omit at least one common color by the
[disconnected-complement argument](RAINBOW18.md#a-large-degree-and-a-bipartition).
It applies to this J because it has at most 74 edges and is
vertex-minimal nine-chromatic. The resulting universal vertex is
in C, since otherwise C would extend to a nine-clique. Hence the
three lists on T together use at most seven colors, and some two
intersect.

### A vertex with a short list on U

Every vertex of U has degree at least five in J − T, since it
loses at most three neighbors. Thus any h vertices of U account
for at least f(h) = 5h − h(h−1)/2 edges inside U or from U to C.

Suppose a(w) ≥ 6 for some w in U. Choose a color for w and a
compatible coloring of T from their lists. There exists one since
the induced graph on C, w and T is proper in J, so has an
eight-coloring that can be relabeled on C. Of such choices take
one minimizing the number of colors on T.

Try to remove the other four vertices of U successively whenever
the colors of their neighbors in C, w and T, together with the
number of neighbors still to remove, total at most seven. Count
each already used color only once. Removal of all four would give
an eight-coloring by reinsertion in reverse order.

If k vertices get stuck, their edges to C or w or among themselves
number at least 5k − k(k−1)/2, since T supplies at most three
colors. The other 4−k unassigned vertices require f(4−k) additional
edges. These bounds count disjoint edges and neither uses the
a(w) edges from w to C. For k = 1,2,3 the sum is 17,18,17,
above the budget 22 − δ − a(w) ≤ 16.

Thus all four are stuck. Their neighbors in T must contribute at
least

```text
8·4 − 6 − (22 − δ − a(w)) ≥ 10 + δ
```

color incidences, counting at each vertex the distinct colors
seen on T. Here six allows for counting the edges within the
four twice. In particular T uses three colors and sends at least
10 + δ edges to the four. But after fixing w and deleting its
color from the lists of its T neighbors, the sum of the three
list sizes is at least the number of edges to the four minus δ,
by |Lᵢ| = bᵢ − δᵢ. This is at least ten. The lists are nonempty
by the chosen coloring and two must intersect. We could therefore
color T with at most two colors while keeping w fixed, a
contradiction.

### Coloring U after two colors suffice for T

We may assume a(u) ≤ 5 throughout U. Take **any** assignment
from the lists of T using at most two colors. Try the same
removal procedure on U. A stuck set of size k costs at least

```text
6k − k(k−1)/2 + f(5−k)
```

edges inside U or to C. At k = 2,3,4 this gives 23,24,23, all too
many. A singleton cannot get stuck because a(u) ≤ 5. Thus all
five are stuck. Let P(u) denote the remaining list of u after
the colors of its T neighbors have also been excluded. We have

```text
6 − a(u) ≤ |P(u)| ≤ degree of u within U.
```

Summing gives 30 − (22 − δ − m) ≤ 2m and hence m ≥ 8 + δ.
Recall also that a(u) is at least five minus its degree in U.

**Eight edges in U.** We have equality throughout, so the lists
have the respective degrees in U as their sizes. The graph U is
connected even after deleting any one vertex, since at most two
edges are missing from the complete graph. It is not regular since
the degree sum is sixteen. Thus some adjacent u,v have lists of
different sizes. Give the one with the larger list a color missing
at the other, then greedily color the rest in order of decreasing
distance from the other vertex in the remaining graph. Each
nonfinal vertex still has an uncolored neighbor, and the final
one has a neighbor using a color outside its list. This suffices.

**Nine or ten edges in U.** Seek distinct colors from the five
lists P(u). We have Σ a(u) ≤ 13 for nine edges and at most twelve
for ten. Hall failure on k vertices requires a(u) ≥ 7−k for each
of them. All remaining vertices have a(u) ≥ 2, since
6 − a(u) ≤ |P(u)| ≤ 4. A singleton failure is impossible.
For k = 2,3,4 we would need

```text
Σ a(u) ≥ k(7−k) + 2(5−k) = 16, 16, 14 respectively.
```

These all exceed thirteen. It remains that the full union has size at most four. At least
four colors are absent, at most two of which are used on T. Thus
at least two vertices of C see **all** of U. Let X be the set of
these vertices. Each contributes five to Σ a(u), so |X| = 2.
In particular both colors on X must be omitted by T in this
assignment and T must use two colors. The union of the five lists
has size exactly four.

If m = 9, at most three incidences with these four colors are
missing over the five lists, since Σ (a(u) − 2) ≤ 3. Merge the
two nonadjacent vertices of U into one request with list the
intersection. The four resulting requests still miss at most
three entries in total. Hall failure on k of them would require
at least k(5−k) ≥ 4 omissions. Thus these requests can be met.

### The last complete U

Now U is a clique of size five. Since **every** assignment on T
using at most two colors has to fail, none can use a color of X.
If a member of X has any nonneighbor in T it has at least two by
the nonneighbor observation, as it already sees all of U and the
rest of C. Those two could use its color and the third could use
any listed color. Thus both members of X are universal.

Write r = Σ (a(u) − 2). Then 0 ≤ r ≤ 2 and δ ≤ 2−r. At most
six colors occur in the lists on T. No color occurs in all three
lists since we could use just that one. Call i eligible if the
other two lists intersect, so that we may color their vertices
alike and use any member of Lᵢ at tᵢ. At least one index is eligible.

For an eligible i, each nonneighbor of tᵢ in U must be adjacent
to **every** vertex of C named by Lᵢ. Otherwise use the missed
color on tᵢ and a shared color on the other two. This puts the
color of tᵢ into the union of the remaining lists on U, together
with the four colors outside X and the chosen two. Indeed each
of those four is seen from C by at most r vertices of U, so it
occurs in some remaining list. The resulting union of at least
five permits a coloring by the preceding Hall bounds.

In fact bᵢ = 5 for every eligible i. If bᵢ < 5 then
`(5−bᵢ)|Lᵢ| ≤ r` by the preceding paragraph. This forces
1 ≤ |Lᵢ| ≤ 2, but bᵢ ≤ |Lᵢ| + 2−r would then give
`(5−bᵢ)|Lᵢ| ≥ (3+r−|Lᵢ|)|Lᵢ| > r`.

If two indices are eligible, their two list sizes sum to at least
10 − δ ≥ 8, so they intersect and the third index is eligible
as well. Then the total list size is at least 15 − δ ≥ 13,
impossible on six colors with no common color. Relabel the unique
eligible index as 3. Both L₁,L₂ are disjoint from L₃, and for
i = 1,2 we have

```text
bᵢ ≤ 6 − |L₃| + δᵢ = 1 + δ₃ + δᵢ ≤ 3−r.
```

Choose distinct colors from L₁,L₂. This is possible since both
are nonempty and their sizes sum to at least 8 − |L₃| ≥ 3.
Use any color of L₃ as a third color. For i = 1,2 at least
2+r vertices of U miss tᵢ and at most r see its chosen vertex
of C. Thus we can separately assign distinct vertices of U
the first and second colors. The other three vertices can use
the three remaining colors outside X and the three chosen colors.
At most r ≤ 2 of these nine incidences are forbidden, too few for
a Hall failure. This completes the eight-coloring and proves the
lemma.

## Using both halves of the eighteen vertices

Return to the hypotheses of the theorem, write D for the complement
of B and R for the nine vertices outside S. By the
[order-eighteen reduction](RAINBOW18.md) B has minimum degree nine.
Deleting the ends of **any** edge of D within S or within R leaves
a vertex-minimal nine-chromatic J with at most 74 edges. For S this
is the critical deletion in the reduction. For R the same proof
applies. An eight-coloring of the deletion would allow using a
fresh color on the two deleted vertices, leaving that color absent
from S. The edge table and degree bounds then give exactly the
same conclusion.

In particular every triangle in D must meet every such edge, by
the lemma. Also a triangle of D cannot contain two vertices of S.
Otherwise deleting those two leaves a third vertex missed by both
in B, violating the coverage condition in the reduction.

There is an isolated vertex h in D. Indeed each deletion within S
leaves at least one isolate, so D has a vertex of degree zero or
one by coverage. A leaf would have degree sixteen in B and could
not be an endpoint of any edge of D within S by the degree-sum
bound of 22. Its sole neighbor in D must be an endpoint of every
such edge, since the critical complement left after deletion
cannot have a leaf. Thus all edges in D within S share one endpoint
p. The leaf would have to lie outside S, since it misses p in B.
But then it and S − p form a forbidden nine-clique in B.

The vertex h belongs to S since its color in B is a singleton.
There must be a triangle in D, since the other seventeen vertices
of B have only eight colors available. There is an edge of D in S
by the nine-clique obstruction, and at least two by the
[critical deletion argument](RAINBOW18.md#critical-deletions).
Every triangle meets all these edges and contains at most one
vertex of S. Thus there is a unique vertex p of S on all these
edges and on every triangle.

Fix a triangle pab, so a,b lie in R. Every edge of D in R must
meet ab. The graph on R has no triangle and it has two disjoint
edges, since otherwise all its edges would form a star and eight
independent vertices in R would give a nine-clique in B with h.
These two edges must have the form ax and by with x,y distinct
outside {a,b}. Every triangle must meet both of them and ab.
Thus the only triangle is pab. Indeed choosing a and y, or b
and x, for the two vertices on R would give a triangle in R.

The remaining vertices besides h,p,a,b form two independent
sevens in D, namely S − {p,h} and R − {a,b}. Each of p,a,b
has a neighbor in both sevens or would form an independent nine
with one seven and h. Their three neighborhoods in the two sevens
are disjoint since no other triangle is possible. If one of
p,a,b has i,j neighbors in the two sevens respectively, at least
ij edges between the sevens are missing to avoid a triangle.
These losses are disjoint. Since i,j ≥ 1, we have i + j − ij ≤ 1.
Counting the three triangle edges, the cross edges between the
sevens and the edges to the triangle gives

```text
|E(D)| ≤ 3 + 49 + Σ(i + j − ij) ≤ 55,
```

contradicting |E(D)| = 153 − 92 = 61. This proves the proposed
theorem under the stated assumptions.

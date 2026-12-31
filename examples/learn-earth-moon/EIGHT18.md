# Critical deletions on the side with eight fixed colors

**Proposed reduction.** In the seven [connected 22-edge cases](SEVEN-WALKS.md),
suppose A has eighteen vertices. Let S be either forced eight-set.
For every nonadjacent pair p,q in S, choose any vertex-minimal
nine-chromatic induced J in A − {p,q}. Then **J cannot have order
sixteen, fourteen or thirteen**. This leaves eleven, twelve and fifteen. A
[further argument](TWO-ORDERS.md) treats twelve and fifteen. These
conclusions apply only to the specified cuts.

We use that A has 91 edges, minimum degree seven and chromatic
number nine. Every nine-coloring gives distinct colors on S,
and S cannot be a clique by the [terminal contraction](SEVEN-WALKS.md#internal-chromatic-numbers-and-degrees).
Thus there is a choice of p,q, and the deletion still needs nine
colors since p,q could otherwise share a fresh ninth color. Each
vertex of J can be exposed as a singleton color by eight-coloring
its deletion. A has no nine-clique by biplanarity.

Put j = |J| and r = 18−j. By the [critical edge bounds](RAINBOW18.md#critical-deletions)
we have the following budgets on the number e of edges touching
R = A − J, which includes p,q.

| j | r | Maximum e |
| ---: | ---: | ---: |
| 11 | 7 | 41 |
| 12 | 6 | 35 |
| 13 | 5 | 30 |
| 14 | 4 | 26 |
| 15 | 3 | 23 |
| 16 | 2 | 21 |

## Orders thirteen and fourteen

In these two cases the sets of neighbors of p and q inside J
have total size at most

```text
e − 7(r−2) + (r−2)(r−3)/2,
```

by charging all edges touching the other r−2 vertices first.
This gives 12 for j = 13 and 13 for j = 14. Expose a vertex
missed by both as a singleton color and assign that color to
both p,q.

To finish, call a vertex of R high if its degree in A is at least
nine. Each remaining vertex has at most seven neighbors inside J.
Indeed the other r−1 vertices of R cost at least
7(r−1) − (r−1)(r−2)/2 + 1 edges since they include the missing
pair p,q. Thus if at most one high vertex remains we can color
it first, avoiding those seven colors and the shared color of p,q.
The rest extend greedily.

The degree sum on R is at most e + r(r−1)/2 − 1, giving 39 for
j = 13 and 31 for j = 14. Two high vertices can therefore remain
only at j = 13 with equality. Both have degree nine, and R is a
clique minus pq. Both see the repeated color and so can be colored
greedily in either order. This always violates the distinctness
of colors on S.

## If any deletion leaves sixteen

Suppose J has order sixteen. The neighborhoods of p and q cover
J, since we could expose any missed singleton and give both p,q
its color. Thus d(p)+d(q) ≥ 16, writing d for degree in A. Also
every vertex other than p,q has degree at least nine in A since
J has minimum degree eight.

**Every other such deletion also leaves a critical sixteen.**
Indeed the total shortfall of degrees below nine in A is at
most two, since the two exceptional degrees are at least seven
and sum to at least sixteen. For a different nonadjacent pair
a,b in S the incident edge count for its corresponding R satisfies

```text
e ≥ 9r − 2 − r(r−1)/2 + 1.
```

The extra one accounts for ab. At orders eleven through fifteen
this gives 41,38,34,29,23. Only orders eleven and fifteen could
fit, both with equality. Thus R induces a clique minus ab and
all its degrees in A are at most nine.

At eleven, a,b have at most four neighbors each in the core.
Expose a vertex missed by both and give them its color. The
other vertices can be colored greedily as they each see a repeated
color at a,b. At fifteen, write t for the third vertex in R.
The two vertices a,b each have at most eight neighbors in the
core since both see t. The shortfall of two is either one degree seven or two degrees eight. The latter
would force p and q both into R, impossible since ab is the
only missing edge there. If the degree-seven vertex belongs to
{a,b}, their combined number of neighbors in the core is at
most fourteen. Expose a missed singleton, color them alike
and then color t using that it sees a repeated color. If t has
degree seven, assign either a or b any compatible color. The other
has a choice since they are nonadjacent, then t extends greedily. Thus each sees all of S in the core, at least five
common neighbors, again leaving a missed singleton. Every case
contradicts distinctness on S.

### A star of missing edges

Write D for the complement of A. For every D edge pq within S,
D − {p,q} has at least 120 − (91−16) = 45 edges. It has an
isolate by the [disconnected-complement argument](RAINBOW18.md#a-large-degree-and-a-bipartition),
which only needs more than forty edges. It has no leaf since
in the critical graph a vertex missing just one adjacency could
share the other's singleton color after deleting that other vertex
and using eight colors. Also no triangle of D can contain pq by
coverage.

There are at least two D edges within S. Otherwise the endpoints
of the only one share six neighbors in A and have to cover sixteen
vertices, requiring degree sum at least 22. All these D edges form
a star, as follows.

* If some endpoint p has degree at most eight in A then any D
  edge within S must contain p by the minimum degree away from
  its endpoints.
* Otherwise every D edge within S leaves a critical sixteen with
  at most 91−18 = 73 edges in A. Thus its complementary deletion
  is [triangle-free](TRIANGLE18.md#a-critical-graph-on-sixteen-vertices).
  If D has a triangle it meets every such edge and contains at
  most one vertex of S. That one vertex gives the center.
  If D is triangle-free there can be no isolate in D, since nine
  cliques covering eighteen vertices would have to be nine pairs.
  An isolate after deleting one such edge therefore comes from a
  leaf of D adjacent to an endpoint p, by coverage. Every other
  deletion must remove either the leaf or p, since otherwise the
  leaf survives. Its only incident edge contains p.

Let p now denote the center, X its k ≥ 2 neighbors within S in D.
Let L = D − p. Each L − q with q in X has an isolate, and this
is an isolate of L. Indeed a leaf attached to q would survive
deleting another member of X, since X is independent in L. Fix
one such isolate h and let H = L − h.

### The neighborhood of X

Since S − p is a clique in A, for q in X the endpoints p,q share
at least 7−k A neighbors. Thus d(p)+d(q) ≥ 23−k. If all these
degree sums are at least seventeen then each L − q is triangle-free
by the sixteen-vertex lemma. So L is triangle-free, as no triangle
contains two members of X.

The only exceptional case is k = 7. A leaf of the
star cannot have degree at most eight in A, since another deletion
avoids it. Thus d(p) = 7 in the exceptional case. If any sum is
seventeen or more, a triangle in L must contain each such q. In
fact no such sum is possible. The ten vertices of L outside X
include at least three having no L neighbor in X, since by coverage
every L neighbor of X must be one of the seven A neighbors of p.
Those three vertices together induce a triangle in L, as any two
nonadjacent ones would form an independent nine with X. Thus every
sum must be sixteen. All seven members of X have degree nine in A,
and hence seven in L. Thus they see the same seven vertices in L.
Those 49 edges and the triangle account for all 136−91+7 = 52
edges in L, leaving no isolate. This excludes the exception.

Consequently H is triangle-free on sixteen vertices with no
independent eight, since h would extend it to nine. By the
[sixteen-vertex bound](RUNS18.md#a-bound-on-sixteen-vertices)
and the absence of edges at h,

```text
45 + d(p) = |E(H)| ≤ 53.
```

Hence d(p) ≤ 8. The set X lies in H since L has no isolate in
X. Indeed an isolate q there has d(q) = 16, exceeding the
degree-sum bound with p. The union of the neighborhoods of X in H has size t ≤ k+1,
since it lies among the neighbors of p in A outside S by coverage,
and 7−k neighbors of p already lie in S. At k = 7 this leaves
a vertex outside X missing X, giving an independent eight.

For 2 ≤ k ≤ 6 count at most seven edges per vertex of the
neighborhood, by triangle-freeness and the independence bound.
The remaining edges lie on the 16−k−t vertices outside X and
its neighborhood, giving by Mantel's theorem

```text
|E(H)| ≤ 7t + ⌊(16−k−t)²/4⌋.
```

The bound is nondecreasing in t here since 16−k ≤ 14. At k+1
it gives 51,48,47,48,51 respectively, below 45+7. This proves
the exclusion of sixteen.

# Seven vertices outside an eleven-vertex core

**Proposed reduction.** Continue the [order-18 argument](EIGHT18.md)
and the [exclusions of 12 and 15](TWO-ORDERS.md) for the seven
[connected patterns](SEVEN-WALKS.md). Take a missing pair p,q in
the specified eight-set S and an eleven-vertex critical J in
A − {p,q}. Of the seven vertices outside J, call those with
at least seven neighbors in J high. The proposed argument leaves **zero or one high vertex**.
With none, S induces a clique minus one edge. With one, that
vertex belongs to S and all missing edges in S meet it. This
still allows an eighteen-vertex side at this step. The
[one-high reduction](ONE-HIGH.md) and [drawing argument](PENDANTS.md)
would exclude that order. Independent review of the reductions is needed.

## Common facts

By the [critical structure](GENERAL.md#cut-bounds), J is a six-clique
of universal vertices called hubs, joined to a five-cycle. Its 50
edges leave 41 edges touching R = A − J. Use the [two prescribed
sets](SEVEN-WALKS.md#a-reverse-coloring-observation) S and W, each
of size eight, with the same eight distinct colors in every
nine-coloring of A. Every contact with B belongs to S or W.
Degrees in A are at least seven. Outside S they are at least eight.
Indeed a member of W − S with at most seven neighbors can take at
least two colors in a palette of nine, with all other vertices fixed.
Only one preserves the required palette. Vertices outside both sets
have degree at least nine by minimality in the whole graph.

There are at most two high vertices, since three would require
21 edges into J and the other four cost at least 28−6 = 22.
Let H consist of J and the high vertices. Call the rest L and write
F = S ∩ H. Throughout, an H coloring means a proper coloring using the
nine available colors. Any vertex in J can have a singleton color in
J and any nonadjacent pair there can have the same color.

Every J coloring extends to H. A high vertex with at most eight
neighbors in J can always follow J. If it has more, it must miss
a hub. Seeing all hubs and three cycle vertices gives a nine-clique,
since two of the three are adjacent. A missed hub has a unique color.
If there are two high vertices t,z with k,l neighbors in J and
b edges between them, then k+l+b ≤ 16 by reserving 35−10 = 25 edges
for L. When adjacent one of them has just seven neighbors in J,
so color that vertex last.

### Extending from H

Every H coloring extends to A, even after a compatible prescription
of one color on one vertex of L, or of the same color on two
nonadjacent vertices of L. For two high vertices the five low vertices
cost at most 27 edges. Their degree sum is at most 37, so at most one
has degree over eight. It has at most five neighbors in H by reserving
22 edges for the other four. Color it first if needed, then the rest.

For zero or one high vertex, remove unassigned low vertices one by
one when they have at most seven neighbors in H and the remaining
unassigned set combined. Reinsert in reverse, avoiding the prescribed
color. With one high vertex, at most 34 edges touch six low vertices,
each with at most seven neighbors in H. A stuck set of size j between
two and five would cost at least

```text
8j − j(j−1)/2 + 7(6−j) − (6−j)(5−j)/2 ≥ 37.
```

The first term counts edges to H or within the stuck set, the second
counts every edge touching the other low vertices. With no high
vertex each low vertex has at most six neighbors in H. Sizes one
and two cannot get stuck. For sizes three, four and five replace
6 by 7 in the second term, getting 43,44,43. At size six the first
term costs 33 edges and the seventh vertex at least seven. The
remaining six have total degree within those six and H at most
41−7+15 = 49. This last bound alone is insufficient. We address
size six below before using the single prescription in this case.
Once the single prescription is established, one can choose a
compatible color for a first low vertex to obtain an unrestricted
extension.

In particular, when the prescription property holds, every vertex
of S ∩ L must see all colors of F within H in every H coloring.
Any missing color could be prescribed to repeat it on S. Also S ∩ J
is a clique, since any nonedge could share a color in J and that
coloring would extend to A. For two
nonadjacent members of S ∩ L their H neighborhoods must additionally
cover all nine colors between them. Their sizes thus sum to at least
9+|F|.

## No high vertex

Here the two-vertex prescription works immediately since at most
five vertices remain. For any missing pair in S ∩ R the two J
neighborhoods cover J by testing missed singleton colors. Their
sizes are therefore at least five each, and at least one is six.

We first justify single prescriptions and avoidance of a color on
the whole of R. A stuck set of six for the removal argument must
contain at least one of p,q. The other five vertices in the stuck
set have at least eight neighbors each there or in J. Counting the
edges of the set and to J, at most 34 are allowed. Thus at most
one internal edge is missing. If none is missing the retained
endpoint has at least 5+5 = 10 neighbors there or in J, and the
degree sum exceeds 49. If one edge is missing then the degree sum
is at most 48, but the retained endpoint has at least 5+4 = 9.
Thus no six can get stuck. To start removal without a prescription
we need a degree-seven vertex. If all degrees in R are at least
eight, the five other than p,q cost at least 40−10 = 30, leaving
at most eleven edges to J for p,q. Single prescriptions already
work, so both must see S ∩ J, a nonempty set, by exposure. That
would require at least twelve edges. Hence any color can be avoided
on R.

It follows that S ∩ J consists of one vertex c. Every missing pair
inside S ∩ R has two neighborhoods of size six covering J with
intersection {c}. Also all seven vertices of R belong to S, each
adjacent to c. We have W = S. In fact any member of W ∩ J other
than c can be exposed in J and its color avoided on R, contradicting
the palette equality.

At most three vertices of R have six neighbors in J. Four would
cost 24 edges and the other three at least 21−3 = 18. The missing
edges in S form a star with one or two edges. A triangle of missing
edges would require three pairwise complementary five-subsets of
J − {c}, impossible. The drawing count below excludes two edges.

## One high vertex

Denote it by t. Write T for its k neighbors in J, C = S ∩ J
and M = J − T. If t belongs to S then it sees all of C. Otherwise
it could take the singleton color of a missed member. In that case
every member of C must also be adjacent to each vertex of S ∩ L.
To see this, expose the member in J. Since t must differ from it,
we can test the singleton color on each low vertex. When t is
outside S, we use color counting without assuming those adjacencies.

Suppose p,q are both low. Here we may take any missing pair
in S ∩ L with the same J, since the argument only needs this
pair to be outside J. Their H neighborhoods have total size
at most 41−k−22 = 19−k. They must see at least 9+|F| ≥ 11
colors counted with multiplicity, so k ≤ 8. Write P,Q for the
J neighborhoods of p,q and b for their number of edges to t.

* At k = 7, t has at least two choices in any J coloring. Thus
  P ∪ Q covers J by exposure, and C ⊆ P ∩ Q. The budget of twelve
  forces |C| = 1 and b = 0. Then t belongs to S, as |F| ≥ 2.
  Both endpoints must see every vertex of M by exposing it and
  giving t its singleton color. This contradicts |P ∩ Q| = 1.
* At k = 8, b = 0 is impossible since p,q would need to cover J
  and share C without any help from t. Thus |P|+|Q| ≤ 10.
  We have T ⊆ P ∪ Q by exposure. As T cannot be a clique,
  color J making two of T equal. Now t has at least two choices,
  so P ∪ Q must display all nine colors. If t is outside S,
  both P and Q must display the colors of C, since t can avoid
  either specified color. That requires at least 9+2 = 11 neighbors
  counted with multiplicity. If t belongs to S, C ⊆ P ∩ Q and
  thus b = 1. The endpoint missing t must see all of M by exposure.
  Together with T that covers eleven vertices, again impossible.

Therefore t is in S, all of S ∩ L forms a clique and the missing
edges in S are exactly those from t to some low vertices. If y
misses t, then it sees C and all of M. In particular
|C|+11−k ≤ 6 and k ≤ 10. The latter follows by excluding a
nine-clique. See the [one-high continuation](ONE-HIGH.md).

## Two high vertices

Let u count the vertices of L outside S and let w count the
missing edges in L. The degree sum on L gives
35+u ≤ 27+10−w, so u+w ≤ 2. Each of the 5−u members of S ∩ L
needs at least 3+u neighbors in H. Its total degree is thus at
least seven plus u minus its number of missing edges in L.
Summing and using the degree bound eight on the others gives

```text
35 + u + (5−u)u − 2w ≤ 37−w.
```

This excludes u = 1 and 2. All five lows belong to S. Any missing
pair there would need at least 9+3 = 12 edges to H, whereas the
other three lows cost at least 18 of the available 27. Hence L
is a clique, F has size three and there are at most
27−10 = 17 edges from L to H. Each low vertex needs three, and
any single one has at most 19−k−l−b such neighbors by the full
budget of 41.

### Testing a missing edge to a high vertex

Suppose a low vertex y misses a high vertex t in S. The
[Makoto check](core11pair/main.mkt) labels the two high vertices
11 and 12, with t first. It tries their neighborhoods in J and
possible mutual edge subject to k,l ≥ 7 and k+l+b ≤ 16.
The six hubs are ordered by membership in those two neighborhoods
to remove permutations. Their names play no other role. A clique
in a subset of J takes the available hubs and at most one edge
of the cycle. The code excludes an eight-clique in either neighborhood
and, for adjacent high vertices, a seven-clique in their intersection.
Each would complete a nine-clique.

For each surviving H, try all five possible partitions of the
pentagon into two pairs and one singleton. These exhaust its
three-colorings up to color names. Assign the two high vertices
all compatible colors. The program asserts each partition extends.
It enumerates every three-set F containing t whose colors are always
distinct. To choose the H neighbors of y, require them to intersect
every class containing a member of F in every H coloring. On the
first class still missed, branch over its vertices except t. The
search stops only at coverage, an empty choice, or exhaustion of
19−k−l−b slots. This necessary condition allows y any neighbors
other than t within the budget.

| Stage | Count |
| --- | ---: |
| Neighborhood and edge choices | 11,433 |
| After excluding nine-cliques | 9,898 |
| Choices with F always differently colored | 242,457 |
| Surviving covers | 0 |

As a control, dropping the nine-clique test gives 1,270 choices
with a cover among the cases extending every J partition. Tests
also check a feasible cover, an insufficient budget, a forbidden
edge and a missing coloring. The [output](core11pair/expected.txt)
lists the control before the zero. Ordinary and sanitizer builds
agree. Both [finite checks](TWO-ORDERS.md#independent-finite-check-for-order-twelve)
run as part of `sh examples/learn-prizes/check.sh earth-moon`.

### The resulting single missing edge

The prescribed missing pair p,q outside J must now be the two high
vertices, which are nonadjacent. Let c be the third member of F,
in J. It is adjacent to both by exposure, since the two high
vertices can be colored independently. Each low member of S must
also see c, by exposing it and testing its color. Thus S induces a
clique minus pq.

We have W = S. First, any H coloring extends avoiding a specified
color on L. In the removal argument each vertex has at most five
neighbors in H, and for stuck sets of sizes one through five the
cost lower bound 8j−j(j−1)/2 + 7(5−j)−(5−j)(4−j)/2 is at least
30, above 27. Thus W ∩ H can use only the colors of F in every
H coloring. Since it has at least three members, it has exactly
those colors. Each of p,q can change color in some H coloring while
all other vertices stay fixed. With seven or fewer neighbors in J
this is immediate, and with eight we can make two nonadjacent
neighbors share a color. With nine one of the two nonneighbors is
a hub, and exposing the other gives two choices. Thus W must contain
p,q. Exposing c now shows it contains c as well. Since |L| = 5
we have W = S.

At most two edges join L to J − {c}, because the clique in L
and the edges to F cost 10+15 = 25. The drawing count finishes
the exclusion.

## Drawing count for zero or two high vertices

In both cases W = S, with all missing edges of S forming a star
of size a = 1 or 2. Write X = A − S = J − {c}. Each layer of
the whole graph is a simple triangulation. No edge joins X to B.
The layers of A are edge-disjoint and B is connected in each layer,
as in the [earlier drawing obstruction](CORE11.md#a-drawing-obstruction).
Some missing pair p,q has no path with interior in X in either layer.
Otherwise in each layer contract every component of X touching the
star center onto that center. All missing star edges would be present
in the union. Contracting B in each layer would complete a biplanar
nine-clique.

For each component of X in each layer let n be its size and d
the number of its different neighbors in S. We have d ≥ 3 by
3-connectivity. At most one of p,q occurs among these neighbors.
Besides that possible endpoint and c, each further neighbor requires
an extra edge to X. In the two-high case there are at most two such
edges over both layers. With no high vertex and a = 1 there are
at most four, since 91−27−50 = 14 edges run from S − {c} to X
and p,q use ten. With no high vertex and a = 2 the three endpoints
of the star use all 91−26−50 = 15 such edges, five each. Thus in
that last case every d is three.

In the other cases summing d−2 over all components in both layers
gives at most four. There are at least two components counted across
the layers, so d ≤ 5 for each. We give details of the planar count
to allow for repeated vertices on a face.

If every d is three, each triple of neighbors is a separating
triangle in its layer, by the [triangulation argument](CORE11.md#a-drawing-obstruction).
Indeed the component on X is separated from B by the triple.
Thus at most 3(n+3)−6−3 = 3n edges touch this component, by
including the three triangle edges and applying the simple planar
edge bound. Over both layers this allows at most 60 edges touching
X. But at least 91−(28−a) = 63+a edges must touch X.

This settles two cases. For two high vertices the sum of d−2 is
at most two, so every d is three. For zero high vertices and two
missing edges we already saw that every d is three. Both cases
are impossible.

## Remaining cases

With no high vertex and one missing edge there must be at least
one d of four or five. The sum bound allows at most three components
counted across the two layers, since a d of four spends two of
the four available units. One cannot simply treat all neighborhoods
as simple polygon boundaries. Deleting a component can leave an
isolated vertex, and the walk on a face can repeat vertices. A next
test is to enumerate the small possible boundary walks, preserving
the incidences of c and the two endpoints.

With one high vertex, test the contact patterns when a low vertex
must see all of M instead of t. The size of M is between one and
four. If it is one, the missed vertex is a hub and t must have its
color, so arguments assuming they can be colored differently
would be invalid. The [new drawing argument](PENDANTS.md) treats both cases without assuming a simple boundary walk.

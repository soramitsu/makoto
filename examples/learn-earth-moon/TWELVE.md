# Twelve exterior vertices over two host triangulations

**Proposed theorem.** Let G be a finite simple graph that is the union of two
planar graphs. Let H be an induced host on p ≥ 4 vertices with
6p − 12 edges. Every proper coloring of H from nine names extends
when each connected component of G − H has order at most twelve.

We first prove this when every exterior vertex sees at most four
distinct host colors. [The last step](#removing-the-list-size-restriction)
uses the [eleven-vertex result with one edge of slack](SLACK.md) to
remove this restriction. The proof uses the [nonalternating base
case](NINE.md) and the triangle argument in [ELEVEN.md](ELEVEN.md).
This is a private hand proof without a priority claim, formal
verification or external review.

## Relation to earlier work

The hypothesis concerns the number of added vertices per component,
including components using several host faces in a single layer.
[The triangular patch argument](https://rstation.ai/r/earth_moon/posts/97)
covers up to fourteen vertices in one triangular face in each layer.
[Paper 40, Theorem 13](https://rstation.ai/problems/earth_moon/papers/40)
covers up to eighteen exterior vertices when at least 6n − 17 edges
are present among those n vertices. Neither of these additional
restrictions is imposed here. For prior complement and list estimates
see [Paper 65, Theorem 9](https://rstation.ai/problems/earth_moon/papers/65).

## Setup and two contractions

Work with one component at a time. Assume for now that the exterior
lists all have size at least five. Suppose an extension fails.
By the eleven-vertex result, there are twelve exterior vertices V,
and every proper subset is colorable with the fixed host. Write L(v)
for the available names at v, and m(v) = 9 − |L(v)| for the number
forbidden by the host. Thus 0 ≤ m(v) ≤ 4. Write D for the complement
of G[V], d(v) for degree in D, and f(S) for the number of D-edges in S.
Use f = f(V), and let M(S) sum m on S.

Use the two contractions from [ELEVEN.md](ELEVEN.md#two-consequences-of-triangulation).
Both host layers triangulate. An eight-clique in the exterior cannot
have all its vertices adjacent to a set disjoint from it that induces
a connected graph in each layer. Contracting this set separately in
each layer would give a biplanar nine-clique, contrary to
[Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x). We can
take this set to be H together with any vertices having m = 4,
since four host contacts force at least one in each layer. Also,
a seven-clique cannot have two names universally forbidden by H.
This is the two-root construction in
[Paper 39, Lemma 4](https://rstation.ai/problems/earth_moon/papers/39/v1).

## Accounting for shared colors

There are 66 − f exterior edges and room for at most 72 edges beyond
the host. Since m(v) is a lower bound on the necessary host contacts,
M(V) ≤ 6 + f. A vertex with a list longer than its exterior degree
could be colored last. Therefore
`s(v) = m(v) + 2 − d(v) ≥ 0`. In particular d(v) ≤ 6. Summing gives

```text
2f ≤ M(V) + 24 ≤ 30 + f,       f ≤ 30,       M(V) ≤ 36.
```

Subtracting the D-degree sum on T for any partition V = S ∪ T yields

```text
M(S) + ∑_{v in T} s(v) ≤ 6 + 2|T| + f(S) − f(T).          (1)
```

We will repeatedly give the same color to vertices pairwise
nonadjacent in G and withhold that color from all remaining lists.
Failure persists even under this stronger restriction. Pass to an
inclusion-minimal failure on the remaining vertices.

For any such minimal failure on n vertices with lists J, its list
union has size at most n − 1. Indeed a system of distinct
representatives would suffice. Maximize the number of vertices in a
subset minus the size of its list union. If a proper subset attains
this positive maximum, color it by minimality. Hall's condition on
the remainder after withholding that union follows by maximality,
a contradiction.

Write R for the complement on those n vertices, k for its edge count,
δ(v) = n − 1 − deg_R(v) − |J(v)| ≥ 0, and B = k + ∑ δ. Initially
δ = s and B ≤ 30. After giving a common name to two ends of an
R-edge, or to the three vertices of an R-triangle, write S for the
new minimal failure, t for its size and B′ for the new quantity.
Put j = 1 for a pair and j = 3 for a triangle. Then

```text
t(n − 1 − t) + B′ + u ≤ B − j,                            (2)
```

where u counts vertices in S whose lists already lacked the chosen
name. In fact δ′(v) equals δ(v) plus the R-degree from v to the
outside of S, minus n − 1 − t, minus one if that name was absent.
Thus the right side before bounding it is B minus the R-edges
entirely outside S and the δ-values outside S. In equality with
B − j there are exactly j such edges and all those δ-values vanish.

## The first shared name

Every D-edge admits a shared name since its two lists have size at
least five. We can also start from any D-triangle admitting a common
name. After this first step all remaining lists have size at least
four. If the minimal failure has size h then

```text
5 ≤ h ≤ 10,          h(11 − h) + B ≤ 30 − j.
```

Sizes five and six are impossible. For h = 7 we have B ≤ 1. In the
clique case the original list union on the seven has size at most
seven by restoring one name, contradicting the two-root construction.
With one missing edge all reduced lists have their degree sizes in a
palette of at most six. The two nonadjacent vertices have five names
each and can share one, leaving five names for the other five vertices.

For h = 8 we have B ≤ 5. An eight-clique would have original list union
of size at most eight, so all vertices would see H. Otherwise a missing
edge has a common name in the reduced palette of at most seven.
Sharing it gives 4 ≤ t ≤ 6 and t(7 − t) ≤ 4 by (2), impossible.

### Ruling out h = 9

Here B ≤ 11. Use J and R for this failure on nine vertices. Every
R-edge whose ends share a J-name leaves all seven remaining vertices in the next
minimal failure, since 4 ≤ t ≤ 7 and t(8 − t) ≤ 10. Its B′ is at
most three. The seven must form a clique. Indeed on any missing pair
the two complement degrees sum to at most k′ + 1, where k′ counts
the missing edges on the seven. Their two lists therefore total at
least 12 − (k′ + 1) − (3 − k′) = 8 in a union of at most six. A
further shared name would leave 3 ≤ t′ ≤ 5 and t′(6 − t′) ≤ 2.
This is impossible. The seven-clique sees the host at every vertex,
since restoring the two names gives a union of size at most eight.

If R contains two disjoint edges, neither can share a J-name since
the other edge would remain. Each pair partitions the same eight-name
palette into two four-sets. On their four endpoints F,

```text
16 = ∑_{v in F} (deg_R(v) + δ(v)) ≤ B + e(R[F]).
```

Thus R[F] has at least five edges. Every edge with a disjoint partner
has complementary four-lists. This rules out a complete graph on F.
With five edges, the four edges having partners form a four-cycle
with alternating complementary lists P and Q. The remaining diagonal
in R has identical lists, say P. Sharing any name there leaves the
seven-clique just proved, whose J-union therefore has size at most
seven. This union contains Q, so some name of P is absent. Use that
name on the diagonal and color the other seven by minimality on the
nine, a contradiction.

If R has no two disjoint edges, it is empty, a star or a triangle
with possible isolates. The empty case gives a nine-clique. The
[triangle argument in ELEVEN.md](ELEVEN.md#the-triangle) applies
verbatim. It needs only a minimal nine-vertex failure, lists of size
at least four in at most eight names, B ≤ 12 and the seven-clique
conclusion for a shareable pair, all established here.

For a star, deleting the center leaves an eight-clique. If a star
edge can share a J-name, the other seven see H, and its leaf sees H
too because its J-list has size at most seven. This contradicts
contraction. Otherwise the center has four J-names, so originally
it had five and m = 4. Contract H together with the center.
Every leaf sees H by the same degree bound and every isolate of R
sees the center. This also gives a forbidden nine-clique.

### Consequences

No triangle of D admits a common name, since starting with one would
leave at most nine vertices. In particular **D has no four-clique**.
Four lists with at least five names would require twenty appearances,
whereas each of the nine names could appear at most twice.

For every D-edge and every choice of shared name, **all ten remaining
vertices are a minimal failure**, with B ≤ 19. Consequently a vertex y
with m(y) = 0 has d(y) ≤ 1. Otherwise choose two D-neighbors and
delete them and y from D. An edge still exists since an independent
set of nine in D would be a forbidden nine-clique in G. Sharing a
name on that edge leaves y with eight names but degree at most seven
in the ten-vertex exterior graph.

## Two and three pairs with distinct shared names

Take two disjoint D-edges that can receive distinct shared names.
After the second step, (2) gives 4 ≤ t ≤ 8 and t(9 − t) + B′ ≤ 18.
Sizes four and five are impossible. For t = 6 equality holds. In the
intermediate ten-vertex failure the four vertices outside these six
have just one edge in the complement, and all four have δ = 0.
Color the six by minimality on the ten. The other four induce a
diamond, the graph obtained from a four-clique by deleting an edge,
and retain lists at least as large as their internal degrees.

Such a diamond is colorable. Shrink the two nonadjacent tips' lists
to size two and the two central lists to size three. If the tips
can share, color them together and then the centers. Otherwise one
tip can use a name outside the first center's list, since the two
tips have four names together. Color the other tip arbitrarily, then
the second center, then the first. This excludes t = 6.

For t = 7 we have B′ ≤ 4. As in the preceding seven-vertex argument,
a missing pair would have lists totaling at least seven in a palette
of at most six. Sharing would give t′(6 − t′) ≤ 3 with 3 ≤ t′ ≤ 5.
So these seven form a clique and each sees H.

For t = 8 all eight vertices remaining after the two pairs form the
minimal failure and B′ ≤ 10. Each vertex with m = 0 must be isolated
in their complement, since its list still has seven names. If a
third disjoint pair can receive a third distinct name, (2) gives
3 ≤ t′ ≤ 6 and t′(7 − t′) + B″ ≤ 9. Thus t′ = 6 and B″ ≤ 3.
A missing pair would have lists totaling at least six in a palette
of at most five. Sharing would give t″(5 − t″) ≤ 2 for 2 ≤ t″ ≤ 4,
again impossible. The six form a clique, and each sees H by restoring
three names to a palette of size at most five.

In particular, **if three disjoint D-edges can receive three distinct
shared names, all six unmatched vertices see H**. In the t = 7 case,
the one discarded vertex must be an endpoint of the third D-edge.

## Four disjoint edges are impossible

Fix a matching of four D-edges. For each pair take the intersection
of its original lists. All four intersections are nonempty.

If no two pairs can use distinct names, all four intersections are
the same singleton. Each of the eight endpoints has a five-list and
contains this common name. Their induced graph in D is triangle-free,
so has at most sixteen edges by Mantel's theorem. Equation (1) bounds
the sum of their m-values by 6 + 8 + 16 = 30, less than 32.

Otherwise give two pairs distinct names c and e. Two disjoint
D-edges remain, so t = 7 is impossible. In the eight-vertex failure,
write F for the four endpoints of these two remaining pairs. Neither
pair can share a remaining name, since the third step would leave
the other pair in a six-clique. Thus their four lists total at most
fourteen entries, using the seven-name palette in each pair. Hence

```text
14 ≤ ∑_{v in F} (deg_R(v) + δ(v)) ≤ B′ + e(R[F]).
```

Here R is the remaining complement. By (2), B′ ≤ 10 − u, where u
counts omissions of c and e in the original lists on F, counting
both separately. Indeed all four vertices survive both steps.
Consequently f(F) ≥ 4 + u. Since D has no four-clique, u ≤ 1.
If u = 1, one of c,e belongs to all four original lists, so D[F] is
triangle-free and has at most four edges, impossible. Thus u = 0.
Both remaining pairs have intersection exactly {c,e}. Reversing
the roles of the first and last two pairs shows that all four
intersections are {c,e}.

Every set F of two matching pairs now has exactly four D-edges
and B′ = 10 for the corresponding reduction. Summing over the six
choices of F counts the four matching edges three times each and
the other edges once. Thus there are 24 − 8 = 16 D-edges on the
eight matching endpoints S.
All eight contain c, so by the equality case of Mantel's theorem
D[S] is the complete bipartite graph with parts of size four.
Any pair can be taken first, and equality in (2) at both steps
implies s(v) = 0 on every endpoint. Thus d(v) = m(v) + 2 there.
Each pair has at most eleven list entries together, so M(S) ≥ 28.
At least 28 + 16 − 32 = 12 edges of D go from S to the outside.

Any outside vertex with such an edge can replace its neighbor's
partner in the matching. The other three pairs still have intersection
{c,e}, so the preceding argument applies and the new endpoint has
both names and m ≥ 3. There can be at most two such outside vertices,
since M(V) ≤ 36. Each touches at most four members of S in D, since
it contains c and its neighbors in S must be independent in D.
This contradicts the twelve crossing edges just required.

## The maximum matching has size three

Write α for the independence number of D. We have α ≤ 8 by the
nine-clique obstruction. Equivalently at least four vertices are
needed to cover the D-edges. The endpoints of a maximum matching
cover them, so its size is at least two.

Suppose this size is two, with pairs ab and cd. Every endpoint has
a D-neighbor outside the four, since three vertices cannot cover D.
For each pair, both endpoints must see the same single outside vertex
in D. Otherwise replace the pair by two disjoint edges. If the
outside vertices coincide, the common vertex together with two
vertices covering D on the four endpoints would cover D.
Those two vertices exist because D has no four-clique. If the outside
vertices differ, we have two disjoint triangles. Any edge between
a member of ab and a member of cd gives a matching of three using
the two remaining endpoints and their outside neighbors. Thus D has
just six edges. Each triangle requires at least nine omissions since
it has no common name. This contradicts M(V) ≤ 6 + 6.

We therefore have a matching of size three and none of size four.

## Excluding α = 8

Let Y be an independent set of size eight in D and X its four-vertex
complement. In G, Y is a clique. Some y in Y has m = 0, since otherwise
we can contract H. At most one member of X has m = 4. Indeed if there
were two, contract both together with H. Every member of Y with m = 0
has D-degree at most one, so is adjacent in G to at least one of them.
If x in X has m = 4, the same contraction with just x forces a
vertex y of Y with m = 0 whose sole D-neighbor is x.

### A zero-contact leaf in Y

Whenever possible choose a member y of Y with m = 0 and a single
D-neighbor x, giving priority to the x with m = 4 if present.
Write R = D − x. Every edge of R has at least two shared names,
since X ∖ {x} covers R and its members have lists of size at least
six. R has a matching of size two by deleting x from a maximum
matching of D.

Choose any two disjoint edges of R and give them distinct names.
The vertex y is isolated in R and remains unmatched. The eight
remaining vertices include the D-edge xy. They cannot all be a
minimal failure since a vertex with m = 0 would have to be isolated
in that remaining complement. The seven-clique alternative therefore
holds, discarding y since every member of the seven sees H. Thus
there is no third disjoint edge in R. Moreover x has a host contact
and every other D-neighbor of x, and every vertex other than y with
m = 0, is covered by **every** two-edge matching of R.

Call any vertex covered by every such matching essential. There must
be an essential vertex. Otherwise x sees all of Y ∖ {y} in G and every
vertex of that set sees H. Replacing y with x gives an eight-clique
whose vertices all see H.

For each essential w, R − w has no two disjoint edges and needs at
least two vertices to cover its edges. Otherwise adding x,w to a
one-vertex cover would cover D. So R − w is a triangle and isolates.
If w alone is essential, D − {y,w} consists of a triangle and isolates,
since x has no other possible neighbor there. Its ten vertices all
see H and contain an exterior eight-clique in G, impossible.

If w and u are both essential, deleting either from R leaves a
triangle with isolates. The intersection of these two remaining
graphs has either one edge or a triangle. With one edge, its two
ends together with w,u form a diamond or a four-clique. The former
would give a two-vertex cover of R and the latter is forbidden.
With a triangle, R consists of this triangle and the separate edge
wu, which is needed for a two-edge matching. Only w,u are essential.
Then x has at most three neighbors in D, namely y,w,u. This gives
f ≤ 7. The triangle requires nine omissions and the five isolated
vertices of R other than y all see H. Hence M(V) ≥ 14 > 6 + f.

### No zero-contact leaf in Y

Now some y of Y with m = 0 is isolated in D, and every member of X
has m ≤ 3. Every D-edge admits at least two shared names. There must
be an edge inside X, since otherwise D is bipartite and Kőnig's
theorem gives a three-vertex cover.

There is a three-edge matching using an edge inside X. To prove it,
start with any three-edge matching. If all its edges go between X
and Y, choose an edge ab inside X, and write c,d for the other two
vertices of X. Each has a neighbor in Y in D by minimality of the
cover X. If c,d have distinct representatives among these neighbors,
match them and use ab. Otherwise both have the same single neighbor.
Then cd is an edge of D, since otherwise replacing c,d by their
common neighbor makes a smaller cover. The original three crossing
edges must therefore match both a and b into Y, and we can use cd
with those two edges.

The internal pair has at least three shared names. Give the two other
pairs different names, then choose a third name for the internal pair.
All unmatched vertices must see H, contradicting our isolated y.

## Excluding α ≤ 7

The Tutte–Berge matching formula for a maximum matching of three on
twelve vertices gives a set of s vertices whose removal leaves at
least 6 + s odd components. Taking one vertex per component is an
independent set in D, so s ≤ 1.

If s = 1, the seven components must all be odd cliques, since α ≤ 7.
As D has no four-clique, these are two triangles and five singletons.
The removed vertex has degree at most six. Thus f ≤ 12 and M(V) ≤ 18.
The two triangles require all eighteen omissions, leaving none for
the removed vertex. Its degree is then at most two, so f < 12, a
contradiction.

If s = 0, there are six odd components and at most one even component.
With seven components all are cliques, so there is one edge, two
triangles and four singletons. Again eighteen omissions are impossible.
With six components, at most one is not a clique and each has
independence number at most two. The possible orders greater than one
are 3,3,3 or 5,3 or 7.

* With 3,3,3 at least two are triangles and f ≤ 9, impossible.
* With 5,3 the smaller component is a triangle, since the larger one
  cannot be complete. The larger component has at most eight edges
  by Turán's theorem for graphs without a four-clique. A second
  triangle would need M(V) ≥ 18 > 6 + 11. So the five-vertex
  component is triangle-free with independence number two, hence a
  five-cycle. Now f = 8, leaving at most five omissions outside the
  triangle. Match any four of the cycle vertices in two pairs, and
  take one edge in the triangle. The two cycle pairs each admit at
  least four names since the total omissions on the cycle are at
  most five. Assign the triangle pair first, then the two cycle pairs
  using distinct names. The four isolates and the unmatched cycle
  vertex must see H. Varying that vertex forces nine omissions
  outside the triangle, a contradiction.

### One component of order seven

Write S for that component. Each color occurs on a triangle-free
subset of S in D, since no D-triangle has a common name. Such a
subset has at most five vertices by the elementary Ramsey number
R(3,3) = 6 and α(D[S]) ≤ 2. On five vertices it must induce a
five-cycle. Indeed every vertex then has degree at most two in the
graph and in its complement.

By Turán's theorem, f ≤ 16. Since M(V) ≤ 22, the seven lists have
at least 63 − 22 = 41 entries. At least five names occur five times
on S, since otherwise the total is at most 4·5 + 5·4 = 40. Each
vertex misses at most four names, hence lies on one of these induced
five-cycles. It follows that every vertex has at least two nonneighbors
in S. One five-cycle accounts for five missing edges, and the two
remaining vertices account for at least three more. Thus f ≤ 13 and
M(V) ≤ 19. Also M(S) ≥ 63 − 9·5 = 18, so f ≥ 12 and some isolate
outside S has m = 0.

Deleting any vertex of S leaves a perfect matching on the other six.
Otherwise Tutte's theorem gives a set of b vertices whose removal
from those six leaves at least b + 2 odd components. Independence
number at most two forces b = 0 and two odd cliques. A five-clique
is impossible, while two triangles would give at most six edges
plus at most four at the deleted vertex, contradicting f ≥ 12.

If possible, delete a vertex with m = 4 from S, otherwise delete
any vertex. Take a perfect matching of the remaining six. At most
three matched vertices have m = 4 since M(V) ≤ 19. The three pair
intersections admit distinct representatives. Indeed two pairs with
the same singleton intersection would require m = 4 on four endpoints.
And if all three intersections together used at most two names, each
pair would have at most eleven list entries together, requiring
at least 21 omissions. Hall's theorem now applies. This leaves the
zero-contact isolate unmatched, our final contradiction.

This proves the five-name list case.

## Removing the list size restriction

Use the same fixed drawings on the component and host as in
[SLACK.md](SLACK.md). An exterior vertex with six host neighbors has three
in each layer. Coloring and absorbing it leaves a triangulated host
and eleven vertices. With five neighbors it sees three corners in
one layer and two in the other. Give it an available name different
from the fixed name on the opposite corner of the resulting quadrangle.
This prevents alternation in the inherited drawing. In both cases
the eleven-vertex result now finishes the component. No vertex can
have more than six host neighbors. If all have at most four, the
five-name list case applies. This completes the proof.

## Consequence for a smallest counterexample

Suppose G has the fewest vertices among biplanar graphs requiring
at least ten colors. For any **proper** induced H of order p ≥ 4,
some component of G − H must have order at least

| Edges of H | Minimum order of a largest component |
| --- | ---: |
| 6p − 12 | 13 |
| 6p − 13 | 12 |

In the first row H admits a nine-coloring by minimality. In the
second row temporarily delete the exterior. Draw a diagonal across
the quadrangle in that layer if the two corners are not already
adjacent in H. The resulting graph has order p and is biplanar.
By minimality it has a nine-coloring, giving different colors on
the diagonal. Use that coloring on H in the original drawings.
The quadrangle cannot alternate, so the eleven-vertex lemma applies.
Both rows concern only proper induced hosts of the given density.
There is no assertion that such a host must exist.

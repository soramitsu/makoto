# Three independent triples and a shared pair

**Proposed conditional result.** In each of the [seven connected
22-edge patterns](SEVEN-WALKS.md), if B has order nineteen, then
after deleting **any** absent required vertex y, the remainder has
at least three independent triples. Two of those triples share a
pair of vertices. Equivalently the complement D of B − y has at
least three triangles and some edge lies in two triangles.

If there are exactly three triples, they cannot all share the same
pair. This continues the cases of [zero triangles](RUNS19.md) and
[one triangle](ONE-TRIPLE.md). The new argument is by hand and uses
the same hypotheses. A [further argument](FOUR-TRIPLES.md) also excludes exactly three.
More complicated arrangements of triangles remain open. It does not establish a new order
bound or the existence of a ten-chromatic biplanar graph.

## Color and matching conventions

Use E = |E(D)| ≥ 64, Y the 74−E nonneighbors of y in B, and w
the other required vertex. A clique of D is a color class of B − y.
A partition into eight such classes would allow a ninth color at
y alone, forbidden. In any partition into nine cliques, if a singleton
belongs to Y, give y its color. That singleton must be the only common
walk vertex h. In this case w must be absent and lie in a class of
size at least three. This is the [exposure argument](ONE-TRIPLE.md).
The independence number of D is at most eight.

## First suppose no edge belongs to two triangles

Let r be the maximum number of vertex-disjoint triangles, and put
z = 18−3r. Each vertex outside a chosen triangle has at most one
neighbor in it, called its contact. The edges between two chosen
triangles form a matching. The remaining z vertices induce a
triangle-free graph. Hence

```text
E ≤ 3r + 3r(r−1)/2 + rz + ⌊z²/4⌋.
```

For r = 4,5,6 this gives 63,62,63. For r = 3 the remaining nine
vertices need at least nineteen edges. The [odd-cycle bound](ONE-TRIPLE.md#locating-eight-independent-vertices)
would give at most seventeen in a nonbipartite graph. The only
bipartite possibility is a four-by-five cut with at most one edge
missing. Four matching edges, a singleton and the three triangles
give eight classes, impossible.

### Two disjoint triangles

For r = 2 fix disjoint triangles T₁,T₂. The remaining graph R
on twelve vertices needs at least 31 edges and cannot have a
perfect matching. In the nonbipartite case equality is required in
the odd-cycle bound. A shortest five-cycle leaves a complete
three-by-four bipartite graph, each outside vertex meeting the
cycle twice. Match one vertex of the larger part to the cycle,
then match the remaining three-by-three cut and four-vertex path.

Thus R is bipartite. Its part sizes are 6,6 or 5,7 or 4,8.
A complete m-by-m cut missing fewer than m edges has a perfect
matching, since a Hall obstruction of size k costs at least
k(m−k+1) missing edges. This excludes 6,6. For the other sizes
let P be the smaller part and L the larger. Count one loss for
each missing P to L edge, each absent contact of a vertex of R
with one of T₁,T₂, and each edge short of three between the
two triangles. The total losses are

```text
|P|·|L| + 33 − E,
```

at most one for 4,8 and four for 5,7.

In the 4,8 case every member of T₁ has a neighbor in L, since
L is an independent eight. At least three vertices of P have all
their edges to L and a contact with T₁. Each such contact t has
exactly one neighbor in L, or the edge from the chosen vertex
to t belongs to two triangles. The three t must be distinct,
or the edge from t to its unique neighbor in L belongs to two
triangles. This gives only three contacts from L to T₁. At least
seven are required.

For 5,7 the following colorings settle the possible contact patterns.

1. **No member of L lies in Y.** For any ℓ in L, choose one of the
   triangles Tᵢ. It has at least three contacts from L, so pair one
   member with a neighbor in L other than ℓ and pair the other two
   together. Match P to the other five vertices of L apart from ℓ.
   At most four edges are missing. Use the untouched triangle as
   one class. This exposes ℓ as a singleton in a nine-coloring,
   with only the untouched triangle large enough to contain w if
   ℓ belongs to Y. Repeating with the triangles exchanged would
   force w into both.
2. **Neither Tᵢ can have all three members contacted by L.**
   Otherwise each of its members can be exposed as a singleton by
   pairing the other two into L, matching P to the five remaining
   vertices of L, and keeping the other triangle. The two contacts
   are necessarily distinct. Hence at most one member of this Tᵢ
   is in Y. By step 1 we have |Y| ≤ 5+1+3 = 9 and E ≥ 65.
   Now at most three losses are possible. Choose x in P adjacent
   to all of L and having a contact t in Tᵢ. Let ℓ in L be a
   neighbor of t. Replace Tᵢ by the triangle x,t,ℓ. The two unused
   members of Tᵢ can be paired into L − {ℓ}, since ℓ contacts only
   t there. A four-by-four cut with at most three missing edges
   remains and has a perfect matching. Including the untouched
   triangle gives eight classes.
3. **Both triangles have an uncontacted member.** Such members
   from opposite triangles must be adjacent, or together with L
   they give an independent nine. As the edges between the two
   triangles form a matching, each has exactly one uncontacted
   member. Both belong to Y, since L together with either gives
   an independent eight disjoint from Y otherwise. But each of
   these two members can be exposed exactly as in the first
   sentence of step 2, since the other two members of its triangle
   have contacts in L. They cannot both be h.

### Pairwise intersecting triangles

For r = 1, choose two distinct triangles. They have just one
common vertex o. Every other triangle must also contain o.
Otherwise it would join two different neighbors of o from the
two triangles, creating another triangle on an already used edge
incident with o. The edges opposite o in all triangles are
pairwise disjoint.

We treat this configuration and the remaining case of exactly two
triangles sharing an edge together below.

## Two configurations with no disjoint triangles

We have reduced to the following possibilities for a counterexample
to the proposed result.

* **Single common vertex.** All triangles contain o and are
  otherwise disjoint. There are at least two.
* **Common edge.** There are just two or three triangles and all
  share ab. Write these as abc, abd and, if present, abe. The
  three-triangle case addresses the additional assertion above.

Fix **any** triangle T and write U = D − T. It is triangle-free.
Set ε = 0 for a single common vertex. For the common-edge case
set ε to the number of triangles other than T, either one or two.
Exactly ε vertices of U have two contacts with T. All others
have at most one. Let n
count vertices of U without a contact. We have

```text
E = e(U) + 18 + ε − n,     e(U) ≥ 46 − ε + n.
```

We extend the [one-triangle exposure proof](ONE-TRIPLE.md#exposing-all-of-s)
with the changes given here. In the common-edge case no adjacent
vertices of U share a contact with T. In the single-vertex case
the only shared contact on an edge of U can be o, and these
exceptional edges form a matching.

### Independence and alternating paths

Suppose U has independence number at most seven. Then e(U) ≤ 50
by the odd-cycle bound. If every vertex is exposed, E ≤ 70 gives
|Y| ≥ 4. At least one exposed vertex is in Y, so w is in T and
outside Y. But then at least two exposed vertices are in Y,
impossible.

If there is a vertex we cannot expose, the earlier Tutte bounds give
at most 44 edges. Thus ε = 2, n = 0, e(U) = 44 and E = 64. Only
deletions of k = 1 or 2 remain in the [earlier proof](ONE-TRIPLE.md#locating-eight-independent-vertices).
For k = 2 equality needs two isolated vertices and 30 edges
on eleven vertices. Those eleven have independence number at most
five, so the odd-cycle bound gives at most 26. For k = 1 equality
requires deleting a vertex v leaving a singleton z and a graph of
order thirteen, independence number at most six and 37 edges.
Vertex z is adjacent to v, since otherwise the fourteen vertices
besides z have maximum degree six and at most 42 edges. Each
of the thirteen can be exposed by pairing vz and matching the
other twelve. Indeed failure of exposure on the thirteen would
allow deleting j vertices including the specified one, leaving
at least j+1 odd components. Here 1 ≤ j ≤ 5 by independence,
and the edge bounds 6j + ⌊(13−2j)²/4⌋ are 36,32,30,30,32.
But |Y| = 10, with at least five members among those thirteen,
impossible.

Thus each choice of T gives an independent eight S in U.
Take H = U − S. The same matching bound of 42 gives a matching
of H into S. Let C be the vertices of S reachable from the
unmatched vertex along even alternating paths as before, c = |C|,
R its c−1 neighbors, W the rest. Every member of C can be exposed.
For c = 2 through 6 the earlier bounds are 44,41,40,41,44.
Equality for c = 2 or 6 would require ε = 2 and n = 0.
Then W is a complete bipartite graph with equal parts of size
8−c by equality in Mantel. Either part together with C gives an
independent eight. Since opposite parts cannot share a contact,
C must contact every member of T. But equality also forces R to
be independent with every member of degree eight. A member of R
meets at most 8−c vertices of W and hence all of C. This leaves
it without any possible contact with T, contrary to n = 0.

**For c = 1**, W is bipartite with two parts of seven and L
missing edges, with L+n ≤ 3+ε. If C has at most one contact with
T, the earlier argument picks a part on which each contact has
a counterpart across the cut. Each contacting vertex costs at least
one missing edge, except possibly one vertex. Indeed a vertex paying
nothing must have contact o, and must see every opposite vertex
with contact o. The edges with this shared contact form a matching.
Hence L+n ≥ 6.

If C has two contacts we are in the common-edge case, say T = abc
and C = {d}. Vertex c must see both parts of W, since d together
with either part is an independent eight. But deleting abd instead
leaves W together with c, which must also have an independent eight.
Any independent seven of W is an entire part, since a mixed seven
costs at least six missing edges. This is impossible.

**For c = 7**, the six vertices of R meet the seven in C, and W
is an edge. Write b = e(R), let L count missing C to R edges and
let F be six minus the number of R to W edges. Thus F ≥ 0.
The degree bound on R and the exact cut count give

```text
b ≤ 3+ε,      L+F+n ≤ 3+ε+b ≤ 10.
```

Each vertex of R has at least two neighbors in C because each
member of C can be exposed while R remains matched into C. Two
disjoint edges in R would force L ≥ 14. Any nonempty edge set
in R must therefore form a star by triangle-freeness. If its
center sees s ≥ 2 vertices of C, those s vertices miss all b
leaves. Counting also the 7−s misses at the center gives
L ≥ 7+(b−1)s > 5+b. Thus b = 0.

If C has contacts with every member of T, each contacting vertex
of R costs a missing edge to C, with at most one exception by
the matching observation for o. Thus L+n ≥ 5 in the single-vertex case and L+n ≥ 6 in the
common-edge case, both too many.
Otherwise both ends of W contact the same member of T missed by C,
since either endpoint can complete C to an independent eight.
This can only happen at o in the single-vertex case. Any member
of R contacting o must then miss both endpoints of W, contributing
one to F. Contacts with other labels cost missing edges to C.
Thus L+F+n ≥ 6, again too many.

### Simultaneous chords

We have c = 8, so every S vertex is exposable. As in the
[earlier argument](ONE-TRIPLE.md#removing-one-chord), S meets Y
exactly in h and w must lie in T. This applies to every triangle.
In each triangle both members other than w are noncommon walk
vertices meeting the three runs together.

In the single-vertex case w = o. The pairs opposite w form a
matching among the possible pairs in the [chord tables](RUNS19.md#chords-and-the-five-marked-vertices).
Every such list has matching number at most two. In walks 0,2,4
one side consists of just a,b, and in walks 1,3,6 the respective
lists are covered by {1,2}, {0,1}, {2}. Walk 5 has no common
vertex. Therefore there are just two triangles in this case.

Before drawing chords, take a neighbor of w in A₀ = S − {h}.
Such a neighbor exists since otherwise y,w and A₀ give a nine-clique
in B. As [before](ONE-TRIPLE.md#removing-one-chord), expose that
neighbor, pair it to w and pair the two remaining members of T.
At most one of the latter belongs to Y. Thus |Y| ≤ 1+1+7 = 9
by counting T, S and H, and **E ≥ 65**.

Add every edge opposite w as a red chord. For two chords the
tables realize any two possible pairs simultaneously, since two
pairs omit at least one of the three mandatory pairs in the rows
with omissions. For three triangles sharing an edge the pairs all
have one common endpoint. A fan from an occurrence of that endpoint
is noncrossing. In the new complement D′ all triangles are gone and
the independence number remains at most eight by biplanarity.
D′ has at least 62 edges. The [matching lemma](RUNS19.md#matchings) still holds at 62. For
k = 1 the component of order thirteen has independence number
at most six and hence at most 37 edges by the odd-cycle bound.
If its order is at most twelve the previous bound is 38.
Adding 23 gives at most 61, and all other obstructions also
have at most 61 edges. Thus h is isolated in D′[Y] as before.

### Final count

For the fixed T write d = deg_U(h), M for missing edges between
A₀ and H, and b = e(H). No added chord uses h. We obtain

```text
d ≤ |H − Y| ≤ E−65,
E = 67 + ε − M + b + d − n,       M+n ≤ b+2+ε.
```

Every member of T has a contact in A₀ as in the [previous count](ONE-TRIPLE.md#counting-the-remaining-edges).
Each contacting vertex of H costs a missing edge to A₀ except
possibly one in the single-vertex case. Thus M+n ≥ 6 if ε = 0
and M+n ≥ 7 otherwise. Thus b ≥ 3.

The minimum vertex cover size τ of H satisfies 7τ ≤ M ≤ b+4 ≤ 16
by Mantel and the independence of each A₀ neighborhood in H.
If τ = 2 then b ≤ 10, since adjacent cover vertices in a
triangle-free graph give at most six edges, and nonadjacent ones
at most ten. Hence M = 14 and H is complete bipartite with parts
of sizes two and five. Every vertex of A₀ must miss just the two
vertices of the smaller part. Then those two cannot be matched
into A₀ when h is exposed. If τ = 1 the star
center must have a neighbor in A₀, since h can be exposed. This
neighbor misses at least b leaves and the other six members each
miss at least one vertex of H. Then M ≥ b+6, a contradiction.

This completes the proposed reduction. The next tests should distinguish
the remaining positions of a third triangle.

## Cases to examine at three triangles

Fix abc and abd with shared edge ab. If there are exactly three
triangles, cd cannot be an edge because it gives both acd and bcd.
Up to exchanging a,b or c,d the third triangle would have to be one
of the following, with e,f,g new vertices.

| Third triangle | Check to make next |
| --- | --- |
| ace | Deleting abc leaves two double contacts. Deleting abd leaves one and an edge with a shared contact. Check both versions of the alternating-path count. |
| aef | Even if w = a, the three opposite pairs may be precisely the three omissions of the chord table. Check whether adding just two chords leaves enough matching extensions. |
| cef | Start with disjoint triangles abd and cef. Count the extra edges between them through c and revisit the two-part residual graph. |
| efg | Start with abc and efg. Vertex d in the remainder has two contacts into abc. The lower bound of 31 on residual edges can drop to 30. |

The [next argument](FOUR-TRIPLES.md) treats these four rows.
Configurations with four or more triangles remain open.

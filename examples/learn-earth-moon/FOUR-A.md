# Four independent triples on A

**Proposed conditional result.** Under the [seven connected cut patterns](SEVEN-WALKS.md)
in a minimum-order counterexample, if A has order nineteen then **A
has at least four independent triples, two sharing a pair**. This
counts triples in A itself. The [single-deletion result](ALL19.md)
also guarantees a triple after deleting any one vertex of A.

Let G be the complement of A. It has 74 edges and independence number
at most eight, since A has 97 edges and a biplanar nine-clique is
impossible by [Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).
By the single-deletion result G contains triangles and no
one vertex belongs to all of them.

We adapt the [disjoint-triangle counts](MORE-TRIPLES.md) and
[three-triangle cases](FOUR-TRIPLES.md) on the other side. Here we
work on all nineteen vertices and need no run or singleton condition.
We use Mantel's bound and the [shortest odd cycle estimate](ONE-TRIPLE.md#locating-eight-independent-vertices).
In a triangle-free graph a shortest odd cycle of length g has no chord,
and each outside vertex has at most two neighbors on it. Indeed with
three or more neighbors some gap has odd length and is at most g−4.
On N vertices this gives at most g + 2(N−g) + ⌊(N−g)²/4⌋ edges,
decreasing in g.

## No edge in two triangles, with disjoint triangles present

Choose a maximum family of r disjoint triangles and set m = 19−3r.
Each outside vertex has at most one neighbor in a chosen triangle,
called its contact there. Between triangles the edges form a matching.
The triangle-free remainder gives
`74 ≤ 3r + 3r(r−1)/2 + rm + ⌊m²/4⌋`.
At r = 3,4,5,6 the right side is 73,70,69,69. Hence r = 2.

Outside the two triangles there are at least 39 edges on thirteen
vertices. The odd-cycle estimate gives at most 37, so the remainder
is bipartite with parts P,L of sizes 5,8 or 6,7. Charge a loss for
each absent P–L edge, missing contact with either triangle or edge
short of three between the triangles. There are |P|·|L|+35−74
losses, one or three respectively. A full vertex of P sees all L
and has both contacts.

If a full vertex contacts a triangle label also seen from L, that
label sees exactly one member of L and cannot be used by another
full vertex. Otherwise an edge belongs to two triangles. In the
5,8 case every label sees L by the independence bound, impossible
with at least four full vertices. In the 6,7 case if all three labels
of one triangle see L, at least three full vertices force just three
contacts from L to that triangle, whereas at least four are required.

So each triangle has a label missed by L. Any two such labels on
opposite triangles must be adjacent or they extend L to an independent
nine. Thus each triangle i has exactly one such label uᵢ. Of its
other two labels at most one has a unique neighbor in L, since
there are at least four contacts. At most one full vertex uses both
u₁ and u₂, since their edge would repeat. At most two further full
vertices can use a label with a unique neighbor in L. Consequently
there are exactly three full vertices, one using both u labels and
each other using just one uniquely contacted label tᵢ. Each of the
three other members of P costs one loss. No losses remain elsewhere.

Write ℓᵢ for the unique neighbor of tᵢ in L. If ℓ₁ differs from ℓ₂,
the three full vertices yield three disjoint triangles, one using
u₁,u₂ and the other two using tᵢ,ℓᵢ. Thus ℓ₁ = ℓ₂ = ℓ. Each remaining
triangle label hᵢ sees all six members of U = L − {ℓ}. No vertex of P
can contact hᵢ since each sees at least five of U. Every vertex of P
sees all U. Indeed if one misses a member of U, that is its only
loss. It sees ℓ and has both contacts. Using tᵢ would repeat the edge
tᵢℓ in two triangles, and using both u labels would repeat u₁u₂.
Also h₁,h₂ are nonadjacent since they share six neighbors in U.

Thus X = P ∪ {h₁,h₂} induces a clique of eight in A. The other eleven
induce J, a six-clique U joined to a five-cycle. Indeed in G the
vertices ℓ,t₁,u₁,u₂,t₂ form an induced cycle in that order, and no
edge joins them to U. So J has 50 edges, within four of the combined
planar bound. By the [component argument](EQUAL19.md#deleting-an-eight-clique)
each layer of J is connected except for at most one isolated vertex
in one layer. Each member of X sees at least two vertices of J in A.
To check this directly, a P vertex sees all six U in G and at most
three further vertices there. Each hᵢ likewise sees six U, its two
triangle mates and at most one opposite label. Contracting the large
J components therefore gives a biplanar nine-clique, a contradiction.

## If a repeated edge occurs in exactly three triangles overall

Here we mean three triangles in G altogether, at least two sharing
an edge. Name two abc and abd. The edge cd is absent or there would
be four triangles. Unless all three share ab, up to exchanges the
third is ace, aef, cef or efg, with new letters as needed.

For cef take disjoint triangles abd,cef. Between them there are
ac,bc and at most one edge from d. For efg take abc,efg, with at
most three matching edges between them. In the latter case only d
has a double contact into abc, and in the former there is no double
contact outside the two chosen triangles. The remaining thirteen
vertices are triangle-free with at least 38 edges, hence bipartite
as above. Allow one extra contact slot at d in the latter case.
There are at most two losses for 5,8 or four for 6,7. Some vertex
of P sees L and both triangles. Neither of its chosen contacts can
see L, since this would make an unlisted triangle. For eight in L
this is impossible. For seven the two contacts must be adjacent,
again giving an unlisted triangle.

## Pairwise intersecting triangles

Suppose instead that every two triangles meet. If no edge repeats,
choose two triangles sharing a vertex o. A third avoiding o must
join two neighbors of o from different triangles. That edge makes
a new triangle through o, repeating an edge. Thus all triangles
would contain o, contradicting [the deletion result](ALL19.md).

With a repeated edge ab, take triangles abc and abd. A third
meeting both either uses a or b, leaving a common vertex, or
contains c and d. In the latter case abcd is a four-clique and
there are already four triangles. This proves both assertions.

### If there is a four-clique

Still assuming no disjoint triangles, there must now be at least
**seven triangles**. For a four-clique K every triangle uses at
least two vertices of K, or misses some triangle within K. Hence
U = G − K is triangle-free on fifteen vertices. No adjacent vertices
of U can have a common neighbor in K.

Write n for the number of vertices of U with no K neighbor and ε
for the sum of the excesses over one among vertices with a K neighbor.
Counting the six edges in K gives e(U) = 53−ε+n. If U is
nonbipartite the odd-cycle estimate gives e(U) ≤ 50, so ε ≥ 3.
Otherwise U has parts of size seven and eight by the independence
bound. Each label of K meets the eight, or there is an independent
nine. Thus each contacted member of the seven misses a cut edge.
There are 3+ε−n missing edges and at least 7−n are needed, giving
ε ≥ 4. A vertex with t ≥ 1 neighbors in K contributes t(t−1)/2
triangles in addition to the four in K. This is at least t−1, as
required.

These deductions need independent review. They leave open four or
more triangles with a repeated edge in general. Under pairwise
intersection, see the subsequent arguments [without a four-clique](WINGS.md)
and [with a four-clique](FOUR-K.md).

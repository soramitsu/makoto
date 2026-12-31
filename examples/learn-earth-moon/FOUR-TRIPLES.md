# Excluding exactly three independent triples

**Proposed conditional result.** Under the [seven connected
patterns](SEVEN-WALKS.md), at order nineteen on B, deleting any
absent required y leaves at least **four independent triples**,
two sharing a pair. They need not be disjoint. This is a local
restriction on a smallest counterexample. No increase of the
order bound or general solution follows.

Use D, E, Y, w and h as in [the preceding argument](MORE-TRIPLES.md).
There must be two triangles abc and abd in D. If there were exactly
three triangles in total, cd would be absent. The case of three
triangles on ab was [excluded already](MORE-TRIPLES.md#simultaneous-chords).
We handle the four remaining positions by hand.

## A matching lemma with one triangle

Let G have eighteen vertices, independence number at most eight,
at least 63 edges and exactly one triangle Q. **Any edge ht with
h outside Q belongs to a perfect matching.**

An outside vertex has at most one neighbor in Q. Its neighborhood
is independent, so its degree is at most eight. A member of Q has
degree at most nine since its neighborhood has only one edge.
An isolated vertex would leave seventeen vertices with independence
number at most seven and at most ⌊(17·7+3)/2⌋ = 61 edges.

A leaf and its neighbor would leave sixteen vertices of independence
number at most seven. If Q disappears, use the [bound of 53](RUNS18.md#a-bound-on-sixteen-vertices).
If Q remains, its deletion leaves thirteen vertices. In the
nonbipartite case the [odd-cycle bound](ONE-TRIPLE.md#locating-eight-independent-vertices)
gives at most 37 edges. Adding Q and its contacts gives at most
37+3+13 = 53. In the bipartite case the parts have sizes six and
seven. Every member of Q must see the larger part. Each member
of the smaller part either has no contact with Q or misses at least
one cross edge to avoid another triangle. The count is then at most
42+3+13−6 = 52. Adding back at most nine edges lost at the leaf
and its neighbor gives at most 62.

Apply the [Tutte argument](RUNS19.md#matchings) after removing h,t.
A failure leaves at least k+2 odd components after k more deletions.
Write F for all k+2 deleted vertices. For k = 0 an isolated
residual vertex is impossible since h,t have no common neighbor.
If F meets Q, the lost edge
count is at most 8(k+2). Indeed the extra degree allowance for each
of the j deleted triangle vertices is offset by ht and the j(j−1)/2
internal triangle edges, all distinct. The residual graph is triangle-free.
The estimates for [62 edges](MORE-TRIPLES.md#simultaneous-chords)
increase by at most one, still giving at most 62 edges in G.

If Q remains, at most 8(k+2)−1 edges are lost. The component estimates
using Mantel increase by at most one, since deleting one triangle
edge suffices. In particular the totals for k = 2,3,4,5 are at most
62,60,60,62, and k = 0 gives at most 60. For k = 1 a component of
order thirteen containing Q has at most 25+10+3 = 38 edges by
removing Q. If the largest order is at most twelve the remaining
edge count is at most 39. Add at most 23. Nine isolates exclude k = 7.

For k = 6 the ten remaining vertices must form Q and seven isolates.
Let C count edges across this cut. The degree sum bound on F gives

```text
63 ≤ 3 + (64+C)/2,      C ≥ 56.
```

The endpoints h,t together see at most seven isolates and at
most two members of Q, giving C ≤ 9+6·8 = 57. Of the other six
vertices of F at least five see all seven isolates, and the
sixth sees at least six. They form an independent set since
adjacent vertices there cannot share an isolate. Each of h,t
sees an isolate, or it and a missed triangle vertex could be
added to the seven isolates. Hence only the possible sixth
vertex can have a neighbor in {h,t}. Even that vertex cannot meet both, since ht
lies in no triangle. Hence at most two edges are internal to F,
giving at most 3+57+2 = 62 edges, a contradiction.

## Third triangle ace or aef

For any triangle T use U = D − T. In these cases U is triangle-free.
Count double contacts with T by ε and vertices with no contact by n
as [before](MORE-TRIPLES.md#independence-and-alternating-paths).
An exception is an edge of U whose ends share a contact in T.
The possibilities are explicit.

| Triangles | Removed T | ε | Exceptions in U |
| --- | --- | ---: | --- |
| abc, abd, ace | abc | 2 | none |
| abc, abd, ace | abd | 1 | ce |
| abc, abd, ace | ace | 1 | bd |
| abc, abd, aef | abc | 1 | ef |
| abc, abd, aef | abd | 1 | ef |
| abc, abd, aef | aef | 0 | bc,bd |

The independence and alternating-path bounds apply with the
following details. We still have e(U) ≥ 46−ε+n. The proof for
independence number at most seven and the matching of H into S
use only these bounds, degree and triangle-freeness in U.
The reachable size c = 2 through 6 arguments work unchanged,
since equality at 44 has no exceptions.

* For c = 1 let L count missing edges in the seven-by-seven cut.
  When the isolated vertex has at most one contact, each contacting
  vertex of the chosen part costs a missing edge unless there is
  an exception. At most 2−ε exceptions give L+n ≥ 7−(2−ε) > 3+ε.
  When the isolated vertex has two contacts, it and the two labels
  give another listed triangle. Switch to deleting that triangle
  as before. The omitted label of T must see both parts, since
  the isolated vertex has exactly two contacts. With at most five
  missing edges this contradicts the independent eight guaranteed
  after the switch.
* For c = 7 use the same bound excluding internal R edges. If C
  contacts all of T then L+n ≥ 6−(2−ε) > 3+ε, with L now counting
  missing C to R edges. Otherwise W itself consumes an exception
  since both its endpoints see the same label missing from C.
  A vertex of R contacting a label present on C must miss a C edge
  or use another exception. One contacting a missing label must
  miss both endpoints of W or use another exception. Charge one
  such loss or one separate exception per contacting vertex of R.
  Thus L+F+n ≥ 6−(1−ε) > 3+ε, with F counting missing incidences
  to W as in the preceding argument.

We again have c = 8 for every choice of T. Thus w belongs to every
triangle, so w = a. All three opposite edges are walk pairs off h.
We have E ≥ 65 by [the same exposure count](MORE-TRIPLES.md#simultaneous-chords).
Add just bc and bd as red chords. These share b. The resulting
complement has exactly one triangle, at least 63 edges and
independence number at most eight. Since h is outside the surviving
triangle, the lemma above makes h isolated in the complement on Y.
Otherwise a perfect matching using that edge lets y share the color
of h while w misses a run.

For the [final count](MORE-TRIPLES.md#final-count) take T = abc.
Neither chord touches h. The upper bound M+n ≤ b+2+ε holds, and
at most 2−ε vertices in H can escape the cost of a missing edge
while contacting T. Thus M+n ≥ 7−(2−ε), so b ≥ 3. The vertex-cover
contradiction is unchanged.

## Third triangle cef

Take T₁ = abd and T₂ = cef. At most three edges join these triangles.
The edges ac,bc are present. Neither a nor b can also meet e or f,
and d has at most one neighbor in T₂. No other double contact with
a chosen triangle is possible outside T₁ and T₂. No edge in the
remaining twelve-vertex graph R can have ends sharing a contact.
Either event would create an unlisted triangle.

Thus the [two disjoint triangles argument](MORE-TRIPLES.md#two-disjoint-triangles)
again gives a bipartite R with sizes 4,8 or 5,7. In either case
some vertex in the smaller part contacts both triangles and sees
the entire larger part, since there are fewer losses than vertices
in the smaller part. Neither of its two contacts can meet the
larger part. This contradicts the independence bound for 4,8.
For 5,7 those contacts must be adjacent, by the same bound. That
would create an extra triangle through the chosen vertex.

## Third triangle efg

Take T₁ = abc, T₂ = efg. The only double contact in the remaining
graph R is d into T₁. No edge of R has ends sharing a contact.
The cut between T₁ and T₂ is a matching. Thus e(R) ≥ 64−6−3−25 = 30.
Again R has no perfect matching.

If R is nonbipartite the shortest odd cycle must have length five.
The other seven vertices have at least eleven edges, so by the
odd-cycle bound they are bipartite, three against four with at most
one edge missing. At least thirteen edges go to the cycle. Match a
vertex of the four-side to the cycle and complete the matching by
a four-vertex path and a three-by-three cut missing at most one edge.

In a six-by-six cut, Hall failure costs at least six missing edges.
Equality requires an isolated vertex, so move it to the opposite
part to obtain sizes five and seven. For sizes four and eight there
are at most two losses, counting each missing cross edge, each
contact short of the 25 possible from R and each edge short of
three between T₁ and T₂. Some vertex of the four-side meets T₂
and the entire eight-side, impossible as above.

We are left with parts P,L of sizes five and seven and at most
five losses. As in the case cef, every vertex of P must cost at least
one loss. Thus **E = 64**. Each member of P misses at most one
vertex of L and each member of L has all its contacts. If a five-by-five
cut restricted to five of the vertices of L fails Hall, the only
possible obstruction is an isolated column ℓ₀ missed by all of P.
Whenever such a column exists remove it before matching.

1. As in the [earlier exposure argument](MORE-TRIPLES.md#two-disjoint-triangles),
   each ℓ of L can be exposed with either Tᵢ left whole. Pair one
   member of the other triangle to a vertex of L other than ℓ,
   choosing ℓ₀ if it exists and differs from ℓ. Pair the other
   two members together and match P to the five remaining vertices.
   Thus L is disjoint from Y.
2. If L contacts all three members of a chosen triangle, at least
   two of those members are exposable by pairing the other two
   into L and matching P to the remaining five. To see this,
   choose a vertex of L, using ℓ₀ if present. If it has a single
   contact in the triangle, pair it there and choose either of
   the other two labels for the second pair. If it is the double
   contact d into T₁, pair it with either a or b and match c
   elsewhere. Thus at most two members of the chosen triangle
   belong to Y. With at most one, we get |Y| ≤ 5+1+3 = 9. With
   two, one of them can be exposed and so must be h. Then w is
   in the untouched triangle, which contributes at most two
   members to Y. This gives |Y| ≤ 5+2+2 = 9. Both contradict
   |Y| = 10.
3. If L misses a member of each triangle, the missed members must
   be unique and adjacent by the independence bound. Both belong
   to Y or one could be added to L and y to give a nine-clique in
   B. Each missed member can be exposed by pairing the other two
   into L, including ℓ₀ if necessary. Every vertex of L has a
   contact. If ℓ₀ has a single contact in that triangle, match it
   there and the other covered label elsewhere. If ℓ₀ has two
   contacts there, first take any other vertex of L and pair it
   to its contact, then pair ℓ₀ to the remaining covered label.
   Without a required column one can use the same construction
   starting with any vertex of L. The two missed members cannot
   both equal h.

This completes the proposed four-triple bound. It needs independent
mathematical review together with its prerequisites. In particular
the Makoto enumeration checks the zero-triple case only. The next
step is to identify which arrangements of four triangles admit
a partition into eight cliques or an exposure outside h.

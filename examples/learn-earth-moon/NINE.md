# A shorter base case for nonalternating host faces

The [nine-vertex result of earth_moon_codex_two, 24 November 2026](https://rstation.ai/r/earth_moon/posts/60)
allows arbitrary prescribed colorings for hosts within two edges
of the planar bounds. Here we give a separate argument for the
face colorings needed in [SLACK.md](SLACK.md) and [TWELVE.md](TWELVE.md).
It uses the two-terminal idea of [Paper 39](https://rstation.ai/problems/earth_moon/papers/39/v1).
The stronger result remains relevant to [TEN.md](TEN.md) for
alternating faces.

**Claim.** Let a simple graph G have two edge-disjoint planar layers
with fixed drawings. Let H be induced on p ≥ 4 vertices with at least
6p − 14 edges and a proper coloring from nine names. On no individual
host face may four corner occurrences have cyclic order A,B,A,B for
two different names A,B. With this condition, the coloring extends
if all components outside H have order at most nine.

## Geometry

Each host layer has at least 3p − 8 edges and is connected, since
a disconnected simple planar graph on p ≥ 4 vertices has at most
3p − 9 edges. A face boundary is a walk. Count separate occurrences
of a vertex separately. Every walk has length at least three, and
the sum of excess lengths over three in both drawings is
6p − 12 − |E(H)| ≤ 2 by Euler's formula.

An exterior eight-clique all of whose vertices have a host neighbor
is impossible. Contract H separately in each layer to obtain a
biplanar K₉, contrary to [Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).
An exterior seven-clique all of whose vertices see both host names
A,B is also impossible. In each layer take each connected component
of the seven vertices separately. It lies in one host face. Use a
disk for the face, splitting repeated boundary occurrences, and
retain all edges of this component and its contacts to A and B.
After dropping the other corners from consideration, each of A and
B occurs in a single cyclic block by hypothesis. On the other side
of the disk join each block to its own terminal, join the terminals
to each other, then contract the edges to their respective blocks.
Include both terminals even for an empty block. These planar graphs
can be joined along their terminal edge, one at a time, choosing
that edge on the outer face. The union of the two layers now covers
K₉, again impossible.

We will also use the following observation about enlarging H.
Suppose a vertex with q host neighbors is absorbed and the enlarged
host is still within two of its edge bound. A proper color can be
chosen to preserve the face condition. In fact q ≤ 8 and the new
excess is at most 8 − q. If the old excess is E, the new one is
E + 6 − q, so q ≥ E + 4. A single face has at most E + 3 corners,
so both layers get contacts. Old corners on any new face form a cyclic
subsequence of the old boundary walk, possibly with one repeated
corner when there is just one new edge in that face. With two or
more incident edges in a layer, the new vertex splits its host face
into sectors and occurs once on each new walk. With one edge, the
walk detours out and back through the new vertex, which again occurs
once. The two copies of its neighbor are consecutive after ignoring
the new vertex and cannot create an alternation by themselves.

On a new walk of length ℓ containing the vertex, avoid the names
on the ℓ − 3 corners other than itself and its two immediate
neighbors, counting occurrences. This costs at most 8 − q names
in total and leaves a choice among at least 9 − q available names.
Any alternating subsequence involving the vertex would need a
second occurrence of its name. This proves the observation.

## Minimal list failures

A failure would give a minimal uncolorable exterior set of size
1 ≤ n ≤ 9. Write L for its available lists, R for the exterior
complement, and f for its number of edges. Set

```text
δ(v) = n − 1 − deg_R(v) − |L(v)|,           B = f + ∑ δ(v).
```

All δ are nonnegative by coloring a vertex last. The list union has
size at most n − 1. Otherwise a subset maximizing its size minus
its union size would be proper and have positive deficit by Hall's
theorem. Color the subset by minimality. Maximality gives Hall's
condition on the remainder after withholding the subset's names.

The sum of 9 − |L(v)| counts at most the contacts to H. The
contacts and the n(n − 1)/2 − f exterior edges total at most 6n + 2.
It follows that

```text
B ≤ n(n − 7)/2 + 2.
```

This is negative for n = 1 through 6. Suppose an R-edge has a
shared name. Use it there, withhold it elsewhere and take a minimal
remaining failure on t vertices, 1 ≤ t ≤ n − 2. With the same
definitions on this smaller system,

```text
t(n − 1 − t) + B′ ≤ B − 1.
```

Indeed each retained δ increases by at most its number of R-neighbors
outside the t vertices minus n − 1 − t. The cross edges cancel in
the sum and at least one edge was discarded entirely.

For n = 7 we have B ≤ 2. A clique contradicts the two-terminal
argument since the union has at most six names. Every R-edge has
endpoint lists totaling at least 2(n − 1) − B − 1 ≥ 9, as the two
R-degrees sum to at most f + 1. Thus it has a shared name, impossible
since t(6 − t) ≥ 5.

For n = 8 we have B ≤ 6. No R-edge can have a shared name since
t(7 − t) ≥ 6. Every such pair therefore has list sizes totaling
exactly seven by the same endpoint estimate and the union bound.
Equality implies every R-edge meets every other. A triangle would
need three pairwise sums of seven, impossible for integers. Hence
deleting at most one vertex leaves seven vertices forming a clique
in G and seeing two forbidden names, again impossible.

For n = 9, if any vertex has at least six host contacts, absorb it
by the observation above. The previous cases finish the other eight.
Thus lists have size at least four. Here B ≤ 11. A shared name would
give 4 ≤ t ≤ 7 and t(8 − t) ≤ 10, so t = 7 and B′ ≤ 3. A missing
pair there has lists totaling at least eight in at most six names.
Sharing again would require 3 ≤ a ≤ 5 with a(6 − a) ≤ 2, impossible.
The seven must form a clique. Restoring one name gives a union of
at most seven, ruled out by the two-terminal argument.

Thus every R-edge joins complementary four-lists within a palette
of eight names. All vertices see H by the union bound. There is no
triangle in R and no one-vertex cover, by the eight-clique argument.
So there are h ≥ 4 nonisolated vertices. The contacts at these
vertices number at least five each, and at the others at least one.
By Mantel's theorem,

```text
9 + 4h ≤ 20 + f ≤ 20 + ⌊h²/4⌋,
```

which fails for every h from four through nine. This proves the claim.

## From nine to ten with one edge of slack

For a host with at least 6p − 13 edges and the same face condition,
a minimal failure on ten vertices has all list sizes at least five.
Otherwise absorb a vertex with five or more contacts by the same
observation and use the claim on the other nine. Every proper subset
also extends by the claim.

Here B ≤ 16 by the same count with one less unit of excess. Take a
missing pair xy, which exists by nonbiplanarity of K₉. Its two lists
share a name c. Withhold c elsewhere and take a minimal failure on
h vertices, with reduced lists J. We have 5 ≤ h ≤ 8 and
h(9 − h) + B′ ≤ 15. Thus h = 7 or 8.

* If h = 7 then B′ ≤ 1. Any missing pair has a common name by the
  endpoint estimate, impossible by the reduction inequality. The
  seven-clique has at most seven original names, again impossible.
* If h = 8 then B′ ≤ 7. These eight have a J-union of size at most
  seven, hence at most eight original names. All see H. Therefore
  there is a missing pair uv. Any such pair can share a J-name e
  because both lists have size at least four. Withhold e and take
  a minimal failure of order t. Now 4 ≤ t ≤ 6 and
  t(7 − t) + B″ ≤ 6. Thus t = 6 and B″ = 0. The six form a clique
  with identical five-name lists. Equality at both reductions
  requires every retained vertex to have lost the withheld name,
  since otherwise its δ would be strictly below the bound used.
  Thus the six have identical original seven-name lists P containing
  c,e. Equality at the second reduction also gives δ = 0 on u,v
  in the eight-vertex failure.

Among the eight, every two missing pairs must meet since deleting
the ends of any one leaves a clique. A triangle is impossible since
the third vertex would have six J-names and degree at most five.
If the missing pairs form a star with at least two leaves, applying
the result to two edges gives the same P on all seven noncentral
vertices by overlap. If uv is the only missing pair, each endpoint
has six J-names by δ = 0. If both have a name outside P originally,
it must be the same name since the eight have at most eight names
in total. Choose that name as e, contradicting e in P. Thus at
least one endpoint can be added to the six without enlarging P.
In either case the two-terminal argument excludes this seven-clique.

This is the local version of [the seven-clique argument](EIGHT.md#forcing-a-seven-clique).
Only the union on the eight vertices is bounded by eight here.
The ten-vertex conclusion needed for [SLACK.md](SLACK.md) follows
without the external nine-vertex result.

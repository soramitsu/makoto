# A forced set of nine colors on seventeen vertices

**Proposed lemma.** A nine-chromatic biplanar graph B on seventeen
vertices, with minimum degree at least eight and at most 86 edges,
cannot have a set S of nine vertices taking all nine colors in every
proper nine-coloring.

This would give **|B| ≥ 18** in the [four separate-edge cases](SEPARATE.md).
There B has 6|B| − 16 internal edges, minimum degree at least eight
and two such sets. Only one is needed here. The proof uses the
[earlier matching lemma](CORE15.md#a-matching-lemma-after-removing-an-edges-endpoints)
and [Tutte's exclusion of biplanar K₉](https://doi.org/10.4153/CMB-1963-026-x).

## Choose the deleted vertices in S

Suppose S exists. Choose **any** nonadjacent p,q in S. Such a pair
exists since S cannot be a clique. B − {p,q} still needs nine colors
or the two could share a fresh color. Take an induced vertex-minimal
nine-chromatic subgraph J there. Let R = B − J, r = |R|, and let e
count edges incident to R.

Criticality lets us expose any chosen vertex of J as a singleton color
by eight-coloring its deletion. We use the [small order bounds](SEVEN-WALKS.md#small-critical-graphs),
the [fourteen-vertex lemma](FOURTEEN.md) and the
[fifteen-vertex complement calculation](SPLIT-A.md#a-complement-bound).
The last gives at least 68 edges since at most 69 forces a triangle-free
complement with at most 37 edges. The smallest possible core has order
eleven. The missing edge pq gives one extra unit in the lower bound.

| Order of J | r | Minimum edges of J | e ≥ 8r − r(r−1)/2 + 1 | e at most |
| ---: | ---: | ---: | ---: | ---: |
| 11 | 6 | 50 | 34 | 36 |
| 12 | 5 | 56 | 31 | 30 |
| 13 | 4 | 61 | 27 | 25 |
| 14 | 3 | 65 | 22 | 21 |
| 15 | 2 | 68 | 17 | 18 |

If r = 6 the four members of R other than p,q need at least
32 − 6 = 26 incident edges. Thus p and q together have at most
ten neighbors in J. Expose a vertex missed by both and give both
its color. To finish, remove uncolored vertices with at most seven
neighbors in J and the remaining uncolored set combined. In reverse
order each can avoid the one color on p and q as well. A stuck
nonempty set of size k would require at least

```text
8k − k(k−1)/2 + 8(6−k) − (6−k)(5−k)/2
```

edges incident to R. Count edges within the set and from it to J,
then all edges incident to the other vertices of R. For k from one
to four this gives 38, 41, 42, 41, all too large. So S would repeat
a color.

Hence **for every nonedge pq in S, J = B − {p,q} is critical** and
d(p) + d(q) ≤ 18. The J neighborhoods of p,q cover J, since otherwise
we could use the same singleton trick. If both degrees were eight,
each would have to see every member of T = S − {p,q}. Indeed either
can take the color of a missed singleton, and the other can always
be colored. But seven shared neighbors would leave only nine in
the union. Thus at least one degree is nine or more and J has
at most 86 − 8 − 9 = 69 edges.

## The two sets of missed vertices

The complement of J consists of two isolates, called hubs, and a
triangle-free factor-critical graph H on thirteen vertices with 36
or 37 edges. This is the [structure at order fifteen](SPLIT-A.md#the-possible-graphs-after-two-isolates-are-removed).
The hubs each have a singleton color in every nine-coloring of J.
Put

```text
P = V(J) − N(p),     Q = V(J) − N(q),     Z = N(p) ∩ N(q).
```

These sets partition J by coverage. P and Q have at least five
vertices each and |Z| ≤ 3.

If q sees both hubs, **any nonadjacent pair of its J neighbors can
share a color while q is also colored**. Indeed an edge ab of H
on that pair can be used in a six-edge matching of H exposing a
vertex in Q. By the [matching lemma](CORE15.md#a-matching-lemma-after-removing-an-edges-endpoints),
H − {a,b} is factor-critical or contains an independent six each
of whose vertices can be exposed by a matching of five edges. In
the first case expose any member of Q. In the second at least one
of the six belongs to Q, since otherwise they form a nine-clique
in B with q and the hubs. Restore ab and use the six pairs, exposed
singleton and two hubs as nine classes in J. Give q the color
of the exposed vertex.

In fact **both hubs are in Z**. Suppose p misses a hub. It can always
use its color. Thus q sees every member of T or could share a missed
singleton color in T. If q
missed a hub too, p would likewise see all of T, impossible since
|Z| ≤ 3. With both hubs seen by q, T must be a clique, by the
matching argument above and the free color at p. The hub missed by p cannot belong to T since p
could join it in such an extension. Thus at least six members of
T are in H, and they give a nine-clique together with q and the
hubs. This excludes a hub missed by p and symmetrically by q.

It follows that **no H edge inside P touches T**. Such a pair lies
among the neighbors of q. Use the matching above to color q and
to give the pair one color. Give p the color of that pair. This
repeats a color on S. The same assertion holds inside Q.

## The degrees are forced

Suppose d(p) = 8. Then q sees every member of T by the singleton
argument and greedy extension over p. So T lies in P ∪ Z and
at least four of its members belong to P. But P consists of seven
vertices of H. Four are isolated within P by the preceding argument.
Of the remaining three, two must be nonadjacent in H by triangle-freeness.
Thus q sees an independent six of H and both hubs, giving K₉.

Consequently **both ends of every nonedge in S have degree nine**,
since the sum is at most eighteen. For our fixed pair p,q the sets
P and Q have six vertices each. There is exactly one vertex z of H
in Z. Both P and Q contain H edges, since otherwise one of q,p
would see an independent six with both hubs.

For any x in T ∩ P, the nonedge px gives d(x) = 9 in B. Vertex x
sees q but misses p, so its degree in J is eight and its degree
in H is six. It has no H neighbor in P. It cannot see all of Q
in H because Q contains an edge. It therefore sees z and exactly
five of Q in H. The symmetric conclusion holds on T ∩ Q.

At least four members of T lie in P ∪ Q, since |Z| = 3. If z itself
belonged to T, it would be nonadjacent in B to each of those
members, hence have degree nine in B. Yet z has at least eight
neighbors in J and also sees p and q in B. Therefore z is outside
T, and at least five members of T lie in P ∪ Q. Each set contributes
at most four, since it contains an H edge and neither end of that
edge can be in T. Thus both contribute.

All those members see z in H, so they are pairwise nonadjacent
there. But a member from P misses only one vertex of Q in H, so
at most one member can be from Q. The reverse argument permits
at most one from P. This contradicts the required five and finishes
the proof.

With [the bound on A](SPLIT-A.md), the proposed minimum order in
the four patterns becomes **36**. This argument makes no assertion
about arbitrary biplanar graphs of order below 36.

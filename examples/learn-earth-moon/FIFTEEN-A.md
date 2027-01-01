# Equality at fifteen triples forces a five-cycle

**Proposed conditional result.** Keep the assumptions of the
[four-clique argument](FOUR-K.md) and suppose A has exactly fifteen
independent triples. In its complement G there is a triangle C such
that every triangle contains at least two members of C. The sixteen
vertices of F = G − C induce a triangle-free graph which must
**contain an induced five-cycle through two members of the independent
eight M** defined below. This further restricts equality. It does
not exclude equality or improve the proposed order bound. This hand argument
and its inputs need independent review.

The [matching argument](MATCH-FIFTEEN.md) and [enumeration](CYCLE15.md)
use the reduction below to exclude equality.

## The sixteen vertices

Use the [excess count](FOUR-K.md#from-excess-to-triangles). Equality in
4+ε+t ≥ 15 forces ε = 9, t = 2 and |D| = 7. All contact sets in D
lie in the same three labels C of K. The fourth label together with D
forms an independent eight M. Of these eight vertices, three see all
of C and five see two labels each. Call these vertices full and double,
respectively. The other eight vertices R have at most one contact in C.
Call vertices of R with one contact singles and write s for their count.

Each triangle in K uses at least two labels of C. Every other
triangle uses a pair of labels from a contact set in D, so the
assertion holds for all triangles. In particular F is triangle-free,
and adjacent vertices of F have disjoint contact sets in C. We have

```text
e(F) = 74 − 3 − (3·3 + 5·2) − s = 52 − s.
```

As in the [earlier proof](FOUR-K.md), call an edge usable when its
ends can be together in one of nine cliques partitioning G. An edge
inside the prescribed set S exists, and none there can be usable.
We show that if F is bipartite, **every** edge of G is usable.

## The two parts

The independence bound of eight gives two parts of size eight.
Each part sees all three labels in C. By Hall's theorem there is a
perfect matching, since a deficient subset and its nonneighbors
in the other part would form an independent nine. It must match M
to R because M is independent. A perfect matching and C already
give nine cliques. Thus the three edges of C are usable.

We will also use matchings of size seven. If the two unmatched
vertices together see C, distribute its labels between them. The
result is nine cliques. Each contact of either unmatched vertex is
usable by assigning its label first. In particular deleting a matching
edge incident to a full vertex or a single makes all contacts of
that pair usable. For a single its mate has the other two labels.

There are 12+s missing edges across the cut. Write a for the smaller
number of members of M on a side.

* If a = 0, take one single for each label on the side opposite M.
  The three require 19 missing edges altogether. The remaining
  singles each require at least one more, exceeding 12+s.
* If a ≥ 3, the split of M costs a(8−a) ≥ 15 misses. The singles
  cost at least s further misses. To see this for each label, if
  there are multiple-contact vertices carrying it on both sides,
  charge each single to one such vertex opposite. Otherwise all
  multiple-contact vertices carrying it lie on one side. There are
  at least three of them. Choose an opposite single carrying that
  label. Charge the singles on its side to multiple-contact vertices
  and each single on the other side to the chosen single.

The same charging argument works for a = 1 or 2. In the two
remaining cases call the parts X and Z. Put the a members of M in
X and write Y = X − M, N = Z ∩ M, W = Z − M. Thus the perfect
matching consists of two separate matchings, from Y to N and
from the a members of M in X to W.

## Two against six

Here the twelve misses within M and the charges for the s singles
use the entire budget. A single must see a label carried by **exactly
one** multiple-contact vertex on the opposite side. Indeed if the
opposite count is zero, carrying the label on both sides requires
a single opposite, and that single misses at least three opposite
members of M, exceeding the budget. If the opposite count is two
or more there is again a strict surplus. Thus the only misses
outside M are the single charges, each to one member of M.
In particular all Y–W edges are present.

Suppose X has at most one full vertex. N contains at least two full
vertices, so Y has no singles. The Y–N cut is complete. All its
edges are usable. For any Y–W edge, start with a perfect matching
in which its Y endpoint is paired with a full vertex of N. Replace
the two incident matching edges by the Y–W edge. The two displaced
members of M can absorb C. This also makes all contacts of the
members of M in X usable. Any edge from M in X to W omitted by
the perfect matching can be inserted by dropping the two incident
matching edges. Pair the displaced member of W to the mate of a
full vertex of N, freeing that full vertex to absorb C with the
displaced member of M in X.

To use any contact in N, choose a member of M in X whose contacts
together with those of the specified vertex cover C. This is possible
because Y has no contacts and X sees C. Join their two matching
mates using the Y–W edge, and distribute C.

If both members of M in X are full, W has no singles. Every Y–W
edge and every contact in N is usable by joining mates as above,
now using a full vertex of X. Both matching edges from X ∩ M to W
can be chosen either way. To use any Y–N edge outside a fixed
matching, insert it in place of the two incident matching edges.
Join the displaced member of Y to any member of W, leaving that
member's full mate and the displaced member of N to absorb C.
This finishes the split.

## One against seven

Write m for the single member of M in X and r for the member of W.
The perfect matching uses mr. Let u count singles in Y, let c be 1
if r is a single and 0 otherwise, let q count the neighbors of r in
Y and let d count misses between Y and N. Thus

```text
d = q+u+c−2 ≤ 5+u.
```

Indeed if c = 1, the label of r is absent from m, hence present in Y,
so q ≤ 6. Each single in Y misses at least two full vertices of N,
giving u ≤ 5. When m is double, N has three full vertices and
1 ≤ u ≤ 2. In both cases q > 0 by the displayed identity and d ≥ 2u.

If m is full and q = 7, every r–Y edge and every contact in N
is usable by joining r to a matching mate in Y and freeing m.
For a Y–N edge outside a perfect matching, insert it in place
of the two incident matching edges, and replace mr by an edge
from r to the displaced member of Y. The full vertex m absorbs
C together with the displaced member of N. This settles that case.

### Flexibility of the seven pairs

In the remaining cases d ≤ 9. Indeed when m is full we have
c = 0, q ≤ 6, d ≤ 4+u and 2u ≤ d. Otherwise d ≤ 7.
A nonempty proper subset of Y of size j with exactly j neighbors
in N costs at least j(7−j) misses. Thus j can be only one or six.

* Six rows missing the same column cost at least 6+u misses,
  since each single misses at least two columns. This exceeds d.
* One row of degree one costs at least six misses. If blank it
  costs at least 6+2u together with the singles, impossible.
  If a single it costs at least 6+2(u−1) in total. Thus u = 1
  and d = 6. This requires m double, since a full m would have
  d ≤ 4+u. In this exceptional case write y₀ for that single and
  n₀ for its only neighbor. The other six rows are complete.
  The single sees the label absent from m, so n₀ is double
  and misses the same label as m.

Consequently after setting aside any y in Y and n in N, the remaining
six pairs can be matched, except possibly for n = n₀ and y ≠ y₀.
This follows by Hall, since a newly deficient subset must previously
have had exactly its own size in neighbors, including n.

### Using the remaining edges

If m is full there is no exception. Every Y–N edge can be used in a
perfect matching. Set aside any neighbor of r in Y with any member
of N, match the rest, then use the edge to r and let m and the
unmatched member of N absorb C. This covers all r–Y edges and all
contacts in N.

If m is double, let p be its missing label and take a vertex yₚ
of Y seeing p. For any neighbor of r in Y, set it aside with a full
vertex in N and match the rest. Joining the neighbor to r leaves
m and that full vertex to absorb C. This uses every r–Y edge and
every contact at m. For contacts at a vertex n in N there are two
choices.

* If n misses p, leave n and yₚ unmatched, retaining mr. They
  cover C together. Even in the exceptional case yₚ = y₀.
* If n sees p, set it aside with a neighbor of r in Y. Join this
  neighbor to r and let n and m absorb C. Here n cannot be n₀.

Every Y–N edge can be used in a perfect matching except possibly
an edge from n₀ to a vertex y other than y₀. To use this edge,
set aside y₀ and any full vertex of N. Keep mr and match the six
complete rows to the remaining six columns, including the requested
edge. The full vertex can take all of C.

This covers every edge and contradicts S. Consequently F is
nonbipartite.

## Why there is a five-cycle

For each label i let pᵢ be the number of double vertices missing i.
The three counts sum to five. A single carrying i can see only those
pᵢ vertices in M. It must see at least one member of M, or together
they would be an independent nine. Also at most five singles can
carry any one label. They are independent and none is adjacent to
any of the three full vertices.

Every vertex has degree at most eight in F because its neighborhood
is independent. Count at most 8(8−s) edges incident to the vertices
of R without contacts. The remaining edges go from singles to M
or between singles. Suppose s ≥ 5.

* If every pᵢ ≤ 3, Mantel's theorem bounds the edge count by
  8(8−s)+3s+⌊s²/4⌋. This gives at most 45,43,41,40 for
  s = 5,6,7,8 respectively. Each is less than 52−s.
* If the counts are 4,1,0 in some order, let j singles carry the
  second label. The third cannot occur. At most j(s−j) edges
  join singles. Thus the bound is
  8(8−s)+4(s−j)+j+j(s−j) ≤ 64−4s+⌊(s−3)²/4⌋,
  giving 45,42,40,38, again inadequate.
* If one count is five, all singles carry that label, so s ≤ 5.

Thus s ≤ 5 with equality possible only in the last distribution.
We have e(F) ≥ 47. Since F is nonbipartite and triangle-free, its
shortest odd cycle has length g ≥ 5. For g ≥ 7 the
[shortest-cycle bound](FOUR-A.md) gives at most
g+2(16−g)+⌊(16−g)²/4⌋ ≤ 45 edges. Hence g = 5.
Such a cycle is induced and uses at most two members of M.

## Choosing the cycle

In fact some five-cycle uses **exactly two** vertices of M.
First, a five-cycle inside R would leave only three other members
of R. Those three account for at most 24 incident edges, and each
member of M can see at most two cycle vertices. Thus F would have
at most 24+16+5 = 45 edges, impossible.

Suppose we have a cycle x,u,v,w,z in that order, with x its sole
member of M. Write t for the number of singles among u,v,w,z.
A single has degree at most seven in F. Its neighborhood is
independent and can be enlarged by its label in C. The other four
members of R therefore account for at most 32−(s−t) incident edges.
Let h be the number of the seven vertices of M outside the cycle
that see two cycle vertices. Counting edges gives

```text
52−s ≤ 32−(s−t) + 5 + 7 + h,   so h ≥ 8−t.
```

If any of these h vertices sees u,w or v,z, replace the intervening
vertex of the cycle by it and we are done. Otherwise all h see u,z,
since none sees x and consecutive neighbors are impossible. Each of
v,w needs a neighbor in M. These must be distinct, outside the cycle
and outside the h. Thus h ≤ 5 and t ≥ 3.

One of u,z is now a single. Its neighbors in M include x and the h,
so its label has pᵢ ≥ 1+h ≥ 9−t. As pᵢ ≤ 5 this forces t = 4
and pᵢ = 5. But then all singles carry the same label, contrary
to the edge vw. This proves the assertion.

A next search can start with the pattern x,a,y,b,c in cyclic order,
where x,y belong to M and a,b,c to R. The adjacent b,c have
disjoint neighborhoods in M and a sees both x and y. The existence
of a completion under all the coloring and planarity requirements
remains open.

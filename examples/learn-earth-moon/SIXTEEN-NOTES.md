# The case of sixteen intersecting triples

**Hand draft for review. No new bound is claimed.** This investigates
the next case after [the matching argument at fifteen](MATCH-FIFTEEN.md).
The two large deletion cases below use direct matchings. Individual
exposability in a matching missing two vertices gives no guarantee of
joint exposability. The argument and inherited hypotheses still need
independent checking. A [Makoto check](deletions16/README.md) covers the two
large deletion cases. The other steps are by hand.

## Hypotheses and counts

Suppose a minimum-order counterexample has one of the
[seven connected cuts](SEVEN-WALKS.md). Assume the order-nineteen
side A has an independent four and exactly sixteen independent triples,
and every two such triples meet.
Use the deductions of [the four-clique argument](FOUR-K.md). In
G, the complement of A, we have 74 edges, independence number at most
eight, and a prescribed eight-set S containing an edge but no usable
edge. An edge is usable if its ends can share a part of a partition
of G into nine cliques.

The equations 16 = 4+ε+t, ε ≥ 9 and ε−t ≤ 7 force ε = 9 and t = 3.
Take the triangle C of labels containing all multiple-contact sets
from outside the four-clique. Every triangle uses at least two
members of C. Thus F = G − C is triangle-free on sixteen vertices
and adjacent vertices of F see disjoint sets of labels.

* The independent set M has four full vertices seeing all three
  labels, including the fourth vertex of the original four-clique,
  and three doubles seeing two each.
* The other nine vertices are rows. There are s singles seeing one
  label and 9−s blanks seeing none. Thus e(F) = 74−3−12−6−s = 53−s.
* Degrees in F are at most eight. A vertex with any contact has
  degree at most seven, since its neighborhood and one of its
  labels are independent.

Write pᵢ for the number of doubles missing label i and sᵢ for the
number of singles carrying it. Those singles together with 7−pᵢ
members of M are independent, so sᵢ ≤ pᵢ+1 and s ≤ 6. Count at most
8(9−s) edges incident to blanks. At s = 6 this leaves at least 23
edges from singles to doubles or between singles. Each double sees
at most four singles, and there are at most nine edges between
singles by Mantel's theorem. Hence **s ≤ 5 and e(F) ≥ 48**.

The count s ≤ 5 is sharp before imposing the condition on S. Replace
the five vertices of a cycle in order by independent sets of sizes
4,3,4,4,1, joining consecutive sets completely. Take these to be
four full vertices, three blanks, four singles carrying a, three
doubles missing a together with a single carrying b, and one blank.
The result has 48 edges. An independent set meets at most two
nonconsecutive parts. Its size is at most eight, with every eight
seeing all three labels.

## Independent eights without full vertices

Let I be any independent eight in F containing no full vertex.
Write d for its doubles and u for its singles. Every such I sees all
labels, or an extra label would make an independent nine in G. Put
P = V(F) − I. Count edges incident to the d+1 rows in P first, then
the edges from the members of M in P to I. Each full vertex sees
only blanks. Thus

```text
53 = e(F)+s ≤ 8(d+1) + 7(3−d) + 4(8−d−u) + u = 61−3(d+u).
```

Consequently d+u = 2, and the only possibilities are two doubles
missing different labels or a double and a single carrying its
missing label. In particular there is **no independent eight of
rows**. In either case I contains six blanks.

The two units of slack in this count pay for the following combined.

* Each edge between rows of P costs one for double counting.
* Each full vertex of P costs one per missed blank of I.
* Each double of P costs one per missed blank of I, and also one if
  it misses the single when there is one. When I has two doubles the
  sole double in P already costs one, since it has at most six
  neighbors in I against the bound of seven.
* Rows in P contribute their degree deficits from eight for blanks
  and seven for singles.

In particular the cut from M in P to the six blanks of I has at
most one missing edge in the two-double case and at most two in
the other case. A row in P adjacent to a member of M in P sees at
most one or two of those blanks respectively, by triangle-freeness.

## Existence of a perfect matching

By Tutte's theorem and parity, a failure leaves at least k+2 odd
components after k deletions. At k ≥ 6 this violates independence.
Eight odd components on ten vertices give an extra independent
vertex from either a component of order three or an additional
component of order two. For k = 2,3,4,5 the upper bound

```text
8k + ⌊(15−2k)²/4⌋ ≤ 46
```

follows by counting incident edges of the deleted vertices and using
Mantel on the remaining components. Concentrating surplus vertices
in one component maximizes the sum of the Mantel bounds. At k = 1
with fewer than two singletons the largest possible bound is
8+30+2 from orders 11,3,1. With two singletons the remaining
thirteen have independence at most six and hence are nonbipartite.
The [shortest odd cycle bound](FOUR-A.md) gives at most 37 edges
there. At k = 0 without a singleton, the split 3,13 gives at most
2+42. This leaves an isolated vertex.

Deleting it leaves fifteen vertices with independence at most seven,
maximum degree at most seven, and at most 50 edges by the same
odd cycle bound. Thus 3 ≤ s ≤ 5. For an isolated blank, single or
double respectively, count edges incident to the remaining blanks,
then single–double edges and edges between singles. The bounds are

```text
7(8−s) + 3s + ⌊s²/4⌋,
7(9−s) + 3(s−1) + ⌊(s−1)²/4⌋,
7(9−s) + 2s + ⌊s²/4⌋.
```

All fall short of 53−s except equality for an isolated double at
s = 3. Then all singles must see both remaining doubles while also
having edges among themselves.

For an isolated full vertex at least 6s−10 edges must go from
singles to doubles or between singles. At s = 5 this requires 20
against at most 3·4+6 = 18. At s = 4 we need 14. If the singles
all carry one label they give at most twelve edges, otherwise every
double sees at most three, giving at most 3·3+4 = 13.

At s = 3 we need eight edges. Three distinct labels permit at most
3+2. With a split of two singles carrying a and one carrying b,
equality requires both a singles to see all three doubles and
the b single. All six blanks have degree seven and there is no
edge between blanks. A blank seeing an a single misses all three
doubles and the b single, leaving only three full vertices and the
two a singles available. Thus the six blanks and the two a singles
are eight independent rows, impossible.

Finally if all three carry a, all doubles must miss a. The sum of
missing single–double edges, blank degree deficits from seven and
edges between blanks is one. An adjacent pair of blanks would have
degree sum at most 9+2 against a required 13 or more. Now a blank
of degree seven must see a single, since there are just six members
of M left. At least two singles see all three doubles. A blank seeing
either has at most three full neighbors and three single neighbors.
A blank seeing only the remaining single misses at least two doubles
and also falls short. Thus no blank has degree seven, a contradiction.

Fix a perfect matching of F. It makes all edges of C usable and
removing a matched edge at a full vertex makes all that vertex's
contacts usable. More generally, a matching of size seven whose
two exposed vertices together see C gives nine cliques. Assign the
labels to those two vertices, choosing any desired contact first.

## Three matching problems

Use the [matching lemma at fifteen](MATCH-FIFTEEN.md#a-near-perfect-matching-lemma)
with deficiency δ equal to one or two. In the latter case the same
proof starts with a maximal deletion U leaving |U|+2 odd components,
which exists by Tutte and parity. The given matching leaves two
components without partners in U. Start alternating paths at both.
Each reached member of U brings in its matched component, and each
reached component can individually be left without a partner by
switching along a path from a root. Counting the reached components
forces every maximum matching to pair the reached members of U into
distinct reached components and to match the rest of the graph
outside these sets internally.

In each graph X write D for the individually exposable vertices of a
maximum matching, L for their outside neighbors, k = |L| and Y for
the remaining y matched pairs. There are k+δ factor-critical
components of D. Write s′ for the singles of X and s_D, s_L, s_Y
for their counts in these three sets. The symbol d will now denote
the number of members of M in D. In all three applications any
exposable full vertex suffices, so D contains only rows and doubles
if the requested construction fails.

1. **An edge xq of F.** Take X = F − {x,q} and let t count the
   removed members of M. If X has a perfect matching the edge is
   usable. Otherwise the fixed matching gives deficiency two.
   Counting xq once and using the degree bounds gives
   e(X)+s′ ≥ 38+t. We seek two jointly exposable vertices covering C.
2. **Contacts of a double m missing p.** Take X = F − m. It has
   deficiency one and e(X)+s′ ≥ 46. We seek an exposable vertex
   seeing p. If this fails then D avoids p, d ≤ 2, and the originally
   exposed mate of m is a blank.
3. **A single m carrying p, with m and p in S.** Use this only after
   the first two problems have been settled. Then S consists of p
   and seven independent vertices of F, excluding all full vertices
   and all doubles carrying p. Take X = F − m, of deficiency one.
   An exposed full vertex or a double missing p suffices. Otherwise
   the d doubles in D all carry p. Among the fifteen possible
   neighbors of m in F, six fellow members of S, four full vertices
   and these d doubles are disjoint sets of nonneighbors. Thus
   deg_F(m) ≤ 5−d and e(X)+s′ ≥ 47+d. The originally exposed mate
   of m is a row.

### A nonsingleton component of D

Such a component has at least five vertices in a triangle-free graph.
Count at most eight incident edges at each member of L, use Mantel
on Y and concentrate the surplus of D in one component. This gives

```text
e(X) ≤ 8k + y² + ⌊(|X|−2k−2y−δ+1)²/4⌋.
```

For edges, max(0,3−k) ≤ y ≤ 4−k because there are at least three
full vertices, all in L or Y. For contacts the corresponding range
is max(0,4−k) ≤ y ≤ 5−k. For positive y the displayed maxima are
at most 31 for edges and 39 for contacts, both too small.

For y = 0 the possible k are 3,4 for edges or 4,5 for contacts.
The remaining nontrivial component has order seven or five and at
most ten or five edges by the odd-cycle bound. Every full vertex in
L costs a degree deficit of at least one. For edges this gives
24−3+10 = 31 or 32−3+5 = 34. In the latter case s′ ≥ 4 is necessary,
but each full vertex then has at most 9−s′ ≤ 5 neighbors. For
contacts the bounds are 32−4+10 = 38 and 40−4+5 = 41. The latter
requires s′ ≥ 5 and each full then has at most four neighbors.

## When D is independent

Now y = 6−k for edges and 7−k for contacts. Adjoining all of D to
an independent set of Y gives α(Y) ≤ y. Set

```text
w = y − |M ∩ Y|,     c = y² − e(Y),     h = |M ∩ L|,     B = 8k+y².
```

Both w and c are nonnegative. Counting edges incident to L gives

```text
e(X)+s′ ≤ B − h + s_D + s_Y − c.                            (1)
```

Counting M in X gives the following requirements. The bound on
s_D uses the blank originally exposed in the double case.

| Application | h | Upper bound on s_D | Required s_Y−w−c |
|---|---|---|---|
| Edge | 1+k−t−d+w | k+2−d | ≥ 37−B |
| Double | k−1−d+w | k−d | ≥ 45−B |
| Single in S | k−d+w | k+1−d | ≥ 46+d−B |

The expression s_Y−w−c is at most y since Y has y+w rows.

For edges at k = 0,1 and doubles at k = 1,2 the required lower
bounds are 1,4 at y = 6,5 respectively. For singles in S at k = 1
the requirement is at least two at y = 6. Consequently c ≤ 4−w
at y = 6 or c ≤ 1−w at y = 5. The odd-cycle bound forces Y bipartite
since a nonbipartite graph would have at most 31 or 21 edges. Its
parts have equal size by independence. Splitting the y−w members of
M costs at least y−w−1 missing edges, too many. At least one full
vertex is in Y in every case here. At most w singles can share the
side of M, and each opposite single misses a full vertex. This
contradicts the positive requirement.

For edges at k = 2,3 the requirements 5,4 exceed y. For doubles at
k = 3,4 the same holds. For singles in S at k = 2,3,4 the lower
bounds 5,6,5 all exceed s′ ≤ 4.

### An edge at k = 4

Here y = 2. Equation (1) requires s_D+s_Y ≥ 7−d+w+c. Thus
d ≥ 2+w+c. If c = 0 then Y is a complete two-by-two cut containing
at least d−1−w ≥ 1 full vertices, since at most 3−d doubles remain.
All the M vertices lie on one side, so s_Y ≤ w, contradicting the
requirement of one. If c > 0 we must have d = 3, w = 0, c = 1.
Then both members of M in Y are full and the required two singles
cannot be matched to them.

### An edge at k = 5 or 6

At k = 5, D has size seven and Y is an edge. Each endpoint completes
D to an independent eight, so any missing label of D would have
to occur at both ends of that edge. Thus D sees all labels. Choose
a row endpoint of Y and adjoin it to D to make I. At k = 6 simply
take I = D. In both cases I contains no full vertex, and the
independent-eight count above applies. The d doubles of I are
precisely those of D.

When k = 5 the chosen row endpoint must be blank, since D already
needs at least two contacted vertices. The other endpoint z of Y
sees only its mate in I, so the slack calculation precludes z in M.
It must be a row. Both x and q are in P = V(F) − I.

For counting, the total degree of members of M in P is at most 35
if d = 2 or 42 if d = 1. The remaining edges are exactly row edges
within P and edges from rows of P to I. There is at most one row
edge within P for d = 2 by the slack calculation, and for d = 1
there are only two rows in P so again at most one. A row of P
adjacent to a member of M in P has at most three neighbors in I
if d = 2 or four if d = 1, by the blank-neighbor bounds above.
In both cases there are at most three singles in F, since I has
2−d and P has at most d+1. Hence at least 50 edges are needed.

* At k = 5, d = 2, if x,q are rows their disjoint neighborhoods
  in I have total size at most eight. Including z gives at most
  35+1+8+1 = 45 edges in F. If only one is a row we get at most
  35+1+3+8+1 = 48. At d = 1 just one of x,q can be a row besides
  z, giving at most 42+1+4+1 = 48, again too few.
* At k = 6 we try to match L to the six blanks of I, exposing the
  two contacted vertices together. It suffices to match the rows
  of L to distinct blanks. The remaining balanced cut has at least
  four members of M on one side and at most two missing edges, so
  has a perfect matching by Hall's theorem.
* For d = 2 and two row endpoints x,q, the sole row of L must
  therefore see no blank if the attempt fails. This gives at most
  35+8+2+1 = 46 edges. For one row endpoint the two rows of L
  would either include one with no blank neighbor or together see
  only one blank. Their combined degrees into I are at most ten,
  giving at most 35+3+10+1 = 49. Both contradict e(F) ≥ 50.
* For d = 1 and two row endpoints there are no rows of L to match
  first. For one row endpoint the remaining row of L would need
  to see no blank. Then e(F) ≤ 42+4+2+1 = 49, again too few.

This deals with edges directly, without any assumption that arbitrary
vertices of D can be exposed together.

### Contacts at k ≥ 5

For a double at k = 5, (1) gives s_D+s_Y ≥ 6−d+w+c and d ≤ 2.
As D avoids p, both parts of a complete two-by-two cut on Y would
have to see p, which is impossible. Thus c ≥ 1 and the inequalities
force d = 2, w = 0, c = 1. Both M vertices of Y are full and a
matching to the two required singles is impossible. At k = 6,7
the independent eight formed by D, with either endpoint of the
remaining edge when necessary, forces D itself to see p.

For a single in S at k = 5, (1) requires s_D+s_Y ≥ 8+w+c, impossible.
At k = 6 the requirement is at least 4+w+c, forcing w = c = 0 and
four singles outside L. There are at most eight rows in X and at
least three full vertices in L. Each of those full vertices sees
at most four rows outside L. Counting edges internal to L at their
row endpoint permits charging only the external neighbors of its
full vertices, giving a strict deficit in (1).

At k = 7 use I = D, an independent eight without full vertices.
It has d ≥ 1 and exactly 2−d singles. All four full vertices in L
see at most six members of D, so the same counting convention
subtracts at least four more in (1). Thus

```text
e(X)+s′ ≤ 56−(7−d)+(2−d)−4 = 47 < 47+d.
```

### Contacts at k = 0

Here D consists of the originally exposed row r, isolated in X.
The graph Y has independence at most seven.

For a double, r is blank and e(Y) ≥ 46−s. At s ≥ 3 its 8−s blanks
leave at least 6s−10 edges between singles or to the remaining two
doubles. The upper bound 2s+⌊s²/4⌋ falls short except at s = 3,
when equality would require all singles to see both doubles and
have edges among themselves.

For s ≤ 2 the odd-cycle bound of 43 forces Y bipartite with parts
of seven. Each part sees all labels, since r can be added. Keeping
the six members of M on one side would require three singles on the
other. Splitting them costs at least five of at most 3+s misses.
Equality requires s = 2, a split of one against five and no other
misses. If the lone member is full, either side's singles miss
opposite full vertices. If double, its side needs a single to supply
its missing label and that single misses the opposite full vertices.

For a single in S, write v = s_Y. We have e(Y) ≥ 47−s_D−v and
s_D ≤ 1. The 7−v blanks leave at least 6v−2−s_D edges between
singles or to doubles. This exceeds 3v+⌊v²/4⌋ for 2 ≤ v ≤ 4.
At v ≤ 1 there are at least 45 edges, forcing a balanced bipartite
Y. Splitting its seven M vertices costs at least six misses, so the
seven rows form one independent part. With r this gives the
forbidden independent eight of rows.

## Review status

The intended contradiction is that every edge of F, all edges of C,
all full and double contacts, and any single contact within S are
usable. This would leave no possible required edge in S. The draft
depends on the earlier cut reductions and matching argument. Review
should check the isolated-full case, the two-root matching lemma,
the arithmetic of (1), and the simultaneous matching construction
at k = 6. Two matching implementations agree on the relaxed cuts
in the [table](deletions16/expected.txt). No increase to a lower bound or prize result is recorded
here.

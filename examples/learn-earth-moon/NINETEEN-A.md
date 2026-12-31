# The side with eight prescribed colors at order nineteen

**Proposed conditional reduction.** Assume the seven [connected
22-edge patterns](SEVEN-WALKS.md) and |A| = 19, the first order
left by the [two-triangulation proof](PENDANTS.md). Take any
nonadjacent pair p,q of the prescribed eight-set S. Every induced
vertex-minimal nine-chromatic J in A − {p,q} has order **11,
16 or 17**. This note excludes 12 through 15. It does not yet
raise the lower bound of nineteen. The reduction needs independent
review, including the hypotheses of the finite step.

## The outside vertices

The [degree and color assumptions](SEVEN-WALKS.md#internal-chromatic-numbers-and-degrees)
give 97 edges in A, minimum degree seven, chromatic number nine
and eight distinct colors on S in every nine-coloring. There is a
missing pair in S, since contracting B in each layer would otherwise
give a biplanar nine-clique. Deleting p,q still leaves chromatic
number nine, since otherwise we could give them a fresh ninth color.
Any vertex in J can be exposed in a singleton color by coloring
its deletion with eight colors. A nonadjacent pair in J can also
share a color by moving one vertex into the other's singleton class.

Let j = |J|, R = A − J, r = |R| and e be the number of edges
touching R. Write P,Q for the neighbors of p,q inside J, and
C = S ∩ J. Erase the colors at p,q in any nine-coloring of A.
Their available sets are disjoint subsets of the three colors
outside S − {p,q}, since we may choose either color independently.
Thus their degrees in A sum to at least fifteen.

First consider orders thirteen through fifteen.

For any s vertices in R at least f(s) = 7s−s(s−1)/2 edges touch
them. If they include p,q, add two for the missing edge and the
degree sum. The [critical edge bounds](RAINBOW18.md#critical-deletions)
give the following budgets, reserving f(r−2) for vertices besides
p,q. The smallest possible j is eleven by the [small-order
argument](GENERAL.md#cut-bounds).

| j | r | Minimum edges of J | Maximum e | Maximum sum of sizes of P,Q | Minimum size of C |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 6 | 61 | 36 | 14 | 2 |
| 14 | 5 | 65 | 32 | 14 | 3 |
| 15 | 4 | 68 | 29 | 16 | 4 |

### Assigning the same color

Remove vertices of R − {p,q} one by one when they have at most
seven neighbors in J and the still remaining vertices of that set
combined. We can restore them in reverse order avoiding the color
assigned to both p,q. If k vertices get stuck, the edges from those
vertices to J or among themselves number at least
g(k) = 8k−k(k−1)/2. The rest require at least f(r−k)+2 further
edges. At k ≥ 2 the sums in increasing order of k are 39,41,41
for j = 13, then 35,36 for j = 14, and 30 for j = 15. All exceed
the budget.

Suppose a singleton t is stuck. Put T = N(t) ∩ J and H = J + t.
Now |T| ≥ 8. The following bounds apply to L = R − {t} and
F = S ∩ H.

| j | Size of L | Maximum edges touching L | Maximum sum of p,q neighborhood sizes in H | Minimum size of F |
| ---: | ---: | ---: | ---: | ---: |
| 13 | 5 | 28 | 10 | 3 |
| 14 | 4 | 24 | 11 | 4 |
| 15 | 3 | 21 | 14 | 5 |

Any H coloring extends after one compatible prescription on p
or q, or prescribing a common compatible color at both. In the
first two rows each low vertex in L has at most six neighbors in
H by reserving f(|L|−1) edges. Remove unassigned vertices as above,
avoiding the prescribed color on reinsertion. At k ≥ 2 the lower
bound g(k)+f(|L|−k) is at least 33 in the first row and 28 in
the second, since at least one vertex is already prescribed. In
the last row each of p,q has at most eight H neighbors. The third
vertex of L has at most six by the degree sum of p,q. Color the
two endpoints first and then the third.

Consequently in each H coloring the two H neighborhoods of p,q
must show all nine colors between them, and each must show all
colors of F. Their sizes therefore sum to at least 9+|F|. This
excludes the first two rows. In the last row only equality fits.
Then |T| = 8, |F| = 5 and all three vertices of L belong to S.
Every J coloring extends to t and then to L.

The set T cannot form a clique, so color J making two of T equal.
Then t has at least two choices. Thus P ∪ Q must already display
all nine colors. Otherwise choose t to avoid a missing color and
assign that color to p and q. Write b for the number of edges
from t to p,q, so |P|+|Q| = 14−b.

* If t is outside S then C has five members. Both P and Q must
  display all five colors, since t can avoid any one prescribed
  color. This forces b = 0. Then every singleton in J must be
  covered by P ∪ Q, impossible with fourteen neighbors in total.
* If t belongs to S, expose each member of C. The vertex t has
  an available color and must differ from the singleton since
  both are in F. Each of p,q must be adjacent to it. Hence
  C ⊆ P ∩ Q and b ≤ 1 by the nine displayed colors. Again b = 0
  cannot cover J. If b = 1 the endpoint missing t must see all
  of J − T. Indeed t can take the singleton color of any such
  vertex. That endpoint would have at least seven neighbors in
  J − T and four in C, since t also sees C. This exceeds eight.

Thus there is no stuck set. Exposing any vertex missed by P ∪ Q
would let p,q share its color, so **P ∪ Q = J**. This leaves
at most 23,18,14 edges, respectively, incident to the other four,
three or two vertices of R. Their degree sums are at most 29,21,15.
All these vertices have degree at most eight, so **any proper
coloring of J together with p,q extends greedily to A**.

### The only possible imbalance

Write Z = P ∩ Q. Its size is at most one at orders 13 and 15,
and zero at order 14. If both neighborhoods have size at most
eight then any J coloring extends at both endpoints, so exposure
forces C ⊆ Z, impossible. Relabel so |Q| ≥ 9. Now |P| ≤ 7.
We must have C ⊆ Q, since q could take any missed singleton
and p could follow. If Q misses a universal vertex of J then q
can always take its color, again forcing C ⊆ Z. Thus Q contains
all universal vertices, also called hubs.

Let M = J − Q. Then P is the disjoint union of M and Z. For
each J coloring admitting a color on q, the set P must show all
the colors on C and q, since p could take any missing one. These
are distinct. A hub in C must belong to Z because its color is
always a singleton in J. Finally the edge budget is

```text
|E(J)| + |Z| ≤ 97 − f(r−2) − j = 62, 65, 69 respectively.
```

## A triangle-free complement

The complement D of J is triangle-free at order fifteen by the
[complement bound](SPLIT-A.md#a-complement-bound). Here is a hand
argument for the other two orders with the budgets just obtained.
Assume an independent triple I in J. Its deletion leaves chromatic
number eight. Take a vertex-minimal induced eight-chromatic graph
there. This must be an eight-clique K. Indeed order nine is
impossible as in the [critical-graph argument](TRIANGLE18.md#a-critical-graph-on-sixteen-vertices).
At orders ten and eleven the same Gallai bounds give at least
40 and 45 edges. The remaining s vertices require at least
8s−s(s−1)/2+3 further edges by the minimum degree eight in J
and the three missing edges on I. At order 13 this gives at least
64 edges, and at order 14 at least 69, both too many.

Color K with eight different colors. For each vertex outside K
its list consists of its neighbors in K in D. Let U be the set
outside K, so |U| is five or six. Put d = j−9, the maximum
allowed degree in D by criticality. Let b be the number of edges
in D[U] beyond the triangle I and let δ be the degree shortfall
from d summed over U in D. Then

```text
|E(D)| = d|U| − 3 − b − δ ≥ 16 or 26 respectively,
```

so b+δ ≤ 1. Every vertex of U − I has list size at least d−1,
and all but at most two have size d. The three lists on I have
size d−2, except that at most one may have size d−3.

For j = 13 choose colors for the two members of U − I. If their
lists intersect, they can use one common color when b = 1 comes
from their mutual nonedge in J. In that case all lists on I have
size two. Otherwise seek two distinct colors. If a singleton list
occurs on I, avoid it on both vertices. One list can lose a color to the extra edge of D[U] before
avoidance. After avoidance the two lists have sizes at least two
and three in some order. Restrict them to these sizes. There are
at least 2·2 ordered choices with distinct colors. At most one
unordered pair occurs twice, since both its colors would have to
belong to the smaller list. Thus at least three unordered pairs
are available. At most two pairs are forbidden by the other lists
on I. With no singleton, either both lists on U − I have
size at least three and one has size four, or the two size-three
lists are disjoint after handling the common-color case above.
In the former case there are at least six possible unordered pairs,
and in the latter nine, more than the three forbidden pairs.

For j = 14 choose three distinct colors for U − I. If one list
on I has size two, avoid one of its colors throughout U − I.
Then each of the three lists still has size at least three, and
at least two have size at least four. Without this avoidance
each has size at least four. There are at least four unordered
triples of representatives in either case. If all three lists
have size at least four,
there are at least 4·3·2 ordered choices and at most six orders
per triple. With sizes at least 3,4,4 there are at least 3·3·2
ordered choices, and if only three unordered triples occur then
each occurs in all six orders. Every one must then lie inside
the first list, impossible if that list has size three.
At most three triples are forbidden by the lists on I.

In all cases each vertex of I has a remaining color. As these
vertices are independent in J, this gives an eight-coloring of
J, a contradiction.

## Finite matching check

Use d = j−9 again. By the [structure calculation](STRUCTURE.md#structure-of-one-side),
D consists of 17−j isolates and one triangle-free factor-critical
component G on 2d+1 vertices. It has maximum degree at most d and
at most d²+1 edges. The lower bounds from the budget are 16,26,36
respectively. Thus |E(G)| is d² or d²+1, with only the higher
alternative at j = 14. The maximum size z of Z is one exactly
when j is 13 or 15 and |E(G)| = d²+1. Otherwise z is zero.

### Generating all required forms

G has a shortest odd cycle of length five. The [odd-cycle
count](STRUCTURE.md#structure-of-one-side) would give at most
d²−2 edges for a longer one. Each outside vertex has at most
two contacts with that cycle. The 2s = 2(d−2) outside vertices
therefore span at least s²−1 edges. They are bipartite. For
four vertices this follows from triangle-freeness. For six or
eight the same shortest odd cycle count bounds a nonbipartite
graph by s²−s+1. Indeed a chordless odd cycle of length 2l+1
would give at most

```text
2l+1 + (2s−2l−1)l + floor((2s−2l−1)²/4) ≤ s²−s+1.
```

The parts must have size s each. A different split could only be
s−1 and s+1 with all edges present and all outside vertices
having two cycle contacts. This would give degree s+3 > d.
Thus there is at most one omission in total from the complete
bipartite graph and two cycle contacts per outside vertex.

The [Makoto program](nineteen-a/main.mkt) tries the full form
(mode 0), one missing contact (mode 1), or one omitted cross
edge (mode 2). Relabel the exceptional vertex first in its part
and, if needed, interchange the parts. Within the interchangeable
vertices of each part sort the two-contact masks. Each mask is
independent on the cycle, and adjacent outside vertices must
have disjoint masks. These are necessary by triangle-freeness.
The program checks the degree bound and existence of a perfect
matching after each single deletion. It records for each edge ij
the set O(i,j) of vertices exposable while ij is paired, by
testing perfect matchings on the remaining 2d−2 vertices.

### Counting possible forced colors

All hubs belong to Q, so M is a subset of G. Try every M with
d−1−z ≤ |M| ≤ d. The lower bound follows from |P| ≥ |C|+1
and |C| ≥ d−2. The upper follows from |Q| ≥ 9. Put U = G − M.
The following are necessary for a vertex i of U to belong to C − Z.

* If a,b in M have i in O(a,b), expose i while pairing a,b.
  The matching pairs, exposed vertex and singleton hubs color J.
  Give q the color on a,b. Now p can take the singleton color
  of i, a contradiction. The program marks i blocked in this case.
* For each j in U with O(i,j) meeting M, pair i,j and give q
  the exposed color from M. Unless j is in Z the pair color is
  available at p. So every such partner must belong to Z. Also
  no such partner of i may itself be in C since those two colors
  would coincide.

Count unblocked vertices having no such partner as free. If
Z is empty only these can belong to C. With one possible overlap
we may add either one member of Z, including a possible hub, or
all unblocked vertices having a common unique partner in Z.
We cannot do both since the partner cannot also belong to C.
This gives an upper bound on |C| even without testing whether
all free vertices can coexist. Reject if it is below d−2.
Finally an independent d-set in G[U] gives a nine-clique in A,
using q and all 17−j hubs. The last column counts cases remaining
after testing for such a set.

```text
j  mode degree  critical  M       palette  survivors
13 0    20      20        4920    290      0
13 1    40      40        8400    110      0
13 2    40      40        8400    120      0
14 0    30      30        23760   60       0
15 0    40      40        148720  550      0
15 1    90      90        270270  160      0
15 2    80      80        240240  140      0
```

The degree and critical columns count generated forms after the
respective checks, with equivalent labelings possible. The M column
counts subsets tested across forms. The program does not assume
any particular drawing of J. Order twelve needs a separate argument.

## Seven outside a twelve-vertex J

Here j = 12, so |R| = 7. J has at least 56 edges and at most
41 edges touch R. Use the [outside argument](SEVEN-OUTSIDE.md#extending-from-h)
for this same budget. Let H be J plus the high vertices of R,
those with at least seven neighbors in J. Let L be the remaining
vertices of R and put F = S ∩ H. At most two vertices are high,
since three and the other four would cost at least 21+22 edges.
Outside S the minimum degree in A is
[at least eight](SEVEN-OUTSIDE.md#common-facts).

For one or two high vertices every nine-coloring of H extends
to A after prescribing any compatible color on one low vertex,
or the same compatible color on two nonadjacent low vertices.
With one high at most 34 edges touch six lows. Each sees at
most seven vertices of H. A stuck set of k = 2 through 5 in
the removal procedure above costs at least g(k)+f(6−k) ≥ 37.
With two high vertices at most 27 edges touch five lows, so
their degree sum is at most 37. At most one has degree above
eight, and it sees at most five vertices in H. Color this vertex
first if unassigned, then the rest. Consequently every vertex
in S ∩ L sees all |F| colors of F within H, and two nonadjacent
members see all nine colors between them. Their H neighborhoods
have total size at least 9+|F|. **We do not assume that every
J coloring extends to H.**

With no high vertex, removal works to prescribe the same color
at p,q. A stuck set of size at most two is impossible because
each vertex sees at most six in J, and sizes three through five
cost at least 43 edges as above. Hence P ∪ Q covers J, forcing
|P| = |Q| = 6 and P ∩ Q empty. A single prescription at p also
works. The only new possible stuck size is six, costing at most
34 edges inside and to J and thus allowing degree sum at most
49 there. At most one internal edge is missing by the required
sum of 48. But q then has at least 6+4 = 10 neighbors counted
there, forcing the sum to at least 50. The same applies on
interchanging p,q. Thus by exposing each member of C we have
C ⊆ P ∩ Q, impossible since |C| ≥ 1.

### A singleton test with an extra vertex

For a high vertex t put T = N(t) ∩ J, k = |T| and M = J − T.
Say c in J is exposable with t if some coloring of J in which
c is a singleton extends to t. The singleton condition is
required only on J. If k ≤ 8 or t misses a hub of J, every
c is exposable with t. For the remaining cases we use the
following finite test.

Suppose t sees every hub, k ≥ 9 and c ∈ T is **not** exposable
with t. Then all of the following hold.

1. J has 57 edges and k = 9, so J + t has 66 edges.
2. There are three distinct vertices x in J such that {c,x}
   can be a whole color class in a J coloring extending to t.
   Call the set of these vertices N.
3. If M is a triangle in J then N meets M.

Indeed J + t on thirteen vertices has at most 66 edges, so
k ≤ 10 and J has 56 or 57. By the
[seven-vertex calculation](TWO-ORDERS.md#the-seven-nonuniversal-vertices)
the complement of J consists of five isolates and a graph G
on seven vertices with a = 9 or 10 edges, degrees two or three.
The isolates are the hubs, so c is a nonhub by nonexposure and
the existence of a coloring of A. Fix M to be the first
n = 12−k labels in G. The budget requires a+n ≥ 12. The rest
of G has no independent triple since it would complete a
nine-clique together with t and the hubs.

The first line from the [same program](nineteen-a/main.mkt)
uses the [earlier subset recurrence](core12/main.mkt) for the
minimum number of cliques partitioning a set of vertices in G.
Require four on G and three after any one deletion. For each
candidate c outside M try all partitions of the other six
vertices into three cliques. A clique contained in M lets t
use that color. If none works, count c as nonexposable and
repeat the test with each clique {c,x} in place of {c}.
The recursion chooses the next class around the least remaining
label. The five hub colors are always distinct and unavailable.

```text
j  degree critical9 critical10 (G,M)  with-c  nonexposed M-triangle violations
12 25025  4620      630        3042   12288   1392       600        0
```

Here the triangle column is restricted to nonexposed cases.
The violations count is zero for each of the three conclusions,
counting labeled choices. The finite test does not use planarity
filters beyond the indicated budget and nine-clique exclusion.

### A drawing observation

Use the [split argument](PENDANTS.md#the-split-in-each-layer).
Suppose S meets J only in c and all missing S edges form a
nonempty star centered at t outside J, with all leaves y also
outside J. Suppose t and each such y see c and between them
cover J. Put X = J − {c}. If every leaf had a path to t with
interior in X in some layer, contract all components of X
touching t onto it in each layer, then B to a terminal in both.
This gives a forbidden nine-clique since S retains its contacts.
For some leaf y, then, neither layer of J + t + y stays connected
between t and y after deleting c. Splitting the remaining thirteen
vertices into two nonempty groups with no edges between them,
then adding c to each group, allows at most 34 edges per layer.
A group of s ≥ 2 permits 3s−3 after adding c and a singleton
permits one. Yet at least 56+12+1 = 69 edges occur in the union.
This contradiction does not require equality of the prescribed
sets.

### One high vertex t

No two low members of S can be nonadjacent. Suppose p,q are
such a pair, replacing the original pair if necessary. Their
H neighborhoods have total size at most 41−k−22 = 19−k and at
least 9+|F| ≥ 11. Thus k = 7 or 8.

* For k = 7 the two or more choices at t in every J coloring
  force P ∪ Q = J and C ⊆ P ∩ Q by exposure. This costs at
  least thirteen against twelve.
* For k = 8 let b count the edges from p,q to t. Then
  |P|+|Q| ≤ 11−b. The case b = 0 fails by coverage of J.
  In all cases T ⊆ P ∪ Q by singleton exposure. Since T cannot
  be a clique, choose a coloring of J making two vertices in
  T equal. Now t has at least two choices, forcing P ∪ Q to
  show all nine colors. If t is outside S, P and Q must both
  show the colors of C since t can avoid any specified color.
  This costs at least eleven, exceeding 11−b. If t belongs
  to S, it sees C by exposure and C ⊆ P ∩ Q follows too.
  Thus b = 1. The endpoint missing t sees all M, since t can
  take any singleton exposed in M. Together with T this covers
  J, impossible.

Consequently t is in S, misses at least one member y of S ∩ L
and sees C. Indeed, even when k ≥ 9 it can take the singleton
color of any missed member of C. Also y sees all m = 12−k members
of M by the same test. Write u = |L − S|, so |C| = 1+u.
The edges touching L cost at least

```text
8u−u(u−1)/2 + (6−u)(5−u)/2 + (6−u)(2+u) + max(0,m−2−u).
```

These terms charge edges touching the u vertices, the clique
on the others, the |F| colors they see in H, and the additional
cost of M at y. The budget is 41−k = 29+m with m ≤ 5. At u = 1
the cost is at least 33+max(0,m−3), already too much. For
u = 2 through 5 the first three terms alone cost 37,39,39,37.
Thus L is a six-clique contained in S and C = {c}.

If c is exposable with t, every member of L sees c and the
drawing observation applies. Otherwise use the singleton test
above. Both layers of H are triangulations since they attain
the edge bound. Each member of L missing t sees all of M.
Each missing c sees all of N, by testing the exposed pairs
{c,x} and using that t sees c. We next recover the missing edges
by contraction even when both kinds occur.

#### Two centers in triangulated layers

In each layer X = J − {c} induces a connected graph touching
both t and c by 3-connectivity of H. Consider a low vertex
missing t. It has edges to M in some layer. If all three lie
in one layer, M bounds a face of H in that layer because the
low vertex lies inside one face. Then no low vertex can have
all three such edges in the other layer, since the internal
edges of A are disjoint. The same holds for c and N.

Thus we can contract X to t in one layer and to c in the other,
restoring all missing edges, except possibly when **both** M
and N are forced to the same layer I by such triples. In that
case they are triangles in I, and M and N meet by the singleton
test. Every low vertex missing t has at least two edges to M
in I, since no two vertices of M lie on one face of H in the
other layer. In layer II contract X to c to restore all c edges
except possibly those for which all three edges to N are in I.

* If |M ∩ N| ≥ 2, choose two shared vertices and let z be the
  third member of M. In layer I of H − z, a 2-connected graph,
  Menger's theorem gives disjoint paths from t,c to those two
  shared vertices. Extend the t path to z along a triangle edge.
  Contract these paths to t and c respectively. The t set
  reaches two members of M, enough to restore every missing
  t edge. The c set reaches a member of N, enough for the
  outstanding c edges.
* If M ∩ N = {x}, exactly two low vertices can miss a center.
  Indeed there are 97−66−15 = 16 edges from L to H. Each low
  needs two, and a low missing one center needs at least four.
  One missing both needs five since |M ∪ N| = 5. The two lows
  forcing M,N into I are distinct since a single low lies in
  one face of H in I and cannot reach all five vertices there.
  Thus they use up the four extra edges and each misses just
  one center. It suffices to reach one member each of M,N in I.
  The neighbors of x in I occur on a cycle of H − x. In
  particular this cycle contains both M − {x} and N − {x}.
  Neither t nor c is on it since both miss x. As H − x is
  2-connected, take disjoint paths from t,c to distinct points
  of the cycle and truncate at first entry. Extend the t path
  to x. Along the cycle avoiding the t entry, extend the c
  path to one of the two vertices of N − {x}. The paths
  remain disjoint and their contractions recover both edges.

In each case S retains all contacts to B. Contracting B in both
layers now gives the forbidden nine-clique.

### Two high vertices

Use t,z for the high vertices, with k,l neighbors in J respectively,
and let b indicate the edge tz. Thus k+l+b ≤ 16 by reserving
25 edges for the five low vertices. The
[five-low count](SEVEN-OUTSIDE.md#two-high-vertices) applies
unchanged, since it uses only the outside budget 41, the degree
conditions and extension from H. All five lows form a clique
contained in S, |F| = 3, and a given low has at most
19−k−l−b neighbors in H.

Suppose a low vertex y misses t ∈ S.

* If l = 7, every x in M can be exposed and its color assigned
  to t, with z taking a different color. Thus y sees all of M.
  The budget 12−k−b forces b = 0 and these are all its H
  neighbors. Pick c in C, which is nonempty. It belongs to T
  by exposure. We can expose c with t as well. This is automatic
  for k ≤ 8 or a missed hub. For k = 9, J has at most
  97−9−7−25 = 56 edges so the singleton test again gives the
  exposure. Now z can avoid the color of c and y would be able
  to use it.
* For l ≥ 8 and k+l+b = 16, y has just three neighbors in H.
  These must always display exactly the palette of F. But t
  can change color with the rest of H fixed in some coloring.
  For k = 7 and b = 0 this is immediate. For k = l = 8 and
  b = 0 make two of T equal and then color z. For k = 7,
  l = 8 and b = 1 the eight H neighbors of t are not a clique.
  Any nonadjacent pair among them can be made equal in J + z,
  by criticality inside J or by using a missed singleton at z.
  Each case gives two choices at t and a contradiction.
* The remaining possibility is k = 7, l = 8, b = 0. If z is in
  S it sees M, since otherwise t and z could use a common missed
  singleton. Then y sees M by exposure as well, too many for
  its four slots. If z is outside S then |C| = 2. Fix a J
  coloring in which z has two choices, by equating two of its
  nonadjacent neighbors. With z fixed either way, y must see
  both colors of C and every choice at t, at least two further
  colors. These four or more colors are independent of the choice
  on z. Thus z cannot be among y's four neighbors. Now y must
  see all five of M by exposure, again impossible.

The original missing pair must therefore be the two high vertices.
They are nonadjacent, so b = 0. Write C = {c}. Both see c,
and every low sees c as well. Indeed c can be exposed in J
allowing both high vertices to follow. For k,l ≤ 8 this is
automatic, and if one has nine neighbors the other has seven,
so the same singleton test as above applies. Each high vertex
could use c's color if it missed c. Also their two neighborhoods
cover J as they cannot share a missed singleton. Now S has just
one missing edge and the drawing observation finishes the exclusion.

## Reproduction

From the checkout with a pinned self-hosted compiler, run

```sh
set -eu
umask 077
w=$(mktemp -d)
src=examples/learn-earth-moon/nineteen-a/main.mkt
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$src" > "$w/check.c"
for mode in normal san; do
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing
    if [ "$mode" = san ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    cc "$@" -DMAKOTO_TEST "$w/check.c" -o "$w/tests"
    "$w/tests"
    cc "$@" "$w/check.c" -o "$w/study"
    "$w/study" > "$w/$mode.txt"
done
cmp "$w/normal.txt" "$w/san.txt"
cmp "$w/normal.txt" examples/learn-earth-moon/nineteen-a/expected.txt
cat "$w/normal.txt"
```

Both builds matched the tables, with order twelve first.
Controls include a seven-vertex complement with both positive and
negative exposure tests, a broken cycle,
positive and negative independent set checks, known exposed vertices
on a five-cycle and synthetic masks for blocked colors and coinciding
partners. This checks the finite step only. It does not establish
the preceding hand reductions, novelty or prize eligibility.

# The side with eight prescribed colors at order nineteen

**Proposed conditional reduction.** Assume the seven [connected
22-edge patterns](SEVEN-WALKS.md) and |A| = 19, the first order
left by the [two-triangulation proof](PENDANTS.md). Take any
nonadjacent pair p,q of the prescribed eight-set S. Every induced
vertex-minimal nine-chromatic J in A − {p,q} has order **11, 12,
16 or 17**. This note excludes 13, 14 and 15. It does not yet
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
occurs on I, avoid it on both vertices. Their two lists after
avoidance still have size at least three, giving at least three
unordered pairs. At most two pairs are forbidden by the other
lists on I. With no singleton, either both lists on U − I have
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
any particular drawing of J. The remaining orders need separate
arguments.

## Reproduction

From the checkout with a pinned self-hosted compiler, run

```sh
set -eu
umask 077
w=$(mktemp -d)
src=examples/learn-earth-moon/nineteen-a/main.mkt
"${MAKOTO_SEED:-target/selfhost/makoto-seed}" < "$src" > "$w/check.c"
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
cat "$w/normal.txt"
```

Both builds matched the table. Controls include a broken cycle,
positive and negative independent set checks, known exposed vertices
on a five-cycle and synthetic masks for blocked colors and coinciding
partners. This checks the finite step only. It does not establish
the preceding hand reductions, novelty or prize eligibility.

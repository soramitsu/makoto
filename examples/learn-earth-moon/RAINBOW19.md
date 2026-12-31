# A triangle-free deletion on the side with eight prescribed colors

**Proposed conditional reduction.** In the
[seven connected patterns](SEVEN-WALKS.md), suppose A has order
nineteen. Let S be either of the two prescribed eight-sets. Take p
in S with at least one nonneighbor in S. Suppose the complement D
of A − p is triangle-free. Then **every missing edge of S meets p**.
There are at least four nonneighbors of p outside S. The degree of
p in A is between eight and twelve. At degree eight there is exactly
one missing edge in S. The two prescribed sets coincide at degrees
eight and twelve. At degrees nine through eleven any difference
must replace p alone, and all independent triples of A share
the same two vertices in that case. A [further edge count](UNEQUAL19.md)
then forces exactly one missing edge in each set.

These restrictions concern one possible kind of deletion. They
do not exclude A at order nineteen or prove any order bound on a
graph without these cuts. Both the hand reductions and the finite
argument need independent review. The [critical deletion study](NINETEEN-A.md)
asks a different question after deleting two vertices.

## Coloring by pairs

Use d = deg_A(p), X = N_A(p), Y = V(D) − X, and Q = S ∩ Y.
Write k = |Q| > 0. By the [degree and coloring assumptions](SEVEN-WALKS.md#internal-chromatic-numbers-and-degrees),
A has 97 edges and a proper nine-coloring. Every such coloring
gives eight different colors on S and the same palette on the other
prescribed set W. We have d ≥ 7 and

```text
E = |E(D)| = 153 − (97−d) = 56+d,      |Y| = 18−d = 74−E.
```

There is no independent nine in D and no independent eight in D[X],
since either gives a nine-clique in A, in the second case using p.
In particular all degrees in D are at most eight by triangle-freeness.
**Every D edge extends to a perfect matching.** This is the
[Tutte argument](RUNS19.md#matchings), including the
[slightly lower edge threshold](MORE-TRIPLES.md#simultaneous-chords).
It suffices to have E ≥ 62. Our E is at least 63.

Every nine-coloring of A restricts to nine pairs on the eighteen
vertices of D. The pairs give a perfect matching, with at least
one pair inside Y to share p's color. Conversely every perfect
matching with a Y pair gives a coloring of A, with any one such
pair chosen for p. This gives three consequences.

* D[Y] has an edge and **every member of Q is isolated in D[Y]**.
  Otherwise extend an edge at that member and give p the same color.
* No perfect matching with a Y pair contains a D edge between
  members of S − p.
* The independent triples of A are precisely p together with the
  ends of any D[Y] edge. They all survive deletion of **any**
  q in S − p, as the other two vertices are outside S. In
  particular the complement of A − q cannot also be triangle-free.

## Degrees seven and eight

At d ≤ 8, every perfect matching already contains a Y pair by
counting vertices. Therefore S − p is independent in D. Write
t = |N_D(Q)| for the size of the union of D neighborhoods of Q.
All these neighbors are in X − S. Let U be the graph after removing
Q and its neighbors from D. Then

```text
t ≤ d−7+k,       α(U) ≤ 8−k,
56+d ≤ 8t + (8−k)(18−k−t)/2.
```

Indeed any independent set in U can be enlarged by adding Q. Each
neighborhood in U is independent, giving the degree bound 8−k
there. Count the edges incident to the t vertices by the degree
bound eight. The right side is increasing in t.

At d = 7, using t ≤ k gives 63 ≤ 72−9k+k², impossible for
2 ≤ k ≤ 7. At k = 1 we would have a vertex of degree at most one
in D, also impossible by the [matching lemma](RUNS19.md#matchings).

At d = 8 we have 64 ≤ 76−8.5k+k², impossible for 2 ≤ k ≤ 6.
At k = 7, U has at least three vertices with no independent two,
contrary to triangle-freeness. Thus k = 1 and t = 2 by minimum
degree. For the unique q in Q we have deg_A(q) = 15. The two
endpoints p,q see complementary sets of sizes two and nine among
the eleven vertices outside S.

Here **W = S**. There is an edge in D[X] since |X| = 8. Extend
it to a perfect matching, which must now use at least two Y pairs.
We may change p's color while fixing all others. Hence p belongs
to W as well. In every perfect matching the endpoints of a pair
must represent S − p and W − p equally, since p has the same
color in both sets and the other seven colors agree. Each member
of S − W must pair with a member of W − S, and conversely.
As every D edge can be used, no edge leaves the symmetric difference.
But D is connected. Its minimum degree is at least two, so a
disconnection would split the vertices into two groups of order
at least three with at most ⌊15²/4⌋+⌊3²/4⌋ = 58 edges together
by Mantel's bound. The symmetric difference has size at most
fourteen, so it must be empty.

## Higher degrees

We now have E ≥ 65. The [standalone Makoto program](rainbow19/main.mkt)
uses the [eighteen-vertex generator](RUNS19.md#exhaustive-list-of-complements)
with the same edge threshold. It regenerates the graphs, using no
saved output of another study.

Some vertex has degree eight by averaging. Its neighborhood I is
independent. The other nine vertices induce H, with independence
number at most seven since we can add the chosen vertex. The
degree sum on H bounds E by 80−|E(H)|. The program orders H by
the preceding adjacency patterns and tries all independent sets
of H for the neighbors of each member of I, sorting these eight
rows. An independent set of s vertices in H must meet at least s
rows to exclude an independent nine together with members of I.
This condition and the independence bound on H are sufficient as
well. Counts are representations, allowing equivalent labelings.

### Testing a missing edge not incident to p

Suppose f = ij is an edge of D on S − p. Mark each D edge as f
in turn. At d = 9, X and Y have equal size. A perfect matching
containing an edge inside X has an edge inside Y, so f cannot lie
inside X.
It cannot lie inside Y either by isolation of Q. Here try both
orientations, taking i in Y, and exclude all neighbors of i from
Y. At larger d we use one orientation with neither endpoint
required in Y.

For each f the program makes a graph of edges forbidden within Y.
An edge is forbidden if it touches i or j, or if it can occur with
f in a perfect matching. In the first case this follows from
isolation of Q. In the second the matching would extend to A and
give i,j the same color. For disjoint edges, delete the four
endpoints and test the rest for a perfect matching by trying each
partner of the least remaining vertex. Cache entries are reused
only if the full remaining vertex set agrees. In the d = 9 branch
only edges among possible members of Y need to be processed.

If no D edge remains available, skip f. Otherwise `sets_y` chooses
an independent set of 74−E vertices in the forbidden-edge graph.
The recursion takes candidates in increasing order, excluding
forbidden neighbors at each step. Retain only sets containing
a D edge and a D[Y] isolate, with no independent eight in D[X].
Call this a placement.

We still need **five further members** of S − p. They must lie
outside {i,j} and cannot meet any D[Y] edge. For each remaining
candidate r, test the edges ir,jr that exist in D. If either
extends to a perfect matching using any D[Y] edge, discard r.
Each tested edge is disjoint from the Y pair when
it exists. Again the test pairs up the remaining fourteen
vertices. Counting all candidates still available is an upper
bound even if they cannot be used simultaneously.

| E | Generated | Marked edges with an available edge | Placements | Maximum further candidates | Survivors |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 65 | 25,718 | 479,608 | 64 | 2 | 0 |
| 66 | 2,660 | 56,333 | 177 | 2 | 0 |
| 67 | 198 | 4,376 | 102 | 2 | 0 |
| 68 | 9 | 216 | 0 | — | 0 |
| 69 | 0 | 0 | 0 | — | 0 |

The marked count distinguishes orientations at E = 65 and counts
unordered edges for E > 65. The program also checks that no
larger E occurs. The zero in
the maximum column of the text output is a placeholder for an
empty set. Thus **S − p is independent in D**, which gives the
claimed star of missing edges in A.

### Counting possible leaves

With f excluded, the program makes a second pass over each
generated D. It considers every nonempty independent set Q of
size k ≤ 7 as a candidate for the leaves. Put N = N_D(Q) and
t = |N| again. These vertices must belong to X − S, so
t ≤ d−7+k. Since there is an edge of D[Y] avoiding Q, we also
have d+k ≤ 16, giving t ≤ 9. The search may stop growing Q once
t exceeds nine since the neighborhood cannot shrink.

Take the pool outside Q ∪ N. Try every subset R of this pool of
size 18−d−k as Y − Q. Require a D edge in R and no independent
eight in the remaining X. To fill the other 7−k places of S − p
it suffices at this stage that the pool outside R have an
independent set of that size. All those vertices already avoid
Q and belong to X. A triple (d,k,t) need only be recorded once.

| d | k | Possible t in this test |
| ---: | ---: | --- |
| 8 | 1 | 2 by hand |
| 9 | 1 | 2, 3 |
| 9 | 2 | 4 |
| 9 | 3 | 5 |
| 9 | 5 | 7 |
| 10 | 1 | 2, 3, 4 |
| 10 | 2 | 4, 5 |
| 10 | 3 | 6 |
| 10 | 4 | 7 |
| 11 | 1 | 3, 4, 5 |
| 11 | 2 | 4, 5, 6 |
| 11 | 3 | 7 |
| 12 | 1 | 4, 5, 6 |
| 12 | 2 | 4, 5, 6, 7 |

In particular d+k ≤ 14 and |Y − S| ≥ 4. These are candidate
parameters only. The search neither draws the layers nor places
the marked walks or the second prescribed set.

## Further necessary conditions

At least one leaf q has no path in either layer from p to q with
interior in A − S. Otherwise contract each component of A − S
touching p onto p in its layer. This completes the clique on S
while preserving its contacts with B. Contracting the connected
B in both layers would give a biplanar nine-clique, as in the
[split argument](PENDANTS.md#the-split-in-each-layer).

## How the two prescribed sets can differ

For a fixed D,Y call a perfect matching usable if it contains
a Y pair. Make a graph D⁰ on all eighteen vertices, retaining
each edge with at least one endpoint in X that occurs in some
usable matching.
For a vertex v of D put

```text
b(v) = 1 if v belongs to W − S,
      −1 if v belongs to S − W,
       0 otherwise.
```

On each edge uv of D⁰ we have **b(u)+b(v) = 0**. Use a matching
containing that edge and give p the color of a Y pair. The color
on u,v occurs only there. It must occur equally often on both
prescribed sets, since their palettes agree and neither has a
repeated color. In particular a component with any change must
change at every one of its vertices. Even allowing disjoint
eight-sets would permit changes at only sixteen vertices.

### Checking the components

At d ≥ 9 the program tries an isolate of D[Y] and chooses the
remaining members of Y among its nonneighbors. Vertices with the
same open neighborhood can be permuted without changing the graph,
so the fixed isolate is taken first in its group and the selected
vertices form an initial segment of each group. Different choices
of the fixed isolate may still count the same Y. Retain cases
where D[Y] has an edge, X has no independent eight, and an
independent seven for S − p is possible. The last test chooses
any isolate of D[Y] as a member, then looks for six independent
nonneighbors outside all endpoints of D[Y] edges. This need not
use the isolate first chosen to generate Y.

For an edge uv outside D[Y], try each Y pair avoiding u,v
and test the remaining fourteen vertices for a perfect matching.
The procedure `components` joins the current components of u
and v on success. Already connected vertices need no such test.
Across the eligible placements the result is always one component
of order eighteen, or one of order seventeen and a singleton z.

Thus if **W differs from S**, only the singleton z can change
among the vertices of D. Since S and W have equal size and p
belongs to S, necessarily W = (S − p) ∪ {z}. In any coloring
the two vertices p and z have the same color by palette equality
on the seven shared vertices. Every D[Y] edge can be used as the
pair sharing p's color, so **all these edges contain z**.

The code tests whether z touches every other endpoint of an
edge in D[Y]. This suffices for the star condition since a pair
of neighbors of z cannot be adjacent in a triangle-free graph.

The last screen asks whether such a replacement can avoid a
clique on W. There must be a D neighbor of z in S − p because
that seven is independent in D. Choose an isolate in Q and this
neighbor, which must lie in X. Require the two to be nonadjacent
in D and find five independent common nonneighbors outside
the chosen pair and the endpoints of D[Y] edges. The screen
counts a placement once if any such choices work.

| d | Eligible | Disconnected | Other than 17 and 1 among disconnected | Replacement possible in test | With six common nonneighbors |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 150,188 | 107,890 | 0 | 3,668 | 2,738 |
| 10 | 27,842 | 24,697 | 0 | 1,014 | 560 |
| 11 | 1,647 | 1,577 | 0 | 56 | 0 |
| 12 | 32 | 32 | 0 | 0 | 0 |

All surviving replacements have **five or six common nonneighbors**
of p,z in A, precisely the neighbors of z inside D[Y]. The program
also checks 9 ≤ deg_A(z) = 17−deg_D(z) ≤ 11. All independent
triples are p,z together with one of those common nonneighbors.
Thus the complement of A − z is triangle-free as well. Applying
the same result to z in W shows that six common nonneighbors
require both endpoint degrees to be at most ten. The test leaves
open whether any of these replacements is possible in the
actual two layers.

## Reproduction

From the repository root, with a self-hosted Makoto seed and
a system C11 compiler, run

```sh
set -eu
umask 077
d=$(mktemp -d)
p=examples/learn-earth-moon/rainbow19
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$p/main.mkt" > "$d/study.c"
for mode in normal sanitized; do
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing
    if [ "$mode" = sanitized ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    cc "$@" -DMAKOTO_TEST "$d/study.c" -o "$d/tests"
    "$d/tests"
    cc "$@" "$d/study.c" -o "$d/study"
    "$d/study" > "$d/$mode.txt"
    cmp "$d/$mode.txt" "$p/expected.txt"
done
```

Both builds matched the [reference output](rainbow19/expected.txt).
Controls test incompatible and compatible pairs on a six-cycle,
a synthetic placement that passes after eliminating an independent
eight, and the five-cycle with part sizes 6,4,2,2,4. This last
graph has 68 edges and allows stars with one and two leaves in
the parameter test. It tests a singleton component and the failure
of the replacement test. An eighteen-cycle checks two path components
and the effect of restricting the usable matchings. A separate
exploratory check of the leaf counts chose the independent seven first, then tried its subsets
as Q. The program here uses only the Q-first search. The checks
do not certify the hand proof or the generator's completeness.

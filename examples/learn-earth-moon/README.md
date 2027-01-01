# Makoto Learn and the Earth–Moon problem

**The best local graph needs nine colors.** [The saved graph](best.json) has 28 vertices
and two disjoint 78-edge triangulations. It falls below the 10-color
threshold in [Epoch AI’s Earth–Moon problem](https://epoch.ai/frontiermath/open-problems/earth-moon)
and [the rStation prize](https://rstation.ai/problems/earth_moon).
The JSON uses Epoch AI’s field names for local inspection.

**A restriction on a smallest counterexample.** The [cut argument](CUT.md)
would force every partition into sides of order at least two to have
one side of order n with at most 6n − 17 edges. If the graph has
6|V| − 12 − δ edges, every cut with at least three vertices on each
side would have at least 17 − δ edges. This leaves open the existence
of graphs without the excluded cuts. When each side is connected in both
layers, the [stronger proposed bound](CONNECTED.md) says that if one
side has at least 6n − 16 edges, the other has at most 6m − 18.
It uses the [seven-position argument](HEPTAGON.md) and the
[reverse direction](REVERSE.md). At [22 cross edges](TWENTYTWO.md)
with both deficits five, seven local patterns survive the octagon
check. Starting from the [seven walks](SEVEN-WALKS.md), the
[larger order bounds](ORDERS.md) and [exclusion on B](RUNS18.md)
give proposed minima of 18 on A and 19 on B. The [two triangulations
argument](PENDANTS.md) would exclude 18 on A as well, for at least
**38 vertices overall** in these seven patterns.

On A the [critical deletion argument](EIGHT18.md) and
[two further exclusions](TWO-ORDERS.md) leave an eleven-vertex core.
[Counting the seven outside vertices](SEVEN-OUTSIDE.md) and
[the one-high case](ONE-HIGH.md) reduce the missing edges to a star.
The new drawing argument gives two contradictions, one using
[a forbidden subgraph](bipyramid/README.md) and one recovering
the missing edges in different layers. Both proofs use the
twelve-vertex triangulations before removing their interiors.
They allow repeated vertices on subsequent face walks.

Separately, the [eleven-vertex core](bipyramid/README.md#a-sharp-bound-on-neighbors-of-the-eleven-vertex-core)
allows **at most nine** core neighbors per outside vertex and this
is attained. For vertices with at least seven core neighbors the
[degree and adjacency classification](bipyramid/CAPACITY.md) has
six extremal constructions. These local results need no cut assumption.
At order 19 the [side A reduction](NINETEEN-A.md) leaves critical
subgraphs of orders 11,16 and 17 after deleting a prescribed nonedge.
Under the seven cut hypotheses, A must have [at least four
independent triples](FOUR-A.md), two sharing a pair. At least
one triple [survives deletion of any one vertex](ALL19.md).
The proof starts at a [prescribed missing edge](RAINBOW19.md),
excludes [unequal sets](PAIRS19.md) and [six remaining forms](EQUAL19.md),
then applies a [separate enumeration](all19/expected.txt) to
arbitrary deletions. If every two triples meet, there must be
[at least six](WINGS.md) without an independent four and
[at least sixteen](MATCH-FIFTEEN.md) with one. The [four-clique
argument](FOUR-K.md) and [bipartite check](four-k/main.mkt) first
give fifteen. The [equality reduction](FIFTEEN-A.md) leads to two
exclusions, one by hand and one by [enumeration](CYCLE15.md).
The [draft for sixteen](SIXTEEN-NOTES.md) takes the next step.
These proposed deductions need outside review.
On side B, removal of any absent required vertex would have to
leave [at least four independent triples](FOUR-TRIPLES.md), with
[two sharing a pair](MORE-TRIPLES.md). This uses the [zero-triple enumeration](RUNS19.md)
and [one-triple argument](ONE-TRIPLE.md). The 38-vertex case remains open.

**Disconnected layers.** For sides of order at least three with
deficits five and at most four, [both sides splitting](BOTH.md)
and the [lower-deficit side alone splitting](SPLIT-FOUR.md) are
excluded by the proposed arguments. On the [side of deficit five](ONE.md) the
[isolate argument](ISOLATE.md) leaves only a separate edge.
Two [Makoto enumerations](separate/main.mkt) agree on seven
load patterns. The [rainbow set argument](SEPARATE.md) reduces these
to four, with 21 cross edges counting copies, both sides requiring
nine colors. The proposed bounds are [at least 19 vertices
on the split side](MIDDLE18.md) and [at least 19 on the other](TRIANGLE18.md),
for at least **38 overall**. After [excluding order 17 on A](SPLIT-A.md),
the [deletion argument](SPLIT18.md) at order 18 leaves critical
cores of order 15 or 16, the latter with exactly 75 edges. An
[edge addition and identification](EQUALITY18.md) excludes the
sixteen-vertex case. The [final argument](MIDDLE18.md) treats the
remaining core and includes a [matching check](middle18/main.mkt).
On B, after
[excluding order 17](RAINBOW17.md),
the [order-18 reduction](RAINBOW18.md) gives critical graphs on
sixteen vertices. Their complements must be triangle-free. Applying
that restriction to both halves of B leaves room for at most 55
complement edges, while B requires 61.
The [order-sixteen cases](FIFTEEN.md#excluding-order-sixteen) use [one](TRIANGLES1.md),
[two](TRIANGLES2.md) or [three](TRIANGLES3.md) disjoint triangles
in a complement graph. The checks use the [14-vertex lemma](FOURTEEN.md)
and enumerate [color pairings](fifteen/main.mkt) and
[critical graph labelings](split-a/main.mkt).
These conditional arguments have received internal review only.
Neither lower bound applies to arbitrary cuts.

**Two nine-critical subgraphs.** A [second hand proof](GENERAL.md)
uses no minimality assumption on the whole graph. If each induced
side needs nine colors, drops to eight on deleting any vertex and has
at least 6n − 16 edges on its n vertices, the biplanar union needs
exactly nine colors. This includes all such critical sides of order
at most twelve. It extends the [independence-number-two proof](STRUCTURE.md).
See [four checked cases](BEYOND.md) and the [separate matching
check](matching/README.md). Both arguments are private and have
received internal review only.

**Prescribed colors can fail on a smaller graph.** In a separate
[23-vertex example](host/README.md), a particular coloring on 13
vertices cannot extend over the last ten. A different coloring succeeds.
The [ten-vertex analysis](TEN.md) gives the proposed criterion, prior
work, proof dependencies and reproduction commands. It also explains
why the original core in start 32 avoids this obstruction.

**How far a dense host can be extended.** The new private arguments
give the following proposed limits on the order of each exterior
component. A host is an induced subgraph on p ≥ 4 vertices. The face
condition refers to the drawings inherited from the entire graph.

| Host edges | Face condition | Extension through |
| --- | --- | ---: |
| ≥ 6p − 14 | No alternating four corners in cyclic order | [9 vertices](NINE.md) |
| ≥ 6p − 13 | No alternating quadrangle | [11 vertices](SLACK.md) |
| 6p − 12 | Both layers triangulate automatically | [12 vertices](TWELVE.md) |

The first note also treats ten vertices with one edge of slack.
The last two results constrain the possible shape of a smallest
counterexample. No theorem here requires an arbitrary graph to
contain a host of the stated density. The proofs have had local
review only. [The earlier eleven-vertex argument](ELEVEN.md) also
supplies the triangle case used in the twelve-vertex proof.

Vertices 0–5 form a clique and see every vertex of the cycle
6–7–8–9–10–6. The clique requires six colors and the odd cycle requires
three further colors. This is [Sulanke’s construction, illustrated by David
Eppstein](https://www-dev.ics.uci.edu/~eppstein/pubs/Epp-GD-23-slides#page=4).
The saved coloring gives the matching upper bound for all 28 vertices.

### A second nine-color witness

[Seed 2921](seed-2921.json) contains no copy of that construction, even
after relabeling. A lower bound follows from just 12 of its vertices.
Suppose there were an eight-coloring. Vertices 0–5 form a clique.
Every vertex of the path 7–6–10–9 sees the entire clique, so those four
vertices must alternate between the remaining two colors. Vertex 8 sees
7 and 9, and vertex 23 sees 10 and 9. Each therefore sees both extra
colors. Both also see vertices 0, 1, 2, 4 and 5, leaving only the color
of vertex 3. The edge 8–23 rules that out. The saved nine-coloring and a
test of every edge in this argument check the bounds. We make no claim
of novelty.

### Can the second witness be extended to ten colors?

The [lift search](src/lift.mkt) fixes the twelve vertices above and
varies how the other sixteen vertices on the second sphere are identified
with those on the first. It covers every permutation within three swaps.
For each identification it also permits any compatible set of simultaneous
diagonal flips in each of the two original embeddings. A flip may not
remove an edge between two fixed vertices. Within a sphere two flips may
neither use the same triangular face nor insert the same diagonal.
These restrictions let each selected flip take place inside its original
pair of faces. As before, shared edges are assigned to the first layer.

**All 24,051,272,249,197,256,700 parameter choices require exactly nine
colors.** Different choices can yield the same graph. The result covers
these two embeddings, up to three swaps and one simultaneous round.
Later flips using newly created faces fall outside this count.

- The twelve fixed vertices still require nine colors. For the upper
  bound, include every possible replacement edge while retaining every
  original edge. A proper coloring of this larger graph works for every
  allowable choice, even when the larger graph itself is nonplanar.
  This check succeeded immediately for 225,060 identifications.
- The other 41 larger graphs needed more than nine colors. The search
  split each family on whether a flip is selected. Selecting it removes
  its old diagonal and forbids conflicting flips. Each branch retains
  all edges that could still occur. The 3,273 recursive calls used
  bounded searches only to find and check positive colorings of such
  larger graphs. A failed shortcut leaves the branch open for subdivision.
  A fully specified graph uses the unlimited solver.
- There were 1, 120, 6,580 and 218,400 permutations at swap distances
  zero through three. In increasing order, each outside vertex either
  stays put or swaps with an earlier vertex. The last swap can be read
  back from the position of the last label, giving uniqueness. Each
  swap joins two cycles, so the number of swaps is minimal.
- Earth has 39 eligible flips and Moon has 41. Counting independent
  sets in their respective conflict graphs by including or excluding
  one flip gives 6,185,535 and 17,273,620 compatible subsets. Multiply
  these counts by 225,101 identifications. Tests compare the counts
  on the first ten flips of each layer against all 1,024 direct replays
  and check a permutation where the initial larger graph fails.

### Searching without a prescribed subgraph

The [degree-constrained walk](src/critical.mkt) starts with two full
28-vertex bipyramids. Random diagonal flips reward distinct edges and
degree up to nine. No smaller construction is planted. A vertex-critical
ten-color graph must have minimum degree at least nine, since a vertex
of smaller degree could take an unused color after coloring the rest.
We also require both triangulations to be edge-disjoint, so all 156
edges are present. Minimum degree alone does not prove criticality.

Each policy visits its starting graph and 255 successive legal flips,
maintaining both constraints. The new diagonal is protected for eight
moves unless that leaves no legal move. Ties use seeded random draws.
All policies use the same 128 starting pairs across four batches.
There were no rejected starts or stalled walks. These are visits,
including repeats. This comparison is separate from Learn’s pool study.

| Move preference | Visits | Exact 8 | Exact 9 | At least 10 |
| --- | ---: | ---: | ---: | ---: |
| Uniform legal flip | 32,768 | 0 | 0 | 0 |
| Net triangle gain | 32,768 | 3,952 | 0 | 0 |
| Break recent colorings, then triangles | 32,768 | 1,355 | 0 | 0 |
| Net four-clique gain, then triangles | 32,768 | 10,275 | 12 | 0 |
| Four-cliques, recent colorings, then triangles | 32,768 | 11,937 | 0 | 0 |

The history score counts how many of the last 64 exact colorings would
be invalid after the move, accounting for conflicts repaired by the
deleted edge. Tests compare the predicted score and four-clique gain
with direct recounts. A [second checker](src/verify.mkt) reads the two
face tables and enumerates partitions in a fixed vertex order. It
confirmed all twelve nine-color visits and the best graph of each run.

One nine-color visit from start 31 contained Sulanke’s construction.
The other eleven came from start 32 and contained no such subgraph.
At step 205 of the four-clique walk from 32, deleting redundant vertices
leaves a 13-vertex critical subgraph. Vertices 5, 7, 10 and 18 form a
clique joined to all of 3, 9, 12, 13, 16, 19, 21, 22 and 25. Each of
the 84 triples in that nine-vertex set contains an edge, as checked in
the test. It therefore needs at least five colors besides the clique’s
four. The [full graph and nine-coloring](critical-32.json) reproduce
with `--graph --critical 32`. The seed namespace is local to this walk.

### A ten-color control that fails the planar-layer test

Replace the vertices of a five-cycle by cliques of sizes 4, 4, 4, 4 and 3,
joining consecutive cliques completely. An independent set has at most
two vertices, so nine colors cannot cover all 19 vertices. The
[control test](src/color.mkt) checks an exact chromatic number of ten
and finds a proper nine-coloring after each of the 99 single-edge
deletions. Deleting more edges preserves such a coloring.

The 99 edges fit the ordinary two-layer bound of 102. Removing the edges
within each clique leaves a triangle-free subgraph with
16 + 16 + 16 + 12 + 12 = 72 edges. Restricting each planar layer to that
subgraph allows at most 2 × 19 − 4 = 34 edges by Euler's formula.
The combined limit of 68 rules out every decomposition. This argument
and the general five-cycle result appear in Arjun Trivedi,
[Biplanar clique blow-ups of C5 are 9-colourable](https://zenodo.org/records/22074335),
Zenodo, 5 August 2026, DOI 10.5281/zenodo.22074335.

Even without the cycle structure, no biplanar graph on 19 vertices has
independence number at most two. Stefan Szeider proves that every such
biplanar graph is nine-colorable, and nine classes of size at most two
cover at most 18 vertices. See [Biplanar graphs with independence
number two are 9-colorable](https://arxiv.org/abs/2609.28102v1),
arXiv:2609.28102v1 [math.CO], 23 September 2026, DOI
10.48550/arXiv.2609.28102. We rely on that paper for the general
exclusion. The local test checks the specific cycle example.

### Extending the 13-vertex core from start 32

The four clique vertices in the core each use a
separate color. Its remaining nine vertices must use five classes of
size at most two, hence four pairs and a singleton. The [witness
generator](src/critical.mkt) enumerates four-element subsets of the 13
nonedges and finds exactly 19 choices of
four disjoint pairs. These are all nine-color partitions of the core up
to color names. A candidate would need to block extensions of **all 19**
partitions to the other vertices.

**All 19 partitions extend at every visited graph.** The [attachment
search](src/attachments.mkt) checks every successive diagonal flip walk
of length one through six from the saved pair, preserving the induced
core on each sphere, edge-disjoint layers, minimum degree nine and the
independent set {0, 2, 7, 27}. There are 3, 22, 156, 1,430, 13,440 and
138,421 walks respectively, including repeated states. Each partition
keeps a full coloring until a new diagonal joins equal colors. The
478,049 resulting searches on the 15 exterior vertices use all nine
preassigned colors with no cutoff.

**With Earth fixed, seven partitions extend for every length of
core-preserving Moon walk.** In the original Moon layer, take each
connected component outside the core. Allow every possible edge within
it and every edge from it to the union of its Moon neighbors in the
core. This larger graph contains every reachable Moon layer. Indeed,
a removed diagonal has an exterior endpoint in one such component.
Both opposite vertices are neighbors of that endpoint, hence lie in
the component or its allowed core neighborhood. The new diagonal
cannot join two core vertices. This argument needs neither the degree
restriction nor the independent set. Together with Earth, the larger
graph has the coloring `3817504177225602673504418843` in vertex order
0–27. A second solver checks each of the 19 extension decisions on this
larger graph using a fixed vertex order. A failure there does not imply
failure in any planar pair.

For arbitrary biplanar extensions, fix any nine-coloring of this
65-edge core. If it fails to extend, take an inclusion-minimal failing
set of s exterior vertices. Write m for its internal edge count and q
for its edges to the core. The two-layer bound gives m + q ≤ 6s + 1.
Each exterior vertex has at least nine neighbors in the combined subgraph,
since otherwise it could be colored last. Summing over exterior
vertices gives 2m + q ≥ 9s. Thus m ≥ 3s − 1, impossible for 1 ≤ s ≤ 6
since m ≤ s(s − 1)/2. This proves extension of any fixed coloring for
up to six exterior vertices. A [list-coloring argument](SEVEN.md)
shows at least one of the 19 partitions extends for seven exterior
vertices. See the [later ten-vertex argument](TEN.md) for a stronger
result using prior work. The unrestricted 15-vertex extension question
remains open.

## Reproduce locally

From the repository root with the pinned self-hosted seed available, run

```sh
work=$(mktemp -d)
sh examples/learn-prizes/build.sh earth-moon "$work/tests" tests
"$work/tests"
sh examples/learn-prizes/build.sh earth-moon "$work/study"
"$work/study"
"$work/study" --graph | cmp - examples/learn-earth-moon/best.json
"$work/study" --replay 2921 | cmp - examples/learn-earth-moon/seed-2921.json
"$work/study" --graph --critical 32 | cmp - examples/learn-earth-moon/critical-32.json
"$work/study" --attachments
"$work/study" --flips
"$work/study" --lift
for first in 0 32 64 96
do
    "$work/study" --critical "$first"
done
for first in 0 256 512 768 1024 1280 1536 1792 2048 2304 2560 2816 3072 3328 3584 3840
do
    "$work/study" --audit "$first"
done
```

Each pool contains 256 candidate pairs starting at the given decimal seed.
The default starts at zero. Each policy evaluates 64 graphs per pool.
Policies can query the same graph. The optional `--audit` pass checks
every candidate after the comparison. The winner is regenerated and
checked again.

| Policy over 16 pools | Exact probes | Exact 9 | Of those, prescribed 50 edges | At least 10 |
| --- | ---: | ---: | ---: | ---: |
| Makoto Learn | 1,024 | 69 | 67 | 0 |
| First rows in seed order | 1,024 | 20 | 19 | 0 |
| Most retained Sulanke edges, ties by seed | 1,024 | 95 | 92 | 0 |
| Full audit | 4,096 | 96 | 92 | 0 |

Ranking solely by the number of retained edges recovered the most nines.
An independent enumeration of six-cliques and five-cycles among their
common neighbors found the construction under other labelings at seeds
2905, 3319 and 3873. Seed 2921 was the sole exception among the 96.

All three policies chose seed 31 in the default pool.
From those embeddings, `--flips` checked every legal
walk of one, two and three diagonal flips (120, 14,326 and 1,703,099
respectively, counting repeated states). Only an added monochromatic
diagonal can invalidate the current coloring. All 320,266 such steps
admitted a new coloring with at most nine colors. The conclusion is
limited to this neighborhood.

Text mode prints each pool hit of ten or more with its seed and exact
number. Use `--replay SEED` for that row’s JSON. To export the checked
winner, prefix the original arguments with `--graph`. In particular,
`--graph --flips FIRST` repeats the walk and exports an improved graph
if one was found. A flip hit’s parent seed alone identifies only its
starting graph.

## How it works

- [The generator](src/maps.mkt) starts each sphere with a bipyramid,
  flips diagonals, inserts vertices into triangular faces and flips
  again. Its score favors new edges, degree up to nine and a variable
  bonus for retaining the known construction. Each final map is checked
  independently for closed oriented faces, one cyclic link per vertex,
  connectedness and Euler characteristic two. Any shared edge is kept
  only in the first layer.
- [The study](src/main.mkt) gives [Learn’s pool solver](../../toolchain/learn/pool.mkt)
  four features. They count retained Sulanke edges, degree shortfall
  below nine, edges and triangles. Each exact measurement updates the
  nearest-neighbor ranking. The objective favors higher chromatic number,
  then more vertices remaining after peeling degrees below nine, then
  more edges. The generator and features deliberately favor the control,
  so this comparison measures recovery of known examples.
- [The exact checker](src/color.mkt) tries increasing palette sizes. It branches
  on every available used color and one representative unused color,
  choosing vertices by saturation. There is no time or node cutoff.
  Tests compare all 1,024 labeled five-vertex graphs with direct enumeration,
  exercise a ten-clique as a coloring-only control, and reject malformed
  maps, invalid adjacency and conflicting colors.

# Monochromatic 5-sets in circulant graphs

This study counts 5-cliques and independent 5-sets in two-colourings of
the complete graph on n vertices. A 43-vertex graph with neither would
raise the lower bound for R(5,5). None was found here. The lowest count
found on 43 vertices is 2. The [conclusion](#conclusion) sums up the study.

## Method

A circulant graph on Z_n is a set of difference classes {i, n-i}, stored
as a mask of floor(n/2) bits. The [transform](src/circulant.mkt) records
the classes used by every 5-subset containing 0, then sums over subsets
of the mask. If h(S) such 5-subsets use only classes in S, the graph has
n*h(S)/5 cliques, also when 5 divides n. Adding the value for the
complement gives the exact count for every circulant on n vertices.

The [reference](src/direct.mkt) receives an adjacency matrix and tests
all ten pairs of each of the C(n,5) subsets. It shares no code with the
transform. The two agree on every mask for n from 5 to 16, on each
minimizing orbit below and on eight arbitrary masks for each n.

## Exhaustive results for circulants

Orbits are taken under units of Z_n and exchange of the two colours.

| n | Circulants | Least count | Attained by | Orbits | Count zero |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 37 | 262,144 | 0 | 110 | 5 | 110 |
| 41 | 1,048,576 | 0 | 20 | 1 | 20 |
| 42 | 2,097,152 | 126 | 18 | 2 | 0 |
| 43 | 2,097,152 | 43 | 42 | 1 | 0 |
| 44 | 4,194,304 | 176 | 90 | 5 | 0 |
| 45 | 4,194,304 | 270 | 12 | 1 | 0 |

The representative printed for n = 43 has red classes
1 4 5 6 7 8 9 12 14 17.

## Learned proposals

The [pool learner](../../toolchain/learn/pool.mkt) and the controls each
get 64 queries from the same 256 distinct canonical masks. The learner
sees the class bits and the counts it has queried. One run uses the raw
count and the other a base-2 logarithmic scale. The random control is an
independent shuffle. The balanced control takes masks with nearly equal
numbers of red and blue classes first, using the same shuffle. Entries
are wins, ties and losses against random over 16 pools.

| n | Learner, raw | Learner, log | Balanced first |
| ---: | ---: | ---: | ---: |
| 41 | 7, 3, 6 | 7, 3, 6 | 7, 9, 0 |
| 42 | 3, 5, 8 | 3, 9, 4 | 10, 6, 0 |
| 43 | 7, 5, 4 | 7, 4, 5 | 10, 6, 0 |

The learner shows no consistent advantage over random order. Sorting by
balance did better in this sample and needs no learning.

## Edge flips from the best circulant

A [tabu search](src/flip.mkt) flips single edges of the best 43-vertex
circulant. It is a sampled search with four seeds and 1,000 steps each.
Every run went from 43 monochromatic 5-sets to 2, both independent sets.
In each final graph some vertex lies in both. Deleting it leaves a
42-vertex graph with no clique or independent set of size 5. The direct
enumeration confirms both counts.

## Exact reattachment

Run `target/learn-prizes/ramsey-study --attach` to reproduce the four
tabu searches and try every assignment of colours to the edges at any
one vertex. **The minimum remains two in all four graphs.** This allows
changing all 42 incident edges together. Edges between other vertices
stay fixed.

| Monochromatic 5-sets after deletion | Deletions across four runs | Assignments adding zero | Assignments adding one |
| ---: | ---: | ---: | ---: |
| 0 | 16 | 0 | 0 |
| 1 | 8 | 0 | 1 per deletion |
| 2 | 148 | Already at least two | Already at least two |

For the first two groups, the [search](src/attach.mkt) accounts for
all 2⁴² assignments per deletion. Adding a vertex creates one red
5-clique for every red 4-clique among its red neighbours. Blue works
the same way. The search tracks which pending choices complete one
or more such sets and which complete at least two. It branches on
forced choices first and counts the whole discarded subtree when
the new sets alone would exceed one. The reported minimum includes
the 5-sets retained after deletion. Each witness encodes the red
neighbours after closing the gap left by the deleted vertex.

A second enumeration lists all monochromatic 4-sets by testing their
six edges, assigns the new edges in vertex order and charges each
4-set once at its largest index. Both counts agree for every deletion
searched. Direct enumeration checks each witness and supplies the
reference counts for all assignments on small test graphs. The rows
count labelled deletions, which may give isomorphic graphs.

## Exact reattachment of two vertices

Run `target/learn-prizes/ramsey-study --pairs` to choose any two
vertices of a tabu result and recolour all 83 edges that touch them,
including the edge between them. **No choice gives zero or one
monochromatic 5-set, so the minimum stays at two.** All 903 pairs were
decided for each of the four graphs, with no search cut short.

| 5-sets left among the other 41 vertices | Pairs per graph | Neighbourhoods adding zero | Neighbourhoods adding one |
| ---: | ---: | ---: | ---: |
| 0 | 163 | 224 | 164 |
| 1 | 74 | 108 | 130 |
| 2 | 666 | Already at least two | Already at least two |

**The four tabu results are one graph.** Runs 1, 2 and 3 are run 0 with
14, 16 and 3 added to every vertex number modulo 43. The search prints
the renaming after checking it on every edge. The four runs therefore
repeat the same result and are not four independent samples. This also
applies to the single-vertex table above.

Call the two vertices u and v. A 5-set that uses only one of them
depends only on that vertex's edges to the other 41. The
[search](src/pairs.mkt) lists every such neighbourhood that adds at
most one 5-set, by the same branching as above, and the list serves both
vertices. A total of zero or one needs two entries from the lists, with
at least one that adds nothing. The search tries every such combination
with both colours of uv. It then adds the 5-sets that contain both
vertices, which are the red or blue triangles in the common
neighbourhood of that colour. The table counts list entries summed over
the pairs. No list had more than six entries adding zero or seven
adding one.

The checks for each of the 237 pairs searched are

- the 2⁴¹ neighbourhoods are all accounted for, and the second
  enumeration described above gives the same two list lengths
- the graph's own two neighbourhoods are in the lists exactly when
  direct counting says they should be
- for each entry adding zero, the one-vertex solver on the resulting 42
  vertices finds the same number of ways to add the other vertex. This
  was 332 comparisons per graph.

As a positive control, each run deletes two vertices from a 42-vertex
graph with no monochromatic 5-set and searches their 81 edges. It
finds such a graph again and confirms it by direct enumeration. A total
below two would also be recounted directly and printed as `WITNESS` with
all its rows. The tests compare the search with every assignment on
graphs of up to six fixed vertices.

Each branching search stops after 4,000,000 nodes. Any neighbourhoods
left undecided would be missing from `covered`, and the pair would not
count as `complete`. The largest search used 50,630 nodes. The
[recorded output](pairs.csv) joins four separate runs and keeps their
common header once. In it
`add_zero` and `add_one` count assignments by the 5-sets they add to
those already left, so `add_one` on a row with `retained` 1 means a
total of two. Use `--pairs 0` to `--pairs 3` for a single graph. Each
takes about 18 seconds of CPU.

## Search from different graphs

Run `target/learn-prizes/ramsey-study --diverse` to search from graphs
that are not renamings of one another. **It found no 43-vertex graph
with fewer than two monochromatic 5-sets.** It examined 280 different
42-vertex graphs and found one further 43-vertex graph with two.

If a 43-vertex graph has at most one monochromatic 5-set, deleting some
vertex leaves a 42-vertex graph with none. The [search](src/diverse.mkt)
collects such 42-vertex graphs. It starts from the four inside the
earlier 43-vertex graph, deletes each vertex in turn and adds one back in
every way that keeps the count at zero. It repeats this for each new
graph until no more appear.

Graphs that differ only by vertex names or by exchanging the colours
count as one. Each graph gets a number that neither change affects, so
different numbers prove that two graphs are different. An exact search
for a renaming decides any equal numbers. All 280 numbers are different.

| Result over the 280 graphs | Count |
| --- | ---: |
| Ways to add a vertex with a total of zero | 0 |
| Ways to add a vertex with a total of one | 0 |
| Ways to add a vertex with a total of two | 4 |
| Different 43-vertex graphs from those four ways | 2 |

All 2⁴² neighbourhoods are accounted for in each of the 280 searches. Any
43-vertex graph with zero or one must therefore contain a 42-vertex
graph outside this collection.

**The two 43-vertex graphs differ by one edge.** Recolouring edge 7–30
of the earlier graph gives the second one, up to vertex names and
colours. They are different graphs, but they are close together.
Recolouring all edges at any two vertices of either graph also leaves
the minimum at two.

### Comparison of starting points

Each kind of start had 16 runs of 1,000 tabu steps.

| Start | Runs reaching two | Lowest count | Mean final count |
| --- | ---: | ---: | ---: |
| One of the 42-vertex graphs and a random new vertex | 13 | 2 | 9.5 |
| Circulants on 43 vertices, lowest counts first after the best | 5 | 2 | 105.3 |
| Random graphs | 0 | 159 | 164.6 |

Every run that reached two ended in one of the same two graphs. The
42-vertex starts have an advantage because 42 of their vertices already
contain no such 5-set, and the table excludes the work of finding them.
The comparison shows how often each start reaches two, not that any start
gets lower.

### Checks and limits

- Direct enumeration recounts every new 42-vertex graph, every tabu
  result and both 43-vertex graphs.
- A second branching search repeats the zero and one counts for all 280
  graphs. The slower independent enumeration repeats them for every
  sixteenth graph.
- Each deletion must find the deleted vertex again. This is a positive
  control inside every search.
- The tests compare the search with all assignments on small graphs.
  They reproduce the 18 and 78 classes of graphs on five and six
  vertices, accept renamed and colour-reversed copies and reject
  graphs with an edge changed.

Replacing two vertices at once in eight of the 280 graphs gave no new
graph. The other 272 were not tried this way. The collection is complete
only for replacing one vertex at a time from these starts. Graphs that
cannot be reached in that way do exist. The local search generated its
graphs independently. The subsequent [catalog audit](catalog/README.md)
found that the 280 classes form one of two components of McKay's public
file. The other has 48 classes. All 328 representatives resist adding
one vertex with fewer than two violations. The [larger search](catalog/README.md#replacing-up-to-four-vertices)
excludes all 43-vertex graphs with fewer than two violations that
share an induced 38-vertex subgraph with any representative, allowing
color interchange. There is no novelty claim
for the 42-vertex graphs or proof that the catalog is exhaustive.

The [recorded output](diverse.csv) ends with the rows of both 43-vertex
graphs. A count below two would be recounted and printed as `WITNESS`.
The run takes about 42 seconds of CPU.

## Search away from the known graphs

Run `target/learn-prizes/ramsey-study --fresh` to look for 42-vertex
graphs with no monochromatic 5-set outside the 280 above. **It found
none.** The lowest count away from the known graphs is 6.

This is weak evidence that no others exist. The [catalog audit](catalog/README.md)
lists 48 published graphs outside the 280, and this search reached none
of those either. The [repeating search](#search-with-repeating-colourings)
below does reach them.

The [search](src/fresh.mkt) starts from random colourings with a
rotation symmetry. A rotation turns blocks of k vertices and fixes the
rest, so edges that it carries to one another share a colour. A tabu
search recolours these edge orbits. The graph is then cut to 42 vertices
by deleting vertices that lie in the most monochromatic 5-sets, and a
second tabu search recolours single edges without the symmetry. Each row
below has 30 symmetric runs of 300 steps. The three lowest different
results get two single-edge runs of 1,500 steps each. The two rows of
perfect circulants skip the symmetric runs. The first row is
the baseline, with the same steps and no symmetry.

| Vertices | Rotation | Lowest symmetric count | Final counts on 42 vertices |
| ---: | --- | ---: | ---: |
| 42 | None | 145 | 107 to 126 |
| 42 | 41, one fixed | 861 | 103 to 117 |
| 42 | 2 blocks of 21 | 84 | 6 to 84 |
| 42 | 3 blocks of 14 | 84 | 6 to 94 |
| 42 | 6 blocks of 7 | 105 | 96 to 102 |
| 42 | 7 blocks of 6 | 114 | 99 to 113 |
| 43 | 2 blocks of 21, one fixed | 168 | 44 to 123 |
| 43 | 3 blocks of 14, one fixed | 126 | 6 to 112 |
| 44 | 2 blocks of 22 | 132 | 75 to 99 |
| 44 | 4 blocks of 11 | 165 | 91 to 112 |
| 45 | 3 blocks of 15 | 225 | 96 to 129 |
| 45 | 5 blocks of 9 | 234 | 102 to 116 |
| 48 | 2 blocks of 24 | 288 | 61 to 92 |
| 48 | 3 blocks of 16 | 240 | 67 to 122 |
| 48 | 4 blocks of 12 | 324 | 64 to 117 |
| 44 | 43, one fixed | 1118 | 0 to 119 |
| 37 | Perfect circulants, 5 random vertices added | 0 | 83 to 120 |
| 41 | Perfect circulant, 1 random vertex added | 0 | 33 to 39 |

**The rotation of 43 vertices is a positive control.** It leads to the
circulants on 43 vertices, which the known graphs come from. The search
was not given the known graphs, and four of its six runs there reached
count 0. The program rebuilds all 280 and compares every edge. All four
results are among them.

Rotations of 21 and 14 vertices lead to other graphs, and none of those
runs got below 6. For the six lowest results, a second search replaced
one vertex at a time in every way that adds at most one monochromatic
5-set and does not raise the total. It ran out of new graphs after 4 to
16 and never got below 6. Deleting three or four vertices removes all
six 5-sets. Exact rebuilding from there reached 39 or 40 vertices, with
at most 20 graphs tried at each order.

The perfect circulants on 37 and 41 vertices are dead ends. None has a
one-vertex extension that adds zero or one monochromatic 5-set. On 41
vertices, replacing any one vertex also gives no other perfect graph.

### Checks and limits of this search

- Direct enumeration recounts every symmetric result that is used and
  every final graph.
- A graph is compared with all 280 by an exact search for a renaming. The
  number that ignores vertex names is not enough, because two different
  37-vertex circulants share one. Any other graph would be extended to 43
  vertices exactly and printed as `NEW` with its rows.
- The tests check that the symmetric search with blocks of one vertex
  takes the same steps as the plain search, that a known graph is
  recovered after losing two vertices or having one recoloured, and that
  the climb matches all assignments on small graphs.

The symmetries, step limits and random seeds are a small sample. Graphs
without a rotation nearby are covered only by the baseline, which stays
far from 0. The 48 missed graphs show that good graphs can lie well
outside what this search reaches.
The settings were chosen after trial runs, which gave no count below 6
except from the 43-vertex rotation. The [recorded output](fresh.csv)
lists every final count. The run takes about 95 seconds of CPU.

## Search with repeating colourings

Run `target/learn-prizes/ramsey-study --shift` for a second search that is
not given any known graph. **It found no new graph.** Its 51 different
42-vertex graphs with no monochromatic 5-set are all published ones. No
43-vertex graph had fewer than two monochromatic 5-sets.

**It reached 8 of the 48 graphs that the search above missed**, and 43 of
the 280. The 8 were first recognised by their keys. Replacing single
vertices, starting from one of them, reaches the other 7 and gives 48
graphs with exactly the 48 recorded keys. Equal keys do not prove that two
graphs are the same. The graph whose rows are in [shift.csv](shift.csv) was
therefore compared exactly with every record of the public file. Up to
vertex names and colours it is row 93, which lies in the group of 48, so
the 8 are published graphs too.

The baseline without symmetry reached none of them in the same number of
runs. Its lowest count was 100 on 42 vertices and 138 on 43.

Moving both ends of an edge up by the shift keeps its colour while the
edge stays inside the graph. This keeps what is left of a larger rotation
after vertices are deleted, so one search covers the remains of many
circulants. The [next section](#shifts-without-wraparound) gives the
method and all seven rows. On 43 vertices, 36 runs ended at two
monochromatic 5-sets. They gave one known graph 14 times and the other 22
times.

### Checks

- Every 42-vertex graph with count 0 is compared with the 280 by an exact
  search for a renaming.
- A graph outside both groups would be extended to 43 vertices exactly, by
  three routines, and printed as `NEW` with its rows. A 43-vertex count
  below two would be counted in two ways and printed as `WITNESS`. A trial
  copy with one wrong number among the 48 took the first path.
- The single-edge search stores a count for every edge instead of
  recomputing it. The tests check that it takes the same steps as the
  earlier search and that its counts stay equal to fresh ones.
- The tests also compare the edge classes with their definition, every
  predicted change with a direct recount, and a small closure with all
  assignments. A few fixed seeds must reach a published graph, and the
  same seeds without symmetry must not. Copies with one deliberate error
  fail these tests.

### Limits

The published graphs only name the results and never guide a run. The
shifts and step limits were chosen in trials, partly by whether a trial
reached the 48, so the choice favours the kinds of graphs already known.
Three of the 5,000 reported runs repeat a starting colouring from a trial.
They ended at 42, 92 and 113, so no good graph comes from them. The other
runs draw colourings that no trial used.

The baseline has the same runs and step limits, but one of its steps
recolours one edge and not a whole class. A good graph that is far from
every repeating colouring would be missed. Most of the 48 and the 280 were
not reached directly either, so the search does not show that the
published list is complete. The [recorded output](shift.csv) gives the key
of every graph found. The run takes about 140 seconds of CPU.

## Shifts without wraparound

The [shift search](src/shift.mkt) starts from edge colors repeated
when both labels increase by p and stay within the vertex set. Some
arms also identify reflected edges. After 300 steps on these edge
classes, retain one start per equivalence class within the arm.
Release the symmetry and run up to 1,500 single-edge steps from
each retained start. The unrestricted comparison uses single edges
in both phases. These are equal step limits. Cost per step, restart
counts and the number of distinct starts vary. The direct five-set
counter checks every final score.

| Order | Shift | Reflect | Trials | Starts | Best | Zero | Exactly two |
|--:|--:|:--|--:|--:|--:|--:|--:|
| 42 | 1 | no | 1,500 | 744 | 0 | 49 | 0 |
| 42 | 2 | yes | 300 | 296 | 0 | 12 | 0 |
| 42 | 2 | no | 100 | 100 | 62 | 0 | 0 |
| 42 | 3 | yes | 100 | 100 | 0 | 1 | 0 |
| 42 | unrestricted | no | 2,000 | 2,000 | 100 | 0 | 0 |
| 43 | 1 | no | 500 | 322 | 2 | 0 | 36 |
| 43 | unrestricted | no | 500 | 500 | 138 | 0 | 0 |

The 62 zeroes give 51 distinct classes. Exact comparison recognized
43 among the earlier 280. The remaining eight have keys from the
[other component](catalog/result.txt). Closing them under single
vertex replacements gave a connected collection with exactly the
48 recorded keys. The [study runner](../learn-prizes/check.sh)
checks all 48 reference keys against the catalog in order. A key
match alone cannot certify isomorphism to an external representative.
The two types found at count two on 43 vertices were already known.
This recovery control improves coverage of known graphs and leaves
the Ramsey bounds unchanged.

## Reproduce

Run from the repository root with new output paths.

```sh
mkdir -p target/learn-prizes
sh examples/learn-prizes/build.sh ramsey target/learn-prizes/ramsey-tests tests
target/learn-prizes/ramsey-tests
sh examples/learn-prizes/build.sh ramsey target/learn-prizes/ramsey-study
target/learn-prizes/ramsey-study
```

The study takes about four seconds of CPU on the ARM64 Mac used here. Its
last line lists the rows of a 43-vertex graph with count 2 as decimal
bit masks. The tests are silent and exit with status 0. Add `--diverse` or
`--fresh` to reproduce [diverse.csv](diverse.csv) or [fresh.csv](fresh.csv).

Use `--shift` for the seven additional trials. The complete run here
took about 229 seconds of wall time on the shared machine. CPU times above
vary with load. The final check, on a busy machine, used 113 seconds for
`--fresh`, 49 for `--diverse` and 19 to 22 for each `--pairs` graph.

## Scope

The table shows that no circulant on 42 to 45 vertices has count zero.
It says nothing about other graphs on those vertices. The edge search
follows four short paths from one circulant to the same graph, up to
vertex names. Recolouring all edges at any one or two of its vertices
cannot go below 2. Changes that touch three or more vertices at once and
graphs further away remain open, so this does not show that 2 is
the minimum. The search from different graphs covers only the 280 it
reached. The shift experiment samples additional symmetries
and recovers keys from the other component. No part changes a bound on R(5,5). The 42-vertex graph
reproduces the size of the examples in the [prize statement](https://rstation.ai/problems/ramsey_5_5),
which lists the launch bounds 43 through 46.

## Conclusion

The study found no 43-vertex graph with fewer than two monochromatic
5-sets, so it does not raise the lower bound for R(5,5). Two graphs reach
two, and they differ by one edge.

A 43-vertex graph with none or one must contain a 42-vertex graph with
none that is not on the published list of 328. No search here found such a
42-vertex graph. The last search began with random colourings and reached
both groups on the list, but nothing else.

This is evidence and not a proof. The list has not been shown to be
complete, and the known bounds on R(5,5) are unchanged. The study is
closed with this negative result.

# A necessary independent triple on the side with three runs

**Proposed conditional result.** In the [seven connected patterns](SEVEN-WALKS.md),
if B has order nineteen, then **for each absent y, B − y has an
independent triple**. Here an absent vertex is a member of the required
pair u,v which does not occur on the first walk. This does not exclude
order nineteen. The proof uses the earlier minimum-order and drawing
hypotheses and a [finite enumeration](runs19/main.mkt). Both the
reductions and the computation merit external review.

Use the [same setup as at order eighteen](RUNS18.md). B has 97 edges,
its two internal layers have disjoint edges, the first has the marked
walk of length eight and all its other faces triangular, and the second
is a sphere triangulation. Call the layers red and blue. The adjacent
vertices u,v belong to a blue facial triangle. The color of each must
occur on each of the three red runs in every nine-coloring of B. Each
of u,v is either absent or common to all three runs. There is at most
one common vertex and at least one absent member of the pair.

## Matchings

Fix any absent y and call the other required vertex w. Suppose that
D, the complement of B − y, is triangle-free. It has order eighteen.
An independent nine in D gives a biplanar nine-clique, impossible.
Consequently the maximum degree in D is at most eight. Writing E for
its edge count and Y for the set of nonneighbors of y in B other
than y, we have

```text
E = 153 − (97 − deg_B(y)) ≥ 64,      |Y| = 74 − E.
```

Here we used the [degree bound of eight](RUNS16.md#order-seventeen-with-the-walk-hypotheses)
for an absent vertex.

**Every edge of D belongs to a perfect matching.** First D has minimum
degree at least two. An isolated vertex would leave seventeen vertices
of independence number at most seven, hence maximum degree at most
seven and at most 59 edges. A leaf and its neighbor would leave
sixteen vertices of independence number at most seven and
[at most 53 edges](RUNS18.md#a-bound-on-sixteen-vertices), losing
at most eight edges.

Fix an edge xt. By Tutte's matching theorem, failure of D − {x,t}
to have a perfect matching would leave at least k+2 odd components
after deleting k more vertices, by parity. Necessarily 0 ≤ k ≤ 7.

* For k = 7 there are nine isolated vertices. For k = 6 there are
  at least eight odd components on ten vertices. One can take nine
  independent vertices, using two from a component of order three
  if necessary.
* Deleting k+2 vertices including x,t loses at most 8(k+2)−1 edges.
  Among components on 16−k vertices with at least k+2 components,
  Mantel's sum of floors of squared orders divided by four is maximized
  by leaving all but one component singleton, by convexity. For
  k = 2,3,4,5 the total upper bounds including deletions are
  61,59,59,61.
* For k = 1 a largest component of order thirteen has independence
  number at most six because of the two other singletons. It therefore
  has at most 39 edges. If the largest has order at most twelve,
  Mantel's sum is at most 36+2. Adding 23 still gives fewer than 64.
* For k = 0 no isolated vertex can remain. Its original neighbors
  would have to include both ends of xt. At least two odd components
  of order at least three leave at most ⌊13²/4⌋+⌊3²/4⌋ edges by the
  same concentration bound. Add at most fifteen.

Now every nine-coloring of B restricts to nine pairs on B − y.
Conversely, any matching containing an edge of D[Y] extends to a
nine-coloring by assigning y that edge's color, provided the matching
is perfect. Hence **each** edge of D[Y] must have its endpoints
collectively meet the three runs. If w is absent, its partner must be
the common vertex h, so the walk without h is impossible. If w is
present then w = h. In either case, y's pair cannot contain h, since
y and w are adjacent. Thus both endpoints must be on the walk and
noncommon.

## Chords and the five marked vertices

Number the walks 0 through 6 in the [displayed order](SEVEN-WALKS.md#setup).
The following small certificates use two-digit **vertex labels** for
possible pairs, and zero-based **positions** in the displayed drawing
for chords. Obtain possible pairs by taking all nonconsecutive pairs
of distinct noncommon labels meeting the three original runs. The
drawing may reverse a lobe at a repeated vertex, as in the
[octagon test](octagon/main.mkt). Reversing the lobe preserves the
internal plane graph up to re-embedding. The runs used to test
colors stay those of the original cut.

| Walk | Possible pairs | Drawing | Chords by position |
| --- | --- | --- | --- |
| 1 | 14,24,25,26 | 03210456 | 02,25,26,27,35 |
| 3 | 03,04,05,15 | 01254326 | 03,04,05,06,13 |
| 6 | 24,25,26 | 01230456 | 02,24,25,26,27 |

In each row the chords are noncrossing and cover every possible
pair. Omit loops, duplicates and edges already present. This
augmentation is biplanar, smaller than the counterexample and hence
nine-colorable. But no pair in Y could then share y's color. This
excludes these rows. Walk 5 was already excluded by absence of h.

In walks 0,2,4 write the cyclic walk as **h b a b h e c g**, rotating
walk 2 to start at position 6. All possible pairs go between {a,b}
and {e,c,g}. Here are three more augmentations in that new order.

| Omitted pair | Chords by position covering the other five |
| --- | --- |
| bc | 17,25,26,27,35 |
| ae | 17,26,27,35,36 |
| ag | 16,17,25,26,35 |

Therefore **bc, ae and ag must all belong to D[Y]**. In particular
a,b,c,e,g are all in Y and every additional member of Y is isolated
in D[Y]. Also any nine vertices missing one of these five and having
all their D edges inside Y could be made a clique by one displayed
augmentation. The routine `avoid` rejects such choices. This immediately
excludes E = 64 by taking nine of the ten members of Y. Finally,
outside Y there cannot be an independent eight in D since adjoining
y would give a nine-clique in B.

## Exhaustive list of complements

For E ≥ 65 some vertex v has degree eight, by averaging and the degree
bound. Its eight neighbors I are independent. The other nine vertices
induce H, with independence number at most seven since we can adjoin v.
Summing degrees over H gives E ≤ 80 − |E(H)|, hence |E(H)| ≤ 15.

1. `enumerate` generates H row by row. Partition the remaining vertices
   by their adjacency to the earlier vertices. Choose a vertex of
   maximum H-degree in the first cell, then split each remaining cell
   into neighbors first and nonneighbors second. The degree cap checks
   earlier choices which had the current vertex in their cell. Every H
   admits such an order. Edges closing triangles are forbidden.
2. `rowsearch` chooses eight independent subsets of H with repetition,
   sorted by size and then by mask, for the neighborhoods from I.
   Enforce the degree and edge bounds. Each independent subset S of H
   must meet at least |S| rows, exactly the condition excluding an
   independent nine in H together with I. Sets including v have
   already been handled.
3. `extras` chooses the 69−E additional members of Y, then `rings`
   places the five marked vertices subject to the conditions above.
   Equal open neighborhoods permit permuting the corresponding
   vertices, so each role may take the first available copy.
   The two roles e,g are interchangeable in these tests.
4. When w is absent, `forced` tries every w outside Y and every
   possible partner h outside the marked five, checking the red
   adjacencies to b,e,g. For each of bc,ae,ag, try all alternatives
   to h for the partner of w and recursively test perfect matching
   on the remainder. A single success contradicts the required color
   of w. This allows h to belong to the additional members of Y.
   For w = h use the layer test below.

## The two poles in blue

The face transitions make **a** a red leaf and b a vertex with just two
red neighbors. At a the walk immediately turns back along its only
edge. At b both cyclic transitions between a and h occur on the
marked face. All other edges at a,b are therefore blue. The possible
h must have red neighbors b,e,g, be adjacent to y and share a third
neighbor with y for the blue triangle.

Let C be the common blue neighbors of a,b and let X consist of the
neighbors of just one pole in blue. The program keeps a placement
without further restriction if |C| < 3 or |X| > 1. Otherwise the
embedded complete bipartite graph on the two poles and C cuts the
sphere into quadrilaterals between consecutive common neighbors.
The poles are nonadjacent in blue.

* In a sector with no extra neighbor the two triangular faces at
  the poles force the same diagonal between the common neighbors.
  This fills that sector. If X is empty there is nowhere for y.
* With one extra neighbor s, let i,j bound its sector. The opposite
  pole still forces ij. The two faces at s's pole force is and js.
  Everything else lies inside the triangle isj. Thus C forms a
  blue cycle and each vertex in U = C − {i,j} has exactly four
  blue neighbors, its two cyclic neighbors and the poles.

`sector` and `cycle` try every allowed choice of i,j and path from
i to j through U, closing the cycle with ij. The common neighbors
omit all marked vertices because a misses e,g, b misses c and bh
is red. For each candidate we know all red edges at U. Add the red
quadrilateral h e c g to these edges. Reject a forced copy of the
nonplanar complete bipartite graph on two triples. Each vertex in U
is off the marked face, so its distinct red neighbors must also
admit a cyclic ordering with consecutive neighbors adjacent in red.
`viable` checks this necessary condition by path search, excluding
known blue edges. No pole is a red neighbor of U. This is a relaxation
of the red drawing problem, sufficient for an exclusion when empty.

## Counts and reproduction

There were 6,698 H representations before the independence and row
capacity screens and 805 after. Counts below are representations,
which can repeat the same graph. The second numerical column requires
at least one placement passing the clique tests. The last column
accepts either possibility for w.

| E | Representations | With placement | Surviving |
| ---: | ---: | ---: | ---: |
| 65 | 25,718 | 59 | 0 |
| 66 | 2,660 | 198 | 0 |
| 67 | 198 | 196 | 0 |
| 68 | 9 | 9 | 0 |
| 69 | 0 | 0 | 0 |

The search asserts that no larger E occurs. The [reference output](runs19/expected.txt)
is checked by the [extended runner](../learn-prizes/check.sh).
For a focused run from the project root after bootstrapping the seed,

```sh
umask 077
d=$(mktemp -d)
p=examples/learn-earth-moon/runs19
target/toolchain/makoto-seed < "$p/main.mkt" > "$d/study.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$d/study.c" -o "$d/tests"
"$d/tests"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$d/study.c" -o "$d/study"
"$d/study" > "$d/out"
cmp "$p/expected.txt" "$d/out"
```

Controls include the blow-up of a five-cycle with part sizes 6,4,2,2,4.
It reaches 68 edges and passes placement, then fails the final test.
Repeating the search with the equal-neighborhood
shortcut disabled gave the same counts. To repeat this control, make
a temporary copy in which the body of `twin` returns `false` for
every input. All earlier row-order restrictions remain in force.

The [next argument](ONE-TRIPLE.md) handles precisely one triangle
in D. The [further reduction](MORE-TRIPLES.md) requires at least
three triangles with some edge common to two of them.

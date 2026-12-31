# A prescribed coloring that fails on ten exterior vertices

**Counterexample.** In a simple biplanar graph, a prescribed nine-coloring
of an induced host with `6p − 13` edges can extend over every proper
subset of ten exterior vertices and fail on all ten together. Here
`p = 28`. A different host coloring extends over the entire graph.
This settles only this prescribed-extension question. The Earth–Moon
problem remains open.

## A checkable 38-vertex witness

The [certificate](small/witness.txt) lists both layers in global labels.
Its host is vertices 0 through 27 of [the local example](best.json),
with edge 0–1 deleted. The host has 155 edges. Each exterior vertex has
exactly two host neighbors, as follows.

| Exterior vertex | Neighbor of color 0 | Neighbor of color 1 |
| ---: | ---: | ---: |
| 28 | 1 | 9 |
| 29 | 0 | 14 |
| 30 | 0 | 21 |
| 31 | 0 | 9 |
| 32 | 0 | 21 |
| 33 | 0 | 14 |
| 34 | 0 | 14 |
| 35 | 1 | 14 |
| 36 | 1 | 9 |
| 37 | 1 | 21 |

The prescribed colors of host vertices in increasing label order are
drawn from nine names. Only eight occur on this host. The
[smaller example](host/README.md) uses all nine.

```text
0 0 2 3 6 4 1 5 7 1 5 5 1 2 1 2 0 4 6 4 5 1 2 3 3 6 5 0
```

The only **missing** exterior edges form the cycle
29–32–34–31–37–29. The complement of a five-cycle on its own vertices
is another five-cycle. Thus the exterior is a five-clique joined to a
five-cycle, requiring 5 + 3 = 8 colors. Every list is the same seven
colors 2 through 8. Deleting a clique vertex leaves a four-clique
joined to a five-cycle. Deleting a cycle vertex leaves a five-clique
joined to a four-vertex path. Each deletion permits a seven-coloring,
as does any further deletion.

The two planar layers have 107 and 108 edges with no duplicates.
The certificate lists all actual edges, then all triangular faces for
each layer. The first face table includes a **temporary** edge 2–29.
Delete it after checking the sphere. Each completed table has 38 vertices,
108 edges and 72 triangles. Every edge belongs to two triangles and the
link of each vertex is a single cycle. This gives connected closed
surfaces of Euler characteristic two, hence spheres. The line marked
`alternate` gives a proper coloring of the entire graph using nine colors.

### Reproduction

Run from the repository root with the self-hosted seed. The [Makoto
checker](small/main.mkt) constructs the two layers from fixed integer
adjacency rows. It proposes each triangle whose deletion leaves a
connected graph and verifies all incidences and links. Its output
regenerates the explicit edge and face tables. The tests also reject
changed colors, malformed edges and a nonplanar graph with the correct
edge count.

```sh
umask 077
work=$(mktemp -d)
export MAKOTO_SEED="${MAKOTO_SEED:-$PWD/target/toolchain/makoto-seed}"
sh toolchain/maintainer/reference-input.sh examples/learn-earth-moon/small/main.mkt "$work/src" -- > "$work/input"
"$MAKOTO_SEED" < "$work/input" > "$work/check.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$work/check.c" -o "$work/check"
"$work/check" > "$work/output"
cmp "$work/output" examples/learn-earth-moon/small/witness.txt
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST -fsanitize=address,undefined -fno-sanitize-recover=all "$work/check.c" -o "$work/test"
"$work/test"
```

The construction came from a local search by vertex splits for a
12-vertex triangulation with a distinguished edge. The second patch
fills a quadrangle after distributing attachments between two copies
of each forbidden color. The witness check is independent of search
coverage. The first patch uses host edge 0–14. The second fills the
quadrangular face 0–9–1–21 exposed by deleting 0–1. We make no claim
of priority or minimum possible host order.

## Why this exterior arises with a small palette

Here is a separate structural result. Let a biplanar host on `p ≥ 4`
vertices have at least `6p − 13` edges. Assume a fixed nine-coloring
fails on ten exterior vertices but extends over every proper subset.
Suppose **each exterior vertex forbids at most four colors** via its
host neighbors. This last hypothesis holds directly for the witness.
It also follows if one invokes the nine-vertex extension result for
hosts of at least `6p − 14` edges cited in the
[full-palette argument](EARTHTEN.md). Indeed, a vertex with five or
more host neighbors could be colored first by minimality, giving a
host of order `p + 1` with at least `6(p + 1) − 14` edges.

Under those hypotheses, if the union of the ten lists has size at most
seven, it has size exactly seven. The exterior must be the join above,
and one of the two universally forbidden colors must occur on at least
three host vertices. This excludes a small-palette obstruction for the
[13-vertex core](SEVEN.md), where every color class has size at most two.

### Counts

Let D be the complement of the exterior, with t edges and degrees d(v).
Let q(v) be the number of forbidden colors. A vertex with more available
colors than its exterior degree could be colored last. Counting edges
outside the host also gives

```text
d(v) ≤ q(v) ≤ 4,       2t ≤ Σ q(v) ≤ 16 + t,       t ≤ 16.
```

Write r for the union size and e(v) = q(v) − (9 − r) for the omissions
from that union. Put E = Σ e(v). Thus r ≤ 5 is impossible since it
requires at least 40 forbidden incidences. No two vertices cover D,
since that would leave an exterior eight-clique. Contracting the
connected host separately in both layers would give a biplanar
nine-clique, impossible by [Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).
Every exterior vertex has host neighbors because r ≤ 7.

We use the Tutte–Berge matching formula. If a graph of order n has no
matching of size k, removing some s vertices leaves at least
`n − 2k + 2 + s` odd components. For a fixed number of components, an
upper bound on the remaining edges comes from placing all spare vertices
in a single component and making it complete.

### Six colors

Here E ≤ t − 14 ≤ 2. If D had no four-edge matching, removing some
s ≤ 3 vertices would leave at least 4 + s odd components. For s = 0
one must be isolated, giving `2t ≤ 27 + E ≤ t + 13`, impossible. For
s = 1, 2, 3, the edges incident to the removed vertices number at most
`3s + E`. The others number at most `binom(7 − 2s, 2)`, in every case
giving `t < 14 + E`. So four pairs and two singletons give six
independent classes. Their intersected lists omit at most two entries
in total. Hall's marriage theorem supplies six distinct colors.

### Seven colors with three disjoint pairs

Now E ≤ t − 4 ≤ 12. Any matching of size three gives three pairs and
four singletons. Each pair has at least three common colors. Any four
or five classes include a singleton with at least five colors. Hence a
Hall failure requires six or seven classes.

**Seven classes.** Failure requires a color c omitted at least seven
times. There can be only one such color and no second color omitted
even six times. Leave a vertex h holding c as a singleton. This is
possible because the m edges of D minus h satisfy

```text
m ≥ t − 2 − e(h) ≥ 2 + E − e(h) ≥ 9.
```

If this nine-vertex graph had no three-edge matching, deleting some
s ≤ 2 vertices would leave at least 5 + s odd components. For s = 1, 2
there are at most `4s + binom(5 − 2s, 2) ≤ 8` edges. For s = 0 and
m ≥ 9 all edges must lie on five vertices, since any other split leaves
at most six edges. These five require at least `2m − 10` omissions
by their degrees. At least two other vertices omit c. Thus
`m ≥ 2 + (2m − 10) + 2`, a contradiction.

**Six classes.** Failure requires two colors absent from all six,
using at least twelve omissions. Equality forces t = 16, exactly six
omissions of each color, and d(v) = 2 + e(v) everywhere. In particular
the previous seven-class obstruction is absent. If any vertex omits
just one color, leave it single. Deleting it leaves at least twelve
edges, enough for a three-edge matching by the component bounds above
(the s = 0 bound is ten). This singleton can neither be one of the
six classes nor be the completely uncharged seventh class.

Otherwise six vertices each omit both colors and have degree four.
They span at least eight edges since the other four have degree two.
Take one such edge. Removing its endpoints leaves at least nine edges
and maximum degree four, so two disjoint edges remain. The first pair
now accounts for two omissions of each color in a single class. Neither
color can be absent from six classes. Hall gives an extension.

### Seven colors without three disjoint pairs

Tutte–Berge now gives some s ≤ 2 with at least 6 + s odd components
after deletion. Consequently `t ≤ 4s + binom(5 − 2s, 2) ≤ 10`, so
E ≤ 6. A triangle of D and a disjoint edge would give seven independent
classes. The triple has at least one common color, the pair at least
three, and the five singletons at least five each. Failure on six or
seven classes would require at least twelve or seven omissions,
respectively. Thus this configuration would extend.

If D has a triangle T, every vertex of T needs a neighbor outside T,
since two vertices cannot cover D and no edge is disjoint from T.
Two vertices of T share an outside neighbor u, since otherwise we
could choose three disjoint edges. The third can only have u as an
outside neighbor, since another choice would be disjoint from the new
triangle. This gives a four-clique. Any further edge would be disjoint
from one of its triangles. But t = 6 implies E ≤ 2, whereas the four
degrees of three require E ≥ 4.

So D is triangle-free. By Kőnig's matching theorem it cannot be
bipartite, since it has no two-vertex cover. Its odd cycle has length
five since a longer one gives three disjoint edges. Any chord creates
a triangle and any edge involving a vertex off the cycle gives three
disjoint edges. This is exactly the exterior complement in the witness.

### Why one forbidden color needs a third host vertex

Assign each edge to exactly one planar layer. Each host layer has at
least `3p − 7` edges. It is connected and has no cut vertex, since
splitting at a cut vertex gives at most `3p − 8` edges by the planar
bound on each piece, allowing one piece of order two. Thus faces have
simple boundaries. Euler's formula allows only triangles apart from
at most one quadrangle across the two layers.

Keep only the 40 exterior edges and one attachment per exterior vertex
to each of the two universally forbidden colors. These 60 edges lie
inside host faces. In a triangular face holding n > 0 exterior vertices
there are at most two host terminals of these colors. Including the
edge between them, planarity permits at most `3n − 1` retained edges
in that face. With fewer terminals the bound still holds, by using
two corners. Hence a layer with triangular host faces contributes
at most 29. A quadrangle can hold at most `3n + 1`, by including
its perimeter and drawing a diagonal on the empty side of this local
patch. Using at most three corners for attachments lowers the bound
to `3n`, by retaining those corners and joining them into a triangle
on the empty side.

To reach 60 one layer must contribute 29 and the other 31. The former
requires both colors together on one triangular face (using just one
terminal gives at most `3n − 2` for n ≥ 1). The latter requires all
four corners of a quadrangle, alternating the two colors. All four
possible edges between these two pairs of vertices already belong
to that quadrangular layer. The other layer needs its own edge
between the two colors. At least one of its endpoints must be a
third host vertex of its color.

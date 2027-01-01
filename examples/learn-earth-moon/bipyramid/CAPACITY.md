# Vertices with at least seven neighbors in the core

**Local classification, 31 December 2026.** Let J be the join of a
six-clique and a five-cycle. Prescribe a simple graph F on new
vertices and, for each i in F, a number dᵢ ≥ 7 of neighbors to have
in J. We may choose which neighbors. A biplanar graph on J and F
with these two induced graphs and these numbers exists exactly when

```text
dᵢ ≤ 9 for all i,        Σᵢ (dᵢ − 6) + |E(F)| ≤ 4.
```

This is a statement about degrees into J and adjacencies within F.
It does not allow a prescribed list of individual neighbors in J.
There are no cut, criticality or extension requirements beyond the
ones stated. The result combines a short argument and six finite
constructions. It has had internal checks only. Novelty is unknown.

## Necessity

The [three-spoke argument](README.md#a-sharp-bound-on-neighbors-of-the-eleven-vertex-core)
bounds each dᵢ by nine. If F has k vertices, two simple planar layers
on these 11 + k labels allow at most 6(11 + k) − 12 edges in total.
The core alone uses 50. Subtraction gives the sum bound.

## Sufficiency

Each new vertex consumes at least one of the four available units.
There are at most four such vertices. Two edges in F would require
at least three vertices and thus at least five units. So F has at
most one edge. Up to relabeling, the following table gives all cases
with equality in the sum bound. The numbers count neighbors **in J**.

| Case | New vertices in order | Numbers | Edges in F | Lines in the file |
| --- | --- | --- | --- | --- |
| 1 | 5, 12 | 9, 7 | none | 1–44 |
| 2 | 5, 12 | 8, 8 | none | 45–88 |
| 3 | 5, 12, 13 | 8, 7, 7 | none | 89–136 |
| 4 | 5, 12, 13, 14 | 7, 7, 7, 7 | none | 137–188 |
| 5 | 5, 12 | 8, 7 | 5–12 | 189–232 |
| 6 | 5, 12, 13 | 7, 7, 7 | 5–12 | 233–280 |

If there is slack, add one independent vertex with seven core neighbors
per unused unit. After realizing the resulting equality case, delete
the added vertices in both layers. This also handles F empty and the
case of a single prescribed vertex.

[The certificates](capacity.txt) list two sphere triangulations per
case. Each half of a row range gives one layer, each line a face as
three increasing labels. The cycle is 0 through 4 in order and the
hubs are 6 through 11. For each layer the [checker](capcheck.mkt)
tests distinct triangles, the link cycles, connectivity and Euler
characteristic two. It checks disjoint edge sets, both induced graphs
and each specified degree. It also finds and checks a nine-coloring.
Thus every line in the table has an explicit construction.

Indeed **every** nine-coloring of J extends in any realization.
A vertex with nine neighbors misses a hub by the spoke argument and
can reuse its color. Each vertex with at most eight neighbors has an
available color. If F has an edge, one endpoint has just seven
neighbors in J and can go last. Isolated vertices can be colored
independently. J itself requires all nine colors.

## Search and replay

The [generator](capacity.mkt) starts from the [earlier faces](faces.txt).
Deleting 5 leaves holes with boundary orders (3,8,4,11) and
(1,9,7,2,10). It triangulates both holes, checks the core union,
then assigns each of the four duplicated edges to just one layer.
It inserts new vertices into the resulting regions, using disjoint
boundary labels across the two layers for each new vertex. This
produces cases 1, 3 and 4 directly.

For cases 2, 5 and 6, start from cases 1, 1 and 3 respectively.
A diagonal flip replaces two triangles by two others in the same
quadrilateral. A deterministic walk with seed 1745 penalizes missing
and repeated edges, unwanted pairs and deviations from the prescribed
total degrees. The walk allows temporary defects. A zero penalty
nominates a pair of drawings. The checker reads only the resulting
faces and has its own tests for the surfaces, graph and coloring.
Failure of a search would give no impossibility result.

From the repository root with a self-hosted seed, the following
commands reproduce all six constructions.

```sh
set -eu
umask 077
w=$(mktemp -d)
src=examples/learn-earth-moon/bipyramid
for unit in capacity capcheck; do
    "${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$src/$unit.mkt" > "$w/$unit.c"
    cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$w/$unit.c" -o "$w/$unit"
done
"$w/capacity" > "$w/faces"
cmp "$w/faces" "$src/capacity.txt"
"$w/capcheck" < "$w/faces"
```

Expect `families=6 spheres=12 colors=9`. The extended Earth–Moon
runner also tests missing cases and replacing case 5 by case 2.
Both ordinary and sanitizer builds agreed on the 280 lines and
rejected the two substitutions of independent graphs for adjacent
cases. The checker also rejected a wrong outside edge in unit tests.

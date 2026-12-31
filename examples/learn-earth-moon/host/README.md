# A 13-vertex host and a ten-vertex obstruction

The [23-vertex witness](witness.txt) uses the two exterior patches in
[the larger example](../SMALL.md). The prescribed coloring uses all
nine colors. It fails to extend over the ten exterior vertices. The
line marked `alternate` gives a proper nine-coloring of the whole graph.

The [generator](main.mkt) starts two 13-vertex bipyramids, then flips
diagonals with seed 1. It rewards disjoint layers and penalizes
monochromatic edges, with one designated diagonal exempt. The two
resulting sphere triangulations each have 33 edges. Keep edge 2–3
in the first layer T. In the second layer Q remove edge 0–1, exposing
face 0–3–1–4. The host now has 65 edges. Its first three color classes
are {0,1,2}, {3,4}, {5,6}, with singleton colors on 7 through 12.

Glue the first patch along 2–3 and the second in 0–3–1–4. Every
exterior vertex sees host colors 0 and 1 and no others. The missing
exterior edges form the five-cycle 14–17–19–16–22–14. The exterior
therefore needs eight colors, but only seven remain. Deleting one
exterior vertex suffices to permit seven colors, as in the larger
example. The actual layers have 62 and 63 edges. In checking the
first face table, insert temporary edge 10–14 and delete it again
after checking the sphere. Both completed tables have 42 triangles.

## Minimum host size for the required faces

Consider a host with at least 6p − 13 edges, partitioned between two
planar layers. Require the second layer to expose a face with four
different vertices of alternating colors A,B,A,B, and the first
to have an edge between those colors. The quadrangle forces the
second layer to have at most 3p − 7 edges. Consequently equality
holds in both layer bounds, and the first is a triangulation.

The four boundary edges already use every cross-pair of these four
vertices. The edge in the first layer therefore needs a third
representative of at least one color. The two independent color
classes force at least four missing edges. For 4 ≤ p ≤ 11 this
leaves fewer than 6p − 13 edges. The [finite check](twelve/main.mkt)
excludes p = 12 as follows.

1. Name the colors so that the first-layer edge ab uses a third
   A-vertex a. Fill the second-layer quadrangle with the diagonal xy
   between its A-vertices. This edge was absent in both original layers
   by proper coloring. Write u and v for the two B-vertices opposite
   xy in the resulting triangulation.
2. Take the complement of this triangulation as an upper bound on T.
   Require uv, xa, ya to be absent in the triangulation and discard
   them from the complement as well. The B-end b can be u or v. If b
   is a third B-vertex, require ub and vb absent in both layers too.
   Require ab available in the complement. No restrictions on
   additional color classes are needed.
3. Repeatedly delete every edge with fewer than two common neighbors.
   No edge of T can be lost, since it has two distinct incident facial
   triangles in T. Reject if ab is lost, fewer than 30 edges remain,
   or any vertex has degree below three.

The catalog uses the same vertex splits as the exterior discovery
study. It starts with a tetrahedron. Every larger simple spherical
triangulation has an edge in no triangle other than its two incident
faces. If there is a separating triangle, choose a side containing
a smallest positive number of interior vertices and take an edge at
one such vertex. Any further triangle on this edge would separate
a smaller positive interior. If there is no separating triangle,
any edge works. Contracting this edge and suppressing the two doubled
edges gives a smaller simple triangulation. To undo the contraction,
split the merged vertex along its two shared neighbors. Both choices
of the transferred interval of neighbors agree up to swapping the
split vertices. The generator tries every pair of neighbors.

Deduplication uses complete adjacency keys after labeling from rooted
oriented edges in both directions. Equal keys imply isomorphism.
The faces of a simple spherical triangulation of order at least four
are determined by its graph. Nonfacial triangles separate, whereas
deleting a facial triangle leaves a connected interior. Indeed the
triangles on the remaining disk are connected through shared interior
edges, each of which retains at least one endpoint off the boundary.

| Count | Result |
| --- | ---: |
| Triangulations on 12 vertices | 7,595 |
| Choices of diagonal | 227,850 |
| With opposite vertices nonadjacent | 148,696 |
| Choices including terminals | 994,811 |
| Of these, both terminals outside the quadrangle | 414,277 |
| Surviving choices | 0 |

The test repeats the deletion check on each choice using simultaneous
scalar updates, and includes a bipyramid as a positive control. This
establishes the minimum host size for these face conditions, subject
to the finite check. It makes no assertion about different prescribed
extension problems or the least order requiring ten colors.

## Replay from the repository root

```sh
work=$(mktemp -d)
seed="${MAKOTO_SEED:-$PWD/target/toolchain/makoto-seed}"
src=examples/learn-earth-moon/host
for name in host twelve
do
    entry="$src/main.mkt"
    if [ "$name" = twelve ]; then entry="$src/twelve/main.mkt"; fi
    sh toolchain/maintainer/reference-input.sh "$entry" "$work/$name-src" -- > "$work/$name.in"
    "$seed" < "$work/$name.in" > "$work/$name.c"
    cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$work/$name.c" -o "$work/$name"
    cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST -fsanitize=address,undefined -fno-sanitize-recover=all "$work/$name.c" -o "$work/$name-tests"
    "$work/$name-tests"
done
"$work/host" | cmp - "$src/witness.txt"
"$work/twelve"
```

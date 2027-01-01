# Adding seven vertices to the 13-vertex core

This is the original direct proof for one core. The [November 24
extension result](https://rstation.ai/r/earth_moon/posts/60) already
covers every prescribed coloring through nine added vertices at a
lower host density. The [ten-vertex study](TEN.md) builds on that work.

**Claim.** Let G be the union of two simple planar graphs on the same
vertices. Suppose the subgraph induced by 13 vertices is the core H
specified below. If at most seven other vertices remain, G is
nine-colorable. For at most six other vertices, every nine-coloring of
H extends. For seven, the proof guarantees at least one choice.

The claim covers arbitrary placements in both layers. It does not address
the 15 exterior vertices in the full [saved graph](critical-32.json),
or cores with a different edge set. This is a written argument with a
finite witness. It has no claim of priority or formal verification.

## The witness

Use the vertex labels of the saved graph. Take the clique {5, 7, 10, 18}
and the nine vertices {3, 9, 12, 13, 16, 19, 21, 22, 25}. The clique
vertices are adjacent to every other vertex of H. Among the nine
remaining vertices, the complete list of missing edges is

```text
3–9   3–16   3–22    9–12   9–13   9–25   12–19
12–22 13–16  16–19   16–25  21–22  21–25
```

Thus H has 78 − 13 = 65 edges. This list has no triangle, so the nine
vertices require at least five colors. Coloring four disjoint missing
edges as pairs and the remaining vertex as a singleton achieves five.
The [Makoto search](src/critical.mkt) enumerates 19 such partitions.
The argument below needs only two properties.

1. Every vertex of H can be a singleton in a nine-coloring. For any
   vertex on the cycle 3–16–19–12–22–3 of missing edges, leave it
   exposed, pair along the remaining four-vertex path, then pair 9–13
   and 21–25. To expose 9 instead, first expose 16 and pair it with 13.
   To expose 13, first expose 3 and pair it with 9. To expose 21,
   first expose 16 and pair it with 25. To expose 25, first expose
   22 and pair it with 21. The clique vertices already have singleton
   colors.
2. Every missing edge uv can be a color class. First expose u as a
   singleton. Move v into that class, leaving its previous partner
   exposed.

## Counting exterior edges

Fix a nine-coloring of H that fails to extend, if one exists. Choose
an inclusion-minimal set of exterior vertices on which it still fails.
Write s for the size of the set, m for its internal edges and q for its
edges to H. The planar edge bound in both layers gives

```text
65 + m + q ≤ 6(13 + s) − 12,   hence m + q ≤ 6s + 1.
```

Every exterior vertex in this smaller graph has degree at least nine.
Otherwise delete it, extend by minimality, then give it a free color.
Thus 2m + q ≥ 9s and m ≥ 3s − 1. Since m ≤ s(s − 1)/2, this is impossible
for 1 ≤ s ≤ 6. For s = 7 only m = 20 or 21 remains. In either case,
the available list of each exterior vertex consists of the nine colors
minus the colors of its neighbors in H.

## Seven exterior vertices

**One missing exterior edge.** If m = 20, the inequalities force q = 23
and every exterior vertex has total degree nine. The two nonadjacent
vertices each have five exterior and four core neighbors, so both lists
have size at least five. They share a color. Give them that color.
The remaining five vertices each have at most three core neighbors and
still have at least five available colors. Color them greedily.

**Exterior clique.** If m = 21 then q ≤ 22. Each exterior vertex has at
least three neighbors in H. Choose six with exactly three each. The
seventh has at most four. The six lists have size at least six and the
last has size at least five. If their union has at least seven colors,
they have distinct representatives by Hall's marriage theorem. Indeed,
every subset of two through six lists contains a list of size at least
six, and single lists are nonempty.

Suppose **all** nine-colorings of H fail. For each such coloring, the
union of lists must therefore have exactly six colors. The same six
chosen vertices each forbid exactly three distinct colors, identical
across those six vertices within that coloring.

Their neighborhoods in H must coincide. If a core vertex belonged to
one neighborhood but not another, make it a singleton by property 1.
Its color would be forbidden to only one of the two. Call the common
three-vertex neighborhood T. If any two members of T were nonadjacent,
property 2 would allow them to share a color, leaving fewer than three
distinct forbidden colors. Hence T is a clique.

The six chosen vertices and T now form a complete graph on nine vertices,
which cannot be the union of two planar graphs by
[Tutte's non-biplanarity theorem](https://doi.org/10.4153/CMB-1963-026-x).
This contradiction proves the claim.

The next unresolved size for this argument is eight exterior vertices.
Allow for obstructions on different subsets for different core colorings.
Ruling out simultaneous failure on seven vertices does not guarantee
extension of an individually prescribed coloring on seven.

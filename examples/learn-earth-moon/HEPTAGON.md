# A face of length seven with three overlapping triples

**Proposed lemma.** Let one layer of a biplanar graph B have a connected
plane drawing with a face walk of length seven. Number its positions
0 through 6 in order. Assume the vertices within each of the three
triples

```text
(0,1,2)     (2,3,4)     (4,5,6)
```

are distinct. There is a biplanar augmentation on the same vertex set
such that, in every proper coloring of the augmentation, **at most one
color occurs in all three triples**. The original triples keep their
original vertices even when we change a drawing.

In the application B is one side of a smallest counterexample. By
minimality every such augmentation is nine-colorable. This contradicts
the two colors required by the frozen A partition in
[the remaining case of the seven-position analysis](FOUR.md#loads-3-3-3).
There the three runs have lengths two in edges and one intervening
step belongs to the exceptional class. Start numbering immediately
after that step.

## Two ways to add diagonals

In the given face try these four chords, where ij joins the vertices
at positions i and j.

```text
04   05   13   14
```

Their interiors do not cross. They can be drawn using a boundary
circle as in the [position argument](CUT.md#counting-boundary-positions).
The only obstacle is a loop. If the graph already has an adjacency,
we may keep its existing copy and omit the chord.

The vertex at 0 is adjacent to every vertex of (4,5,6), using also
the boundary edge 06. Similarly the vertex at 1 is adjacent to every
vertex of (2,3,4). So any color common to the three triples can occur
in the first triple only at position 2. This proves the bound.
Reflecting the numbering by i ↦ 6 − i gives the alternative

```text
16   25   26   35
```

with the same conclusion.

## When both choices create loops

Two distinct vertices cannot have interleaved occurrences on a
connected plane facial walk. To see this, join two visits to one vertex
with a simple arc through the open face. Closing it at that vertex
makes a Jordan curve separating the two open intervals of the walk.
In particular no other vertex occurs in both.

Every chord of the first list intersects every chord of the second
list on a convex heptagon, either internally or at an endpoint.
If both lists fail, pick one loop from each. Interior intersection
would require interleaving unless all the involved positions represent
the same vertex. Four occurrences are impossible on a walk of seven
without adjacent repeats. Thus two loops share an endpoint. Listing
the shared-endpoint pairs and discarding any repetition within
012, 234 or 456 leaves just

```text
0 = 3 = 5       1 = 3 = 5       1 = 3 = 6
```

Reflect the last into the first. Call the repeated vertex w. In both
remaining cases the three triples, as sets, have the form

```text
{w,a,b}     {w,b,c}     {w,c,d}.
```

The first walk is w,a,b,w,c,w,d and the second is a,w,b,w,c,w,d.
In each case a,b,c,d are distinct and different from w. In fact
the three intervals between visits to w belong to different components
after deletion of w. Two intervals go out and back along pendant
edges and the third bounds a triangle with w. The pendant edges may
be redrawn inside the face of that triangle, in either order.
No other vertices or edges need to move.

Add bc, bd and ac. In the first case use boundary order w,a,b,w,d,w,c.
In the second use w,a,d,w,b,w,c. The three chords are noncrossing in
each order. If a common color different from the color of w occurs
at b, both c and d are forbidden to it. Otherwise it must occur at a
and c, which are adjacent. This proves the lemma.

## Finite check

The [Makoto study](heptagon/main.mkt) enumerates all restricted-growth
labelings of the seven positions subject to the distinctness and
noninterleaving conditions above. These are local patterns, with no
claim that they all occur in a counterexample. It tests the 42
triangulations of the ordered positions. A proposed chord that would
create a loop invalidates that choice. Two checks compare the existence
of disjoint independent sets meeting all three triples with a direct
enumeration of proper color partitions and their three palettes.

| Check | Result |
| --- | ---: |
| Position patterns | 21 |
| Patterns allowing two common colors before augmentation | 21 |
| Pattern and triangulation pairs without loops | 549 |
| Pairs excluding two common colors | 74 |
| Patterns covered by the first list or its reflection | 18 |
| Patterns requiring the separate change of drawing | 3 |

The simple heptagon admits exactly two successful triangulations.
Removing any of the first four chords individually permits two common
colors again. The tests also reject an interleaved labeling, conflicting
positions in one triple, and crossing chords. The final three patterns
have no successful loop-free triangulation of the original order. The
check verifies their reordered chords and original adjacencies.

Run from the repository root with the self-hosted seed. The
[expected output](heptagon/expected.txt) gives a labeling, the number
of successful triangulations in its original order and a marker for
the three exceptional cases.

```sh
umask 077
d=$(mktemp -d)
f=examples/learn-earth-moon/heptagon
sh toolchain/maintainer/reference-input.sh "$f/main.mkt" "$d/src" -- > "$d/input"
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$d/input" > "$d/study.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$d/study.c" -o "$d/tests"
"$d/tests"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$d/study.c" -o "$d/study"
"$d/study" | cmp - "$f/expected.txt"
```

The finite check covers the coloring constraints. The topological
argument and application to the Earth–Moon problem are by hand.

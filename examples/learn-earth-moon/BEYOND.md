# Coupling two nine-critical graphs

**Proposed finite exclusion.** Take two disjoint induced graphs from
the four rows below, allowing repetition, and add arbitrary edges between
them. If the result is biplanar, its chromatic number is exactly nine.
This covers ten unordered choices and all ways to distribute their edges
between two planar layers. The choice of coloring on **both** sides is free.

This is a local hand argument with independent finite checks. The
[structural extension](STRUCTURE.md) treats a larger family of
critical graphs. This study supplies no ten-color
example or global bound. It does not cover extra vertices, added edges
within a row, or overlapping copies. In particular the order-13 graphs
below have fewer edges than the original core, and their complements
contain additional matchings. Even the densest row is two edges below
the biplanar bound, with at least eleven vertices in the other component
before connecting the two. We do not use the separate small-exterior
extension arguments.

## Reproduction

Run from the repository root using the pinned self-hosted compiler.

```sh
work=$(mktemp -d)
export MAKOTO_SEED="$PWD/target/learn-prizes/makoto-seed"
sh examples/learn-prizes/build.sh earth-moon "$work/search"
"$work/search" --coupled
sh examples/learn-prizes/build.sh earth-moon "$work/tests" tests
"$work/tests"
SANITIZE=1 sh examples/learn-prizes/build.sh earth-moon "$work/san" tests
"$work/san"
```

[The search and tests](src/coupled.mkt) use integer arithmetic.
There is no optimization score, learned ranking, timeout or random sample
in this exclusion. A profile records degrees across the cut and represents
all edge placements having those degrees. The counts below refer to
profiles and contact sets. They do not count graphs.

## Four input graphs

| Row | Vertices | Edges | Deficit from 6n − 12 | Nine-color partitions |
|---|---:|---:|---:|---:|
| 0 | 11 | 50 | 4 | 5 |
| 1 | 12 | 57 | 3 | 11 |
| 2 | 13 | 64 | 2 | 29 |
| 3 | 13 | 63 | 3 | 40 |

* Row 0 is [Sulanke's six-clique joined to a five-cycle](README.md).
* Row 1 retains exactly the edges in the [seed 2921 argument](README.md#a-second-nine-color-witness).
  The five universal vertices are 0, 1, 2, 4 and 5 in the source.
  The other seven in program order are 3, 7, 6, 10, 9, 8 and 23.
* Start from the [13-vertex induced subgraph of start 32](SEVEN.md#the-witness).
  Row 2 deletes edge 19–21. Row 3 deletes both 19–21 and 13–21.
  The program puts the four universal vertices first, followed by
  3, 9, 12, 13, 16, 19, 21, 22 and 25, numbered from 4 in that order.

Tests reconstruct the source drawings and check every required edge.
The program checks that every triple in each row contains an edge.
It therefore enumerates partitions recursively by taking the least
unused vertex alone or with one unused nonneighbor. A separate
[exact solver](src/color.mkt) checks nine colors are necessary.
Every vertex occurs as a singleton in some partition, so deleting
any vertex permits eight colors. This is vertex-criticality.

## Planar restrictions

Write A,B for the two sides, with deficits a,b and t edges between
them. The planar edge bound on each layer gives

```text
t ≤ 12 + a + b ≤ 20.
```

For vertices x,y in A let d count cross edges. Applying the same bound
to B with one or two extra vertices gives

```text
d(x) ≤ 6 + b ≤ 10,
d(x) + d(y) + [xy is an edge] ≤ 12 + b ≤ 16.
```

Any subset of A connected in **each** restricted layer can be contracted
to a single vertex in each. Its contact set in B consequently has size
at most 6 + b. It cannot contain an eight-clique since that would give
a biplanar nine-clique, contradicting [Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).

Every disconnected layer on one of the four sides must have an isolated
vertex. Two nontrivial components cost at least five edges below the
triangulation bound, by summing the planar bounds on the two parts.
One isolate costs at least three, and two cost at least six. Call a
side **split** if one restricted layer is disconnected. Only rows 0,
1 and 3 can split. Allow **any** vertex z as the isolate, including
a member of an eight-clique. That clique has 28 edges and deficit
eight, which does not exclude an isolate in one layer.

The first layer minus z and the whole second layer are each within
one edge of triangulation. Both are connected and have no cut vertex
by the planar bounds on the pieces. Thus the side minus z is connected
in both layers. So is the singleton z.

A set connected in both layers on the opposite side touches at most
**eight** vertices of a split side. For a split B contract that set
to a terminal in each layer. Write b₁,b₂ for the individual deficits,
with z isolated in the first. The terminal has at most 3 + (b₁ − 3)
neighbors in B minus z in the first layer by Euler's bound, plus
possibly z. It has at most 3 + b₂ neighbors in the second. This totals
at most 4 + b ≤ 8.

## Matching colors

Fix a partition on each side. Match the nine classes on A to those
on B by permitting pairs with no cross edge. A perfect matching gives
a nine-coloring. A Hall failure gives a rectangle of r classes against
10 − r classes with a cross edge for every pair. Each such entry
needs its own edge. With t ≤ 20 the only possibilities, up to exchange,
are 1 by 9 and 2 by 8.

A class is heavy when its vertices have total cross degree at least
eight. The 2 by 8 obstruction needs two heavy classes on its short side.
We use a degree-profile search and two contact-set checks.

1. For every profile, a partition avoiding two heavy classes exists
   apart from the single row-0 case discussed below. To check this,
   choose the first partition as a control. A failing profile has
   exactly two heavy classes there. Enumerate that pair, their exact
   loads from eight upward with sum at most 16 + a, all splits of
   each load between class members, and all multisets of remaining
   contacts up to the budget on the other vertices. Apply the two
   degree bounds above at the two largest entries, using b ≤ 4.
   Trying every partition then yields the table. If the first
   partition already works, that profile needs no enumeration.
2. For two possible contact sets in a side, each of size at most six
   plus that side's deficit and neither containing an eight-clique,
   a **single** partition makes each miss at least one class. The
   missed classes need not agree. A set of size below nine always
   misses a class. A single set misses a vertex, which can be a
   singleton. For larger sets enumerate their masks and intersect
   the sets of successful partitions for every distinct pair.
3. For a contact set X as above and Y contained in X, suppose
   2|Y| + n − |X| ≤ 20 where n is the order of the side receiving
   the contacts. Some partition makes X miss a class and Y miss at
   least two classes. Only |Y| ≥ 8 needs a new check. The program
   enumerates every such nested pair, including equality of sets.

| Row | Profiles blocking first partition | After degree filter | Blocking all | Contact masks of size ≥9 | Mask pairs | Incompatible pairs |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 223,028 | 140,680 | 1 | 51 | 1,275 | 0 |
| 1 | 141,180 | 109,511 | 0 | 204 | 20,706 | 0 |
| 2 | 57,028 | 49,027 | 0 | 0 | 0 | 0 |
| 3 | 276,416 | 231,406 | 0 | 702 | 246,051 | 0 |

The four rows yielded respectively 940, 2,326, 0 and 6,318 nested
pairs. All 9,584 admitted the required partition. Tests check the
contrast between an eight-clique, which cannot miss two classes, and
a set obtained by replacing one vertex, which can. They independently
count the generated degree profiles using stars and bars.

### Hand checks on degree profiles and contact sets

Every nonedge can be a color class. Make one end a singleton and move
the other into its class. Its original class cannot be a singleton
since eight colors do not suffice.

For check 1 suppose every partition has two heavy classes.

* If two vertices have cross degree at least eight, the two-vertex
  bound forces them to be nonadjacent. Pair them. At most four
  contacts remain elsewhere, a contradiction.
* If exactly one vertex has cross degree at least eight, the other
  vertices have at most twelve contacts in total. List their cross
  degrees in decreasing order. Make the first of these vertices a
  singleton. A heavy class away from the high-degree vertex must be a
  pair. Thus the second and third entries sum to at least eight.
  This forces the first three entries all to equal four and all
  later entries to vanish. Exposing each of those three as a singleton
  in turn forces the other two to be a pair. The three would be
  independent, impossible.
* Otherwise expose a vertex of maximum cross degree. Its class is
  light. Two heavy classes elsewhere need sixteen contacts on at most
  four vertices, so the maximum degree is at most four and at least
  four. Equality uses all twenty contacts, five vertices have degree
  four, and the side must be row 0. None of these five vertices can
  be a hub. Otherwise exposing a different one leaves two light
  singleton classes of load four each and only twelve contacts.
  This is exactly the pentagon exception.

For check 2, if the two sets omit a common vertex make it a singleton.
If one set misses a universal vertex, that class is absent in every
partition and we can expose a vertex missed by the other set. This
handles row 0 because any set of at least nine vertices containing
the six hubs also contains two adjacent cycle vertices, creating an
eight-clique. Row 2 has no large masks. In rows 1 and 3 it remains
to consider two nine-element sets X and Z covering the side and both
containing all hubs. The complement of X together with the hubs has
eight vertices, all in Z. Since Z contains no eight-clique, two
vertices outside X are nonadjacent. Give them a class together. X
misses this class, and the nine positions in Z now use at most eight
classes.

For check 3, if |Y| = 8 and |X| ≤ 9, put two nonadjacent members of
Y in the same class. If |Y| ≥ 9 and |X| ≤ 9, the inequality forces
|X| = |Y| = 9 and n = 11. The remaining possibility |X| = 10 also
requires row 0, where the inequality gives |Y| ≤ 9. In either row-0
case X misses a hub. Expose any second vertex outside Y as a singleton.
Now Y misses two classes and X misses at least one.

## Completing the argument

**Each side has an untouched vertex.** On each side choose a partition with an untouched
class and at most one heavy class. If at most eight vertices are touched,
every partition has an untouched class. Otherwise two heavy classes would
consume sixteen edges on at most four vertices, plus at least five more
edges elsewhere, exceeding twenty. We may therefore expose any untouched
vertex as a singleton. These choices defeat both Hall rectangles.

There is one exception to the profile choice. Row 0 has four contacts on
each cycle vertex and none on its hubs. Its twenty contacts force the
opposite side also to be row 0. If both have this profile, only three
classes on each side have contacts, so neither rectangle occurs.
Otherwise fix the opposite partition as above. The only possible
obstruction consists of the two pairs on the pentagon meeting all eight
touched classes opposite. If fewer than eight are touched we are done.
For failure on every pentagon partition, each nonadjacent pair on the
cycle must see those eight classes. The two vertices must then see
complementary four-sets. Every such pair occurs in a partition, but
the nonadjacencies themselves form a five-cycle, on which alternating
complements cannot close.

**All vertices of B are touched.** By symmetry this covers every
remaining case. A must split since a side connected in both layers
would touch at most 6 + b ≤ 10 vertices of B. Make its isolate z a
singleton. No two classes on B can be heavy since at least eleven
vertices there are touched.

If at least nine vertices of A are touched, B must split too by the
eight-vertex contact bound for a split side. Make its isolate a
singleton as well. Each class on either side is contained in a piece
connected in both layers and sees at most eight opposite vertices.
Neither side has two heavy classes. This rules out both rectangles.

Otherwise at most eight vertices of A are touched, so every partition
on A has an untouched class. Write X and Z for the sets of vertices
of B contacted by A minus z and by z respectively. These are contact
sets of connected pieces in both layers, and X ∪ Z is all of B.
Choose a partition on B making each set miss a class by check 2.
No class can reach all nine opposite classes. Also a 2 by 8 rectangle
cannot include z. In that event X and Z would both meet the same
eight classes and both miss the ninth, contradicting full coverage.

Thus the only remaining risk is two heavy classes in A minus z. There
are at most two in total since 24 edges are impossible. If both are
present, d(z) ≤ 4. Let Y be the contacts of the lighter of these
two classes, using total cross degree to break the choice. With
n = |B| we have 2|Y| + n − |X| ≤ t ≤ 20 because z must cover every
vertex outside X. Replace the partition on B by the one from check 3.
Now X still misses a class, Z has size at most four, and Y misses
at least two classes. This excludes the last possible rectangle.

## Controls and limits

A bridge between rows 0 and 1 gives a biplanar positive control. On the
same two inputs, split twelve contacts to row 1 evenly between two
nonadjacent cycle vertices of row 0, retaining the bridge. Making that
pair monochromatic blocks all nine names on row 1 collectively.
Changing the partition succeeds. Moving all twelve contacts to one
vertex forces ten, but violates the one-vertex planar bound. The tests
check both numbers directly. These last two are coloring controls only.

The two-mask and profile checks certify existence of a compatible choice
without enumerating embeddings. No claim is made that each surviving
profile is geometrically feasible. For a construction attempt, a third
piece or a changed internal edge set remains outside this argument.

# Five universal vertices and a pentagonal bipyramid

**Proposed obstruction.** A biplanar graph cannot contain five
pairwise adjacent vertices joined to all vertices of a pentagonal
bipyramid. Here the bipyramid consists of a five-cycle and two apices
u and v each joined to all five rim vertices. Extra edges can be
discarded. This is the last obstruction in the [identification
argument](../PENDANTS.md#first-contradiction-by-identifying-the-two-endpoints).
The proofs use [Tutte's exclusion of a biplanar nine-clique](https://doi.org/10.4153/CMB-1963-026-x).

## Three spokes

Color each edge by its layer, retaining just one copy if repeated.
Three of the spokes at v have one color. Two of their endpoints
i,j are consecutive on the pentagon, since it has no independent
triple. The five universal vertices together with u,i,j form a
clique of size eight. In the chosen layer contract the third spoke
vx onto x, and in the other layer just delete v. The vertex x keeps
its edges to u and to the five universal vertices in the union. It
also inherits vi,vj. This gives a nine-clique. Contractions are
performed within planar layers and parallel edges may be dropped.

## Two disjoint edges suffice

We can delete three rim edges as long as the two left are disjoint.
The fifth rim vertex still sees both apices. This stronger claim has
a separate short proof.

* If the two spokes at some rim vertex x have the same color, keep
  a rim edge ij disjoint from x. Contract vx in that color, retaining
  v in the other layer. The vertex v acquires an edge to u and
  keeps its edges to i,j and the five universal vertices.
* Otherwise the two spokes at every rim vertex have opposite colors.
  If one remaining rim edge xy has vx and vy of opposite colors,
  there is a monochromatic path between v and u through that edge.
  In fact if xy has the color of vx then vx,xy,yu work. Otherwise
  use vy,yx,xu. Contract the first two edges of the path onto v
  in that layer. Retain the other rim edge and the five universal
  vertices. Again this gives nine pairwise adjacent vertices.
* In the remaining case each rim edge has both its endpoints joined
  to v in the same color. One of those edges has a third spoke of
  that color elsewhere. If both pairs have the same color use the
  other pair, and if the colors differ use the fifth vertex with
  the matching pair. Apply the three-spoke argument.

This gives a local restriction of independent interest. For a
five-clique and two more vertices each adjacent to the whole clique,
if at least five further vertices are common neighbors of all seven,
the graph induced by those common neighbors has matching number at
most one. We make no novelty claim.

## Finite check

[The Makoto program](main.mkt) explicitly tries every assignment of
the ten spokes and the retained rim edges to two layers. It keeps
one apex and two consecutive vertices as a triangle together with
the five universal vertices. For each of the other four vertices
as root, in each layer contract its connected component within the
four onto that same root and discard other unused vertices. The
root must then have all three triangle neighbors in the union. Its
five edges to the universal vertices are automatic since both
components include it. No colors of those five edges or of the
edges among the retained vertices are assumed.

The [first output row](expected.txt) counts the number of assignments
with 0 through 10 usable triangles, counting a triangle only once
even when several roots work. Of 32,768 assignments on the full
bipyramid, 480 allow nine choices and 32,288 allow ten. The second
row counts failures of this construction with one rim edge missing
and then with one spoke missing. The latter has 16 failures.
The remaining rows take one rim mask per rotation and reflection
class, with bit i for the edge from i to i+1 modulo five.

| Rim mask | Assignments | No usable triangle |
| ---: | ---: | ---: |
| 0 | 1,024 | 1,024 |
| 1 | 2,048 | 84 |
| 3 | 4,096 | 16 |
| 5 | 4,096 | 0 |
| 7 | 8,192 | 0 |
| 11 | 8,192 | 0 |
| 15 | 16,384 | 0 |
| 31 | 32,768 | 0 |

Mask 5 gives the two disjoint edges. Failures here only show that
the particular contraction test can fail. They do not certify a
planar decomposition. Controls check an absent host edge, empty
graph, monochromatic assignments, disconnected allowed sets and
exchange of layers.

Use the bundled snapshot as in the [study notes](../../learn-prizes/README.md).
The ordinary and sanitizer builds must each match the expected file.

```sh
set -eu
w=$(mktemp -d)
d=examples/learn-earth-moon/bipyramid
seed=${MAKOTO_SEED:-target/toolchain/makoto-seed}
"$seed" < "$d/main.mkt" > "$w/study.c"
for mode in normal sanitized; do
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing
    if [ "$mode" = sanitized ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    cc "$@" -DMAKOTO_TEST "$w/study.c" -o "$w/tests"
    "$w/tests"
    cc "$@" "$w/study.c" -o "$w/program"
    "$w/program" > "$w/output"
    cmp "$w/output" "$d/expected.txt"
done
```

## A sharp bound on neighbors of the eleven-vertex core

Let J consist of a six-clique of hubs joined to a pentagon. In a
biplanar graph **any vertex v outside J has at most nine neighbors
in J**. To attain nine it must miss one hub and one rim vertex.

In fact v cannot see all five rim vertices, irrespective of which
hubs it sees. Choose a layer containing three spokes from v. Two
of their ends i,j must be consecutive, as the pentagon has no
independent triple. In this layer contract the third spoke to its
rim end x and in the other layer delete v. The six hubs and i,j
form an eight-clique in the union. The vertex x keeps all six hub
edges and acquires both xi and xj. This contradicts the impossibility
of a biplanar nine-clique. Moreover if v sees every hub it can see
at most two rim vertices, since an adjacent rim pair would already
give a nine-clique with v and the hubs. Together these restrictions
give the claim, including the equality condition.

### Attainment

Number the pentagon 0 through 4 in order, let 6 through 11 be the
hubs and put v = 5. Join v to 1 through 4 and 7 through 11.
The [forty triangular faces](faces.txt) give two triangulated
spheres, twenty faces each. They share only the edge 0–6. Remove
it in the first layer for an edge partition. There are 50 + 9 = 59
edges in the union. The colors in vertex order are
`0 1 0 1 2 3 3 4 5 6 7 8`. Nine colors are necessary already on J.

The [independent checker](check.mkt) reads only those forty rows.
In each layer it checks distinct faces, a connected graph and a
single cycle in every vertex link. The link degrees give two
faces per edge. Thus the complex is a closed connected surface,
and 12 − 30 + 20 = 2 makes it a sphere. The checker also reconstructs
the required union and intersection and checks both color bounds.
In another immediate restriction, any second vertex outside J
can then see at most seven vertices of J, or six if adjacent to v.
The 13-vertex induced graph allows at most 66 edges and 59 are used.

A [classification of vertices with at least seven core neighbors](CAPACITY.md)
gives all possible lists of these degrees and the edges between the vertices.
All six cases that use the full edge budget have checked constructions.

### Finding the faces

[The search](extend.mkt) starts with the 16 surviving assignments
when the spoke 5–0 is absent. For each of them it exposes one of
the five remaining hubs and tries its 128 layer assignments to the
first seven vertices. On these eight vertices choose five common
roots and contract disjoint connected sets onto them separately
in each layer. A five-clique on those roots would join the other
four hubs to make a forbidden nine-clique. The search keeps 40
or 41 assignments per base case, 648 altogether.

It takes five such hub assignments in sorted order with repetition,
then partitions the ten edges among the five hubs. The layer edge
counts have to be 30 and 29. Filters test for a complete bipartite
graph with parts of size three, local degrees and common neighbors,
and the effect of contractions on triangulations. Finally the
search tries completing the smaller layer by one edge and checking
both surfaces. [Search rows](search.txt) start with the first
layer's base mask and the number of hub options. The next eight
columns are cumulative counts after choosing five options with the
bipartite filter, checking base deficits, filling hub edges with local
tests, checking all deficits, repeating the bipartite test, screening
the full layer, screening both layers and checking the surfaces.
The last row is the sum of option counts. The 168 successes are
search outcomes with possible symmetries. No classification or
exhaustiveness claim is needed for the displayed witness.

Run `sh examples/learn-prizes/check.sh earth-moon` for the full study.
For a quick replay of the witness alone, from the repository root run

```sh
set -eu
w=$(mktemp -d)
d=examples/learn-earth-moon/bipyramid
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$d/check.mkt" > "$w/check.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$w/check.c" -o "$w/check"
"$w/check" < "$d/faces.txt"
sed '$d' "$d/faces.txt" > "$w/short"
if "$w/check" < "$w/short"; then exit 1; fi
```

The complete file gives `spheres=2 edges=59 shared=0-6 colors=9`.
The second invocation should reject the incomplete file.

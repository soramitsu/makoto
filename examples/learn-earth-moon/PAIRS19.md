# Excluding unequal prescribed sets after a triangle-free deletion

**Proposed conditional result.** In the [seven connected cut patterns](SEVEN-WALKS.md),
let |A| = 19 and suppose p in one prescribed eight-set S misses a
member of S. If the complement of A − p is triangle-free, then
**the two prescribed sets coincide**.

We use the earlier [finite reduction](RAINBOW19.md#how-the-two-prescribed-sets-can-differ)
and the [one-leaf conclusion](UNEQUAL19.md). The rest of the
argument is by hand. A separate [Makoto check](unequal19/main.mkt)
tests the new combinatorial step. This does not decide the case of
equal sets or the other kinds of deletion. The result needs independent
review.

## A clique whose deletion leaves a dense graph

Here is the drawing obstruction used below. The two layers are simple,
and their internal edges on either side are disjoint. As in the
[completion argument](CONNECTED.md#why-it-suffices-to-treat-triangulations),
count a cross edge drawn in both layers twice in the edge totals,
but only once for adjacency. There are 22 cross edges with that
multiplicity. The side B contributes 6|B| − 17 edges.

Suppose T is a clique of eight vertices in A, none adjacent to B,
and A − T has at least 48 edges. After deleting T, the two layer
counts sum to at least

```text
48 + 22 + (6|B| − 17) = 6|B| + 53.
```

On the |B|+11 remaining vertices the two planar bounds sum to
6|B|+54. Thus neither layer falls short of its own bound by more
than one edge. **Both layers are connected.** Indeed a disconnected
simple planar graph of order N ≥ 6 has at most 3N−9 edges. Split
it into two nonempty parts without edges across. A singleton leaves
at most 3(N−1)−6 edges. A part of size two contributes at most one
edge besides the bound on the other part. If both parts have at
least three vertices, add their planar bounds.

Every vertex in T has a neighbor outside T. By minimum order the
whole graph has minimum degree at least nine, since a coloring
after deleting a vertex of degree at most eight would extend.
There are only seven other vertices in T. In each layer contract
the connected remainder to a single vertex, giving it the same
name in both layers. Together the resulting planar graphs contain
a nine-clique. This is impossible by
[Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).

## Partitioning the ten vertices away from the cut

Suppose instead that the prescribed sets differ. By the preceding
reductions their common part C is a clique of size seven, and
the sets are C ∪ {p} and C ∪ {z}. The vertices p,z are nonadjacent,
and their unique nonneighbors in C are distinct vertices q,q′
respectively. Put L = {q,q′} and F = C − L. All contacts with
B are among C ∪ {p,z}.

Let R be the common nonneighbors of p,z among the other seventeen
vertices. We have r = |R| equal to five or six, and the only
independent triples of A are p,z together with a member of R.
Write O for the remaining 10−r vertices. We work in the complement
G of A, and write J for G − {p,z}. In particular R and F are
independent in J, and R has no J edge to L.

Each vertex of R has degree **at most seven in J**. In G − p it
has z as an additional neighbor. That graph is triangle-free with
independence number at most eight, since an independent nine in it
would be a clique in A. Thus each of its neighborhoods has size
at most eight. The same bound holds in G − z. Each x in O misses
at most one of p,z in A, so one of the two deletions preserves
its entire G neighborhood. Put u(x) = 8 − deg_G(x) ≥ 0.

Let m count the missing edges in J between R and F, h the number
of edges in J[O], and u the sum of u(x) over O. The
[previous count](UNEQUAL19.md#counting-missing-edges) gives

```text
m + h + u = 9 − r.
```

For completeness, G has 171−97 = 74 edges. Outside O there are
pz, pq, zq′, all 2r edges from p,z to R, and 5r−m edges
between R and F. The other edges number 8(10−r)−u−h by summing
degrees on O and subtracting the internal edges counted twice.
Adding these quantities gives the identity.

### Each vertex of O meets just one of R and F in J

For x in O let i and j count its J neighbors in R and F, and let
s(x) count its neighbors within O. There are at most two G neighbors
of x among p,z,q,q′. Indeed p and z cannot both be neighbors,
and a neighbor p excludes q while a neighbor z excludes q′,
since no triangle of G uses x. Therefore

```text
i+j ≥ 6 − s(x) − u(x) ≥ 6 − (9−r−m) ≥ 2+m.
```

Every pair between the i and j neighbors is missing in J by
triangle-freeness, so ij ≤ m. If both i and j were positive
then i+j ≤ ij+1 ≤ m+1. Hence exactly one is positive.

Partition O accordingly into O_F and O_R, named by the side met in J.
Neither part contains a J edge. Indeed two adjacent vertices x,y
in the same part would have disjoint neighbor sets on that side.
But together they would require at least

```text
12 − s(x) − s(y) − u(x) − u(y) ≥ 12 − (h+1) − u ≥ 7
```

neighbors there. Only the mutual edge can be counted twice in
s(x)+s(y), and neither side has seven vertices.

### Exactly two vertices meet R in J

Put b = |O_R|. The set T = R ∪ O_F is a clique in A of order
10−b. Thus b ≥ 2 or there would already be a nine-clique.
Each internal edge of J[O] has exactly one endpoint in O_R.
Summing the first inequality for i+j over O_R now gives at
least 6b−h−u edges from O_R to R in J.

The degree bound seven on R allows at most 7r−(5r−m) = 2r+m
such edges after accounting for F. Consequently

```text
6b ≤ 2r + m + h + u = r+9 ≤ 15.
```

Thus b = 2. The eight-clique T contains no contact with B.
The eleven vertices in A − T are C, p,z and the two members
of O_R. In G the only possible edges there are pz, pq, zq′
and at most four edges from O_R to L. To see the last restriction,
each vertex of O_R avoids F in G and cannot see p or z in G
since it meets R and would then be in a triangle. The two vertices
avoid each other as well. Hence A − T has at least 55−7 = 48
edges. The drawing obstruction proves the claim.

## Independent finite check of the clique step

The [standalone program](unequal19/main.mkt) starts from the two
distinct leaves and the counts on G. It does not assume the partition
of O or a value of b. In order, the labels are q,q′, five vertices
of F, p,z, then R and O. It uses the following steps.

1. Try omitted-edge masks from R into F in nonincreasing order.
   This only relabels R. All its other adjacencies are fixed or
   will be tried in full. The total number m of omissions is at
   most 9−r.
2. Try every labeled graph on O with h ≤ 9−r−m edges, rejecting
   triangles. Build the G neighborhood of each vertex x of O
   outside O. With shortfall u(x) it must have 8−s(x)−u(x)
   members. Try each division of the remaining shortfall
   9−r−m−h among the vertices. A neighborhood outside O must be
   independent in G, and neighbors inside O cannot share an
   outside neighbor. These conditions prevent all triangles
   using O.
3. Bound full G degrees by nine on R and p,z and eight elsewhere.
   The bounds on p,z use the earlier degree lower bound nine in A
   for unequal prescriptions. For C, one of the deletions of p,z
   preserves the entire neighborhood. Check the symmetric graph
   rows, exact total of 74 edges and the specified triangles.
4. Discard any G with an independent nine. On each remaining graph
   try all 45 ways to keep two of the ten vertices outside
   C ∪ {p,z}. Test whether the other eight form a clique in A.
   Among successful choices count the fewest missing edges on the
   remaining eleven. Failure to find a clique, or a minimum over
   seven, would leave the instance open.

| r | Generated | After excluding a nine-clique | Minimum 5 | Minimum 6 | Minimum 7 | Open |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 4,700 | 3,320 | 1,700 | 1,200 | 420 | 0 |
| 6 | 17,274 | 7,410 | 3,324 | 2,904 | 1,182 | 0 |

The counts can include equivalent labelings. They describe a
relaxation of the original drawing problem. The program does not
check the earlier color argument or the final contractions.

## Reproduction

From the repository root with a self-hosted Makoto seed, run

```sh
set -eu
umask 077
d=$(mktemp -d)
p=examples/learn-earth-moon/unequal19
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$p/main.mkt" > "$d/study.c"
for mode in normal sanitized; do
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing
    if [ "$mode" = sanitized ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    cc "$@" -DMAKOTO_TEST "$d/study.c" -o "$d/tests"
    "$d/tests"
    cc "$@" "$d/study.c" -o "$d/study"
    "$d/study" > "$d/$mode"
    cmp "$d/$mode" "$p/expected.txt"
done
```

Both builds passed the controls and matched the
[reference output](unequal19/expected.txt). A six-member R
fixture starts with six missing edges after deletion. Mutations
test the boundary at seven, rejection at eight, absence of an
eight-clique among the ten vertices and creation of a nine-clique.
The mutations test the individual predicates and need not satisfy
all the hypotheses of the original graph.

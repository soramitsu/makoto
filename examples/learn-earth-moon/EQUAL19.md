# A surviving independent triple after deleting a contact

**Proposed conditional result.** Take a minimum-order counterexample
with the [seven connected cut patterns](SEVEN-WALKS.md) and |A| = 19.
Let p be an endpoint of a missing edge in either prescribed eight-set.
Then **A − p still contains an independent triple**. This leaves open
the case where triples survive all these deletions. The proposed
order bound for these cuts stays at 38. The proof combines earlier
reductions, finite enumeration and arguments about the two embeddings.
It needs outside review.

## Assumptions and notation

Suppose instead that the complement D of A − p is triangle-free.
Write S for the prescribed set containing the missing edge, W for
the other set. The [matching and color reductions](RAINBOW19.md)
and [unequal-set arguments](UNEQUAL19.md) followed by the
[clique obstruction](PAIRS19.md) imply W = S. We use the following
necessary conditions.

* C = S − {p} is a seven-clique in A. Put d = deg_A(p), X = N_A(p),
  Y = V(D) − X and Q = C ∩ Y. Then 8 ≤ d ≤ 12, |E(D)| = 56+d and
  k = |Q| ≥ 1, with k = 1 at d = 8. Every vertex of Q is isolated
  in D[Y] and D[Y] has an edge. D has no independent nine and D[X]
  has no independent eight. These would give a nine-clique in A.
* The two full layers are simple triangulations. Edges internal to
  A or B occur only once. Cross edges count once per layer for edge
  totals. There are 97 edges in A, 6|B|−17 in B and 22 across. B
  is connected in each layer. Every vertex has at least nine distinct
  neighbors in the union by minimality.
* The contacts of A with B are exactly S. Each of the eight classes
  has one contact because W = S. A single position contributes at
  most four edges by the table of runs and the B triangle. A pair
  contributes two edges or, for the gap pair, three. At least one
  pair is mixed, none lies entirely in layer one. Thus layer one
  has at least four distinct contacts and layer two has five.

## Deleting an eight-clique

For an independent eight T in D define

```text
t = |T ∩ C|
s = sum over u in T of deg_D(u) + |Y ∩ T| − 4t.
```

The complement of A has 171−97 = 74 edges. Deleting T removes
exactly the sum of the D degrees plus |Y ∩ T| of them, as T has
no internal complement edge. Thus on the remaining eleven A
vertices there are s+4t−19 edges. At least 22−4t cross edges
remain. The two layers together retain at least 6|B|+s−14 edges,
against a combined planar maximum of 6|B|+54.

**If s ≥ 64, the total deficit is at most four.** On N = |B|+11
vertices a disconnected simple planar graph loses at least three
edges from 3N−6. A split with both parts of size at least two
costs at least five, using one edge for a part of size two and
the usual planar bound on larger parts. Thus at most one layer
is disconnected, and there it has just one isolated vertex and
a connected remainder.

In each layer contract the large remaining component to one common
label and discard any isolated vertex of the remainder. Each member
of T had at least two distinct external neighbors since its degree
is at least nine. At least one incidence survives the possible
discard in one layer. The resulting two planar graphs cover a
nine-clique, impossible by
[Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).
The column for s ≥ 66 records the weaker test requiring connectivity
in both layers by edge count alone.

## Finite reduction

The [Makoto enumeration](equal19/main.mkt) regenerates D with
at least 64 edges using the [degree-eight method](RUNS19.md#exhaustive-list-of-complements).
Here are the completeness details.

1. Every neighborhood in D is independent, so the maximum degree is
   at most eight and averaging forces an eight. Fix such a vertex,
   its independent neighborhood I and the other nine vertices H.
   An independent set in H has size at most seven since we can add
   the fixed vertex. Summing degrees on H gives |E(D)| ≤ 80−|E(H)|.
   Generate triangle-free H with at most 16 edges. Within the first
   remaining group of vertices with identical previous adjacency
   bits, put one of maximum H degree next. Split each current group
   with neighbors first. Every H admits this ordering.
2. Assign the eight I-to-H rows in order of nonincreasing size,
   breaking ties by mask order and allowing repetitions. These
   are independent subsets of H. Prune by remaining degree capacity
   and maximum row size. Every independent subset U of H must touch
   at least |U| rows or U together with untouched I vertices would
   contain an independent nine. This also suffices, as an independent
   set using the fixed vertex can otherwise use only H.
3. List all independent eights by increasing vertex index. The
   storage limit has an explicit assertion before writing. No
   overflow or graph with more than 68 edges was encountered.
   Choose an isolate of D[Y] and then 17−d of its nonneighbors.
   Equal open neighborhoods can be exchanged, so use the first
   members of each such group. No contact has yet been marked.
   Reject an edgeless D[Y] or an independent eight in D[X].
4. Try every independent seven C avoiding the nonisolated vertices
   of D[Y], with the k restrictions above. Compute the maximum s.
   When it falls below 64 the program must reconstruct every row
   of D in the form below or stop with an assertion failure.

The [output](equal19/expected.txt) counts representations, including
repeated labelings and choices of isolate. It has 202,630, 25,718,
2,660, 198 and 9 graph representations at 64 through 68 edges
respectively. Seventeen placements survive the score test.

There is a unique z in Y − Q with no D neighbor in C. Put
Z = (C − Q) ∪ {z} and R = Y − (Q ∪ {z}). For any chosen q in Q
put V = N_D(q) ∩ N_D(z) and F = N_D(q) − V. The five sets partition
D. Its edges are exactly all pairs between successive parts around
**Q, V, Z, R, F, Q**. Thus in A each part is a clique, successive
parts have no edges between them and all other parts are joined
completely. In A the neighbors of p are V, F and Z − {z}.

| Q | V | Z | R | F | Placements |
|--:|--:|--:|--:|--:|--:|
| 3 | 2 | 5 | 5 | 3 | 3 |
| 4 | 5 | 4 | 3 | 2 | 2 |
| 5 | 2 | 3 | 3 | 5 | 3 |
| 5 | 3 | 3 | 3 | 4 | 3 |
| 5 | 4 | 3 | 3 | 3 | 3 |
| 5 | 5 | 3 | 3 | 2 | 3 |

## Four or five vertices in Q

Now take the eight-clique T = {p} ∪ V ∪ F and write H = A − T.
Here H consists of cliques Q ∪ Z and Q ∪ R, with no Z–R edge.
In each layer i the remainder H ∪ B has a main component containing
B. Let Mᵢ be the vertices of H outside it. Each main component
contains at least three H contacts since only p was removed from S.

Some vertex of T misses both main components in their respective
layers, or contracting them gives the forbidden nine-clique.
This vertex cannot be p since p meets B. A missed vertex of V
has all of R as its external neighbors, one of F has all of Z.
The corresponding clique lies in M₁ ∪ M₂. It lies entirely in one
Mᵢ since vertices in the two exclusive parts cannot be adjacent
in either layer.

Split H at this Mᵢ. Each side has size at least three. Every edge
of H across the split lies in the other layer j. Three vertices
of Q on either side would force a complete bipartite K₃,₃ there.
This excludes k = 5 and splits four vertices of Q two apiece.
Neither Z nor R can split, since one vertex of a split clique on
each side together with the two Q vertices there gives the same
K₃,₃. The main side needs Z to supply a third contact. Thus Mᵢ
consists of two Q vertices and R, and the missed vertex belongs
to V.

The forced edges in j connect all of H. The two Q vertices in Mᵢ
see both opposite Q vertices and all Z, and the opposite Q vertices
see all R. This component meets B. Hence the missed vertex sees
all R in i. Some r in R sees a Q vertex of Mᵢ in i, since otherwise
all Q–R edges lie in j, impossible. The only possible neighbors of
r are Q, V and its two R mates. The cyclic order of neighbors in
a full triangulation needs both mates to separate Q from V when
both occur, because Q and V are anticomplete. Therefore both
mate edges at r lie in i. No R vertex now has two mate edges in
j, where every R vertex sees Q. None can see V in j. All R–V
edges lie in i, again forcing K₃,₃.

## Three vertices in Q

The two vertices of V have only each other and the two blocks R
and F ∪ {p} as neighbors. The blocks have sizes five and four,
with no edges between them. In either full triangulation the
cyclic link of a V vertex remains connected upon removing its
mate if present. Hence it sees at most one block in that layer.
It must see one entire block in one layer and the other entire
block in the other. The two assignments agree because the edge
joining the mates has a common facial neighbor in its layer.

In the layer without the mate edge the two vertices see exactly
the same n ≥ 4 neighbors. One link gives a cycle on these n
vertices. This cycle and the two sets of spokes give 3n edges on
n+2 vertices, a triangulated bipyramid in the inherited sphere
embedding. Every face contains a pole, since the cycle has length
at least four. Other vertices of the full layer exist. In a face
axy containing extra vertices, with pole a, consider the triangular
face incident to ax on its inside in the full layer. Its third
vertex cannot be y, which would leave that side empty. This adds
a new neighbor to a, impossible. This eliminates the last form.

## Reproduction

From the repository root with a self-hosted Makoto seed, run

```sh
set -eu
umask 077
d=$(mktemp -d)
p=examples/learn-earth-moon/equal19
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

The ordinary and sanitized runs matched the reference output.
The controls include the three-vertex Q form, changed Y membership,
a damaged edge, the score boundary, the contact cost and an eight
destroyed by a single edge. They check the finite predicates. The
contractions, cyclic links and earlier cut reductions are hand
arguments. A next test is to classify triples avoiding p by which
other contacts they use and whether two such triples are disjoint.

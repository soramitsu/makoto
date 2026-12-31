# An independent triple survives every single deletion on A

**Proposed conditional result.** Suppose A has order nineteen in a
minimum-order counterexample with one of the
[seven connected 22-edge cuts](SEVEN-WALKS.md). For **every** vertex
h of A there is an independent triple avoiding h. Equivalently, the
complement of A has no single vertex meeting all its triangles.
This extends the [endpoint result](EQUAL19.md). The proposed order
bound of 38 for these cuts stays unchanged. Independent expert
review of the earlier reductions and this argument is still needed.

## Necessary conditions

Suppose D, the complement of A − h, is triangle-free. Write
d = deg_A(h), X = N_A(h), Y = V(D) − X and E = |E(D)| = 56+d.
Fix either prescribed eight-set S. There is a missing edge f = ij
of A on S. By the endpoint result h cannot be an endpoint of **any**
such edge. Thus f is a D edge. If h belongs to S then S − {h}
is contained in X.

As in the [matching reduction](RAINBOW19.md#coloring-by-pairs), D
has no independent nine and D[X] has no independent eight. Every
D edge belongs to some perfect matching, since d ≥ 7 gives E ≥ 63,
above the [threshold of 62](MORE-TRIPLES.md#simultaneous-chords).
Every nine-coloring of A is a perfect matching of D with h added
to one pair inside Y. Conversely any such choice gives a coloring.
Call a D edge *usable* if it occurs in a matching with a Y pair.
Every D edge inside Y is usable. For any other edge g we can try
each disjoint Y pair and test for a perfect matching of the remaining
fourteen vertices.

No usable edge joins two members of S, since their colors are
distinct in every nine-coloring. In particular f cannot lie inside Y.
Some edge of D[Y] is disjoint from f. Indeed independent triples in
A consist of h and a Y pair. If an endpoint of f lies in Y, use
the endpoint result to avoid that endpoint. Otherwise any such
triple suffices.

When d ≤ 8 a perfect matching containing f must already contain a
Y pair by counting, a contradiction. At d = 9 the same holds for
f inside X. Thus at d = 9 orient f with i in Y and j in X.
Here **i need not be isolated** in D[Y], since h may be outside S.

## Testing one missing edge at a time

The [Makoto program](all19/main.mkt) regenerates every D up to the
labeling choices in the [degree-eight enumeration](EQUAL19.md#finite-reduction)
with threshold 65. It tests both orientations at E = 65 and just
one thereafter. For each f it builds a graph of forbidden pairs
in Y. Include f itself and precisely the disjoint D edges that
can occur with f in a perfect matching. Other edges meeting f
are allowed. If there is no disjoint D edge left available, skip
the marking. Enumerate every independent set of size 74−E in the
forbidden graph subject to the orientation constraint above. Retain
sets containing a D edge disjoint from f and with no independent
eight in D[X].

Discard any vertex outside f with a usable edge to either endpoint.
On the surviving vertices form the graph of usable edges.

* If h is outside S, six more members of S must be independent
  in this graph.
* If h is inside S, both endpoints must be in X and five more
  members must be independent in the induced graph on X.

Matching recursion tries every partner of the first available
vertex. Cache hits require the full remaining mask to agree and
the cache is local to D. The independent-set searches use increasing
indices and remove neighbors of each selected vertex.

## A contraction entirely inside A

Take an independent eight T in D. With G the complement of A, write

```text
b(T) = sum of deg_D(v) over T + |T ∩ Y| = sum of deg_G(v) over T.
```

There are 74 edges in G. Since T is independent in G, exactly b(T)
are lost on removing T. The eleven vertices of J = A − T have
55−74+b(T) = b(T)−19 edges. If b(T) ≥ 69 this is at least 50.
The combined planar bound is 54. Hence the
[component argument](EQUAL19.md#deleting-an-eight-clique) applies
to J alone. At most one layer has an isolated vertex outside its
large component and otherwise both are connected.

Each vertex of T has D degree at most eight by triangle-freeness
and the independence bound. Its G degree is at most nine, so its
degree in A is at least nine. It sees at least two vertices of J
in A itself. Contracting the large components of J to a common
label preserves at least one such adjacency for each member of T.
Together with the eight-clique this gives a biplanar nine-clique,
contrary to [Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).
No cross-edge count or identification of the second prescribed set
is needed at this step.

## Results

The [reference output](all19/expected.txt) counts representations,
including repetitions. Columns for h inside or outside S count
placements satisfying the indicated existence test. Each placement
may have several choices of S.

| E | Graphs | Placements | Outside | Inside | Minimum of max b(T) | Open |
|--:|--:|--:|--:|--:|--:|--:|
| 65 | 25,718 | 59,480 | 2,002 | 0 | 69 | 0 |
| 66 | 2,660 | 26,747 | 2,452 | 0 | 69 | 0 |
| 67 | 198 | 1,292 | 697 | 0 | 69 | 0 |
| 68 | 9 | 0 | 0 | 0 | — | 0 |

No larger graph occurs. Every one of the 5,151 remaining placements
admits the contraction. Zero in the program's minimum column denotes
an empty pool. The code lists all independent eights using increasing
indices, with an assertion before each store. Controls exercise
both matching outcomes on a six-cycle, an actual degree-ten placement,
a Y pair meeting f and the boundary between sums 68 and 69.

## Reproduction

From the repository root with a self-hosted Makoto seed, run

```sh
set -eu
umask 077
d=$(mktemp -d)
p=examples/learn-earth-moon/all19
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

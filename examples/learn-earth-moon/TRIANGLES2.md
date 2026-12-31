# Checking the case of two disjoint triangles

**Lemma.** Let G be a simple graph on thirteen vertices with at least
34 edges, maximum degree at most six and independence number at most
six. If a largest family of vertex-disjoint triangles has size two,
then G admits a partition into at most six cliques.

This is a finite check independent of the [hand argument](TRIANGLES2-HAND.md).
The [three-triangle lemma](TRIANGLES3.md) covers larger families.
In the [order-sixteen reduction](FIFTEEN.md#restrictions-at-order-sixteen)
suppose the nine-chromatic vertex-critical graph J on fifteen vertices
has 70 or 71 edges and its complement has at least two isolates.
Delete two such isolates to form G. Then G has 35 or 34 edges and
maximum degree at most six, since J has minimum degree at least eight.
Seven independent vertices of G together with the two isolates would
be a nine-clique in J, impossible by criticality. A partition as in
the lemma, together with two singleton classes, would eight-color J.
Thus exactly two disjoint triangles as a maximum family is impossible.

## The remaining seven vertices

Fix disjoint triangles T and U. The graph M on the other seven
vertices is triangle-free. We can assume its matching number is at
most two. Otherwise three pairs, a singleton, T and U give six classes.
Let m count its edges and let k count edges between the triangles.
For a triangle X let d(X) be the sum of six minus the degree over
its three vertices. Each triangle has at most fifteen incident edges,
counting internal edges once. More precisely,

```text
|E(G)| = m + 30 − d(T) − d(U) − k.
```

Thus m ≥ 4. Each triangle vertex has at most four neighbors in M.
For X equal to T or U the combined loss from twelve such contacts
is d(X) + k ≤ m − 4.

There are two possibilities for M.

* If M is nonbipartite, its shortest odd cycle has length five by
  triangle-freeness and the matching bound. This cycle has no chord.
  Any other edge could be matched along with two cycle edges avoiding
  its endpoints. Hence M consists of a five-cycle and two isolates.
* Otherwise the bipartite matching theorem gives a vertex cover of
  size at most two. Enlarge it to two vertices if needed. Label them
  5 and 6. Among the independent vertices 0 through 4, let a touch
  only 5, b touch only 6, and c touch both. The rest touch neither.
  Swap the cover vertices so a ≥ b and order these four groups as
  listed. Let d indicate the edge 56. Then a+b+c ≤ 5,
  m = a+b+2c+d and cd = 0 by triangle-freeness. Each choice satisfying
  these restrictions and m ≥ 4 is included.

## Finite check

The [Makoto program](triangles2/main.mkt) uses vertex sets as bit
masks, with bit 0 the least significant. It starts with each M above.
A **half** specifies the three neighbor sets of a single triangle in
M. The triangle is interchangeable with its relabelings, so its three
seven-bit masks may be sorted in nondecreasing numerical order.

1. Enumerate these triples with at most four bits in each mask and
   combined loss at most m − 4. Form the ten-vertex graph consisting
   of M and that triangle. Discard graphs with degree above six,
   two disjoint triangles, or a partition into at most five cliques.
   The other triangle would extend the latter two configurations to
   three disjoint triangles or a partition into six cliques in G.
2. Choose an ordered pair of retained halves from the same M. For
   the first half only, impose an additional symmetry restriction.
   Among relabelings of M permuting vertices with equal open
   neighborhoods, and all orders of the first triangle, take the
   lexicographically least mask triple. For vertices i < j with equal
   neighborhoods, the first mask distinguishing them must contain i.
   Swapping i and j otherwise lowers that mask and fixes all preceding
   masks. The test `canonical` enforces just this necessary condition.
   Such a permutation preserves M. The second triangle's masks may
   always be sorted anew and face no column restriction.
3. Combine the halves, placing T at 7–9 and U at 10–12. An independent
   six-set in M must touch every triangle vertex. For each independent
   five-set in M, every untouched vertex of T must be adjacent to every
   untouched vertex of U. Otherwise we obtain an independent seven.
   Add all these forced edges. Check the degree bound and discard any
   graph now admitting a partition into at most six cliques. That
   partition persists under every further edge addition.
4. Try all 512 masks of additional edges between the two triangles,
   rejecting overlaps with forced edges, degrees above six and totals
   below 34. Check every completion for a partition into at most six
   cliques. No criticality test or upper bound of 35 edges is used.

The partition recursion `cover` chooses the first remaining vertex
and enumerates all subsets of its remaining neighbors that form a
clique, including the empty choice. It removes that class and decreases
the class budget by one. This includes the class of that vertex in
every possible partition. The recursion `packing` lists triangles by
their largest vertex and the adjacent pairs among its lower neighbors.
It starts the largest vertex at 7 since M is triangle-free. Removing
the three vertices and repeating tests disjointness.

## Results

In the [expected output](triangles2/expected.txt), type 0 is the
five-cycle case. The other types are decimal abcd with leading zeros
omitted. Counts refer to descriptions and can include isomorphic
graphs. The 35 rows have the following totals.

| Column | Descriptions retained | Count |
| --- | --- | ---: |
| halves | Sorted triples passing contact bounds | 1,969,891 |
| degrees | Ten-vertex degree bound | 1,419,300 |
| packing | No two disjoint triangles in the half | 119,906 |
| partition | No five-clique partition in the half | 36,644 |
| first | Eligible as the first half after symmetry reduction | 4,243 |
| pairs | Combined halves passing forced-edge and degree checks | 2,631,973 |
| partial | No six-clique partition after forced edges | 237 |
| completed | Completions meeting edge and degree bounds | 20 |
| unresolved | Completions without a six-clique partition | **0** |

The 237 partial descriptions split into 214 with M the complete
bipartite graph on parts of sizes two and five, and 23 with one
edge missing from that graph. All twenty completions came from
the former group. All had the required partition, proving the lemma
subject to the finite check.

The unit controls compare `cover` with direct complement coloring
on all 1,024 labeled five-vertex graphs for budgets zero through five.
They also test forced edges, a violated six-set condition, disjoint
triangles and a thirteen-vertex partial graph rejected by both partition
methods. Its unique completion meeting the bounds admits a partition
checked explicitly as well as by both methods.

## Replay

From the repository root, using the self-hosted Makoto compiler and
an empty output directory, run the following.

```sh
src=examples/learn-earth-moon/triangles2
out=$(mktemp -d)
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$src/main.mkt" > "$out/study.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$out/study.c" -o "$out/test"
"$out/test"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$out/study.c" -o "$out/run"
"$out/run" > "$out/results"
cmp "$src/expected.txt" "$out/results"
```

The local run used `target/learn-prizes/makoto-seed`. The tests also
passed with address and undefined-behavior sanitizers, and that run
reproduced the entire output.

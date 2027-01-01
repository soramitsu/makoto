# The equality case at fifteen by enumeration

In the order-19 case of the [seven connected cuts](SEVEN-WALKS.md),
suppose A has an independent four and every two independent triples
in A meet. This [Makoto computation](cycle15/main.mkt) and a separate
[hand argument](MATCH-FIFTEEN.md) both exclude exactly fifteen triples.
Both depend on earlier structural deductions. Neither settles Earth–Moon.

## Shared assumptions

Work in the complement G of A. Use the [reduction](FIFTEEN-A.md)
at fifteen, including its bound on singles. C is a triangle of labels.
The triangle-free graph F = G − C consists of an independent eight M
and eight other vertices R, called rows. Three members of M see all
labels, the other five see two each. Of the rows, s see one label,
where 0 ≤ s ≤ 5, and the others see none. Adjacent vertices of F see
disjoint sets of labels. Require e(F) = 52−s and α(G) ≤ 8. Each
label has degree at most 11 in G since A has minimum degree seven.
The five-cycle count is diagnostic. We impose no cycle requirement.

Call an edge usable when its ends belong to one part of a partition
into nine cliques. The prescribed eight-set S contains an edge but
no usable edge. Showing **every** edge usable eliminates the case
without guessing S.

## Covering the possibilities

Write H = F[R], with b edges. Neighborhoods in F have size at most
eight by independence. For a vertex with a label, its label can join
its neighborhood, so its degree is at most seven. Then

```text
52−s+b = Σ over rows deg_F(r) ≤ 64−s.
```

Thus b ≤ 12. If H were empty the eight rows would have to see every
label, else they and the unseen label would be independent. Three
singles seeing different labels miss at least 3·3 + 5·2 = 19 edges
to M, more than the 12+s available.

1. Generate nonempty triangle-free H. Adjacency to earlier vertices
   partitions the unused vertices into ordered cells. Take a vertex
   of maximum degree in the first cell. Within each remaining cell
   put its neighbors first. This can always be done by relabelling.
   A column in M sees an independent set of H, so require b + 8α(H)
   ≥ 47. Of 940 generated graphs, 374 pass. Counts can include repeats.
2. Give each row a nonempty eight-bit mask of neighbors in M. An
   empty row could join M. Adjacent rows have disjoint masks. Among
   columns identical on earlier rows require new neighbors to occupy
   low bits first. For rows with identical neighborhoods in H require
   nondecreasing masks. The lexicographically least tuple of integer
   masks under such row and column permutations satisfies both rules.
   Swapping an inversion would decrease its first differing mask.
3. Charge each row a cost of 8−deg_F(r). Reject negative costs. Then
   b plus the sum of costs must be 12+s. Some s positive-cost rows
   together use at most five columns since singles miss full columns.
   For every independent row subset U require at least |U| neighboring
   columns, else U and its nonneighbors in M give an independent nine.
   This suffices for α(F) ≤ 8.

## Certifying usability

A perfect matching in the cut together with C gives nine cliques.
A matching of size seven also works when the two exposed vertices
together see all labels. Distribute the labels between them, assigning
a desired contact first. Different edges can use different partitions.

After deleting one row, `single` tests Hall's condition on the cut
for each possible deleted column. A deficient row set fails at once.
A deleted column must avoid every tight neighborhood. For two deleted
rows and columns, `pairs` additionally forbids deleting both columns
from a neighborhood of size |U|+1. Larger neighborhoods can lose two
columns safely. Test all remaining row subsets, including adjacent rows.

Each surviving cut has a perfect matching. This handles C and all
single contacts, since removing the matched edge of a single exposes
a double seeing its other two labels. For every choice of three full
columns leaving enough eligible singles the fast check asks for
three kinds of witnesses.

* Fix each edge of H with six cut pairs, leaving two columns exposed,
  one full.
* Fix each cut edge outside every perfect matching with six other
  cut pairs, leaving a row and a full column exposed.
* Expose each column with another full column by using some edge of H
  and six cut pairs. This handles its contacts.

If any witness is missing, enumerate the s single rows and the labels
omitted by doubles, naming labels in order of first occurrence. Each
single's nonempty cut mask forces its only possible label. Reject
adjacent singles sharing a label, a label degree above 11 or an
independent eight avoiding a label. For the rest recursively pair
the first remaining vertex of F with each available neighbor, caching
results by vertex subset. Test all exposed pairs covering C and all
fixed edges disjoint from them, also allowing a perfect matching with
no exposed pair. Check all edges of G for coverage.

## Results and controls

The [complete output](cycle15/expected.txt) counts representations
after the independence test, choices needing the full search, and
assignments entering and passing the last label tests.

| s | Cuts | Full searches | Assignments | Admissible | Missing an edge witness |
|---:|---:|---:|---:|---:|---:|
| 0 | 6,550 | 5,885 | 241,285 | 1,080 | 0 |
| 1 | 23,973 | 12,160 | 486,745 | 11,923 | 0 |
| 2 | 26,199 | 871 | 11,174 | 7,363 | 0 |
| 3 | 2,204 | 14 | 15 | 1 | 0 |
| 4 | 224 | 0 | 0 | 0 | 0 |
| 5 | 56 | 0 | 0 | 0 | 0 |
| **Total** | **59,206** | **18,930** | **739,219** | **20,367** | **0** |

The counters for a missing cut matching and a surviving prescribed
set are also zero. The tests compare all 64 one-pair and 784 two-pair
deletions with direct recursion on each of four matrices, including
a Hall failure. A concrete graph exercises the fast and full checks.
Ordinary and address/undefined-behavior sanitizer runs agreed.

From the project root after building the seed, use a fresh directory.

```sh
set -eu
umask 077
d=$(mktemp -d)
p=examples/learn-earth-moon/cycle15
seed=${MAKOTO_SEED:-target/toolchain/makoto-seed}
"$seed" < "$p/main.mkt" > "$d/graph.c"
set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing
cc "$@" -DMAKOTO_TEST "$d/graph.c" -o "$d/tests"
"$d/tests"
cc "$@" "$d/graph.c" -o "$d/graph"
"$d/graph" > "$d/report"
cmp "$d/report" "$p/expected.txt"
```

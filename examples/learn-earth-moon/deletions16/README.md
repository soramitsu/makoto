# Matching six blanks after an edge deletion

This [Makoto check](main.mkt) covers the [edge cases at k = 5 or
6](../SIXTEEN-NOTES.md#an-edge-at-k--5-or-6) when D is independent
and contains no full vertex. It assumes the draft's matching
decomposition, label structure, degree bounds, independence bound
and e(F) + s = 53. It does not test the other deletion cases or
establish the original cut reductions.

## Counting before searching

Let I be D when k = 6. For k = 5 adjoin to D a row endpoint of the
edge Y. At least one endpoint is a row since M is independent.
In either case I is an independent eight without full vertices.
It must see all three labels because α(G) ≤ 8.

Suppose I contains d doubles, u singles and B = 8−d−u blanks.
Outside I there are d+1 rows and n = 7−d members of M. Let b count
edges between those rows and let m count absent edges from those
members of M to the B blanks. Count edges touching the outside rows
first, then edges from the outside members of M to I. Only doubles
can see singles among those members of M. We obtain

```text
2d+u ≥ 3
53+b ≤ 8(d+1) + u + min(4B + 7(3−d), nB + (3−d)u − m).
```

The code exhausts these integer ranges. Only d = 1 or 2, B = 6,
b ≤ 1, m ≤ 3−d survive. At most u+d+1 = 3 vertices can be singles,
so e(F) ≥ 50. The other endpoint of Y at k = 5 sees exactly one
vertex of I, so cannot belong to M given this bound on m.

## Relaxed cuts

Write t for the number of M endpoints of the deleted edge. There
are r = d+1−(2−t)−(6−k) rows in L. Skip negative r. Enumerate every
r-by-six incidence matrix from these rows to the blanks. Let a count
its entries equal to one. Use the upper bound

```text
e(F) ≤ 7(7−d) + 1 + E + (6−k) + 2r + a.
```

The first terms count all edges at outside members of M and at
most one edge between outside rows. For two deleted rows E = 8,
since neighbors in I are disjoint by triangle-freeness. For one
deleted row E = 2+(3−d), since it misses every blank adjacent to
the deleted M vertex. The remaining terms allow the other endpoint
of Y its one neighbor, and every row of L both contacted vertices
of I as well as its chosen blanks.

At k = 5 this bound never exceeds 48. At k = 6 the program completes
the cut from L to the six blanks by deleting every subset of up to
3−d edges from the other 6−r rows of the matrix. This allows all
actual cuts, plus others. For each cut it searches for a bijection
recursively and compares against Hall's condition on all 63 nonempty
subsets. A bijection exposes the **two contacted vertices together**,
so these vertices can take the three labels in the partition using
the deleted edge.

The [table](expected.txt) counts labelled matrices, including matrices
that cannot come from graphs. At k = 6, 3,822 of 134,875 matrices
fail the matching test. The greatest edge bound among failures is 49.
All 70,357 matrices with bound at least 50 have a matching. At k = 5
matching columns are unused. Zero denotes an empty maximum. Tests
include a nontrivial Hall obstruction and 25 failing matrices that
would survive if their bound increased by one.

## Replay

From the repository root with a built seed, run the following.

```sh
set -eu
umask 077
p=examples/learn-earth-moon/deletions16
d=$(mktemp -d)
seed=${MAKOTO_SEED:-target/toolchain/makoto-seed}
"$seed" < "$p/main.mkt" > "$d/main.c"
set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing
for mode in normal sanitized; do
    if [ "$mode" = sanitized ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    cc "$@" -DMAKOTO_TEST "$d/main.c" -o "$d/tests"
    "$d/tests"
    cc "$@" "$d/main.c" -o "$d/study"
    "$d/study" > "$d/$mode.txt"
    cmp "$p/expected.txt" "$d/$mode.txt"
done
```

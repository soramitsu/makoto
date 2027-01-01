# Replaying the 38-vertex discovery

These are the two original local Makoto searches for the
[prescribed-color counterexample](../SMALL.md). The independent
[checker](../small/main.mkt) verifies the selected pair of patches,
the planar embeddings and both colorings. Its conclusion needs only the
witness. The search counts below can include equivalent placements.

Run from the repository root with the self-hosted seed.

```sh
umask 077
work=$(mktemp -d)
src=examples/learn-earth-moon/discovery
export MAKOTO_SEED="${MAKOTO_SEED:-$PWD/target/toolchain/makoto-seed}"
sh toolchain/maintainer/reference-input.sh "$src/main.mkt" "$work/first" -- > "$work/first.in"
"$MAKOTO_SEED" < "$work/first.in" > "$work/first.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$work/first.c" -o "$work/census"
"$work/census" > "$work/patches.txt"
cmp "$work/patches.txt" "$src/patches.txt"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$work/first.c" -o "$work/tests"
"$work/tests"
sh toolchain/maintainer/reference-input.sh "$src/find.mkt" "$work/second" -- > "$work/second.in"
"$MAKOTO_SEED" < "$work/second.in" > "$work/second.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$work/second.c" -o "$work/search-host"
"$work/search-host" > "$work/host.txt"
cmp "$work/host.txt" "$src/host.txt"
```

[main.mkt](main.mkt) grows triangulations from a tetrahedron by vertex
splits. Each 144-byte table stores the third vertex of a face on oriented
edge i–j at index 12i+j, with 12 for an absent edge. It compares full
adjacency keys under rooted traversals in both directions.

The first eight lines of [patches.txt](patches.txt) give the counts for
orders 5 through 12, ending at 7,595. In the remaining indexed rows,
0–6 count terminal edges, eligible choices, omitted five-cycles, cycles
passing the common-neighbor filter, assignments to the quadrangle,
assignments passing the degree and triangle checks, and the 24 surviving
the final triangle filter. Rows 7–18 and 19–32 give the selected first
and second adjacency masks. Rows 33–46 repeat the last second patch.

[find.mkt](find.mkt) reads the current line layout of [best.json](../best.json)
using a 4 KiB buffer. [host.txt](host.txt) records its two input adjacency
tables, the four quadrangle vertices and two edge endpoints, then the
prescribed colors. Patch vertices 0–9 become 28–37. The other vertices
map in order to 0, 14 in the first layer and 0, 9, 1, 21 in the second.
Remove 0–1 from the second layer after merging the two copies of that
temporary diagonal. See the [global edges and faces](../small/witness.txt).

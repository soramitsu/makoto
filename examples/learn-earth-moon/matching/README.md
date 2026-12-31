# A prescribed edge of the six-vertex subgraph

Let H be a triangle-free factor-critical graph with nine vertices
and sixteen edges. Let U be an independent triple. Suppose R = H − U
has independence number at most three. Then **each edge of R belongs
to a matching of size four whose exposed vertex lies in U**.

The neighbors of each u in U form an independent set in R. There are
at most three of them and at least two, since otherwise deleting the
sole neighbor would leave an isolated vertex. Hence R has at least
seven edges.

If R is nonbipartite, it contains an induced five-cycle. The sixth
vertex must see two nonadjacent vertices of the cycle, and no more.
Thus R has seven edges and consists of a five-cycle with one vertex
duplicated. Every independent triple in R contains both twins and one
of the other two vertices avoiding both. Each u needs such a triple.
Deleting one twin forces the three U vertices to consume the other
twin and these two vertices. The two remaining vertices are the
twins' common neighbors, which are nonadjacent. This contradicts
factor-criticality.

Consequently R has two parts A,B of size three, with at most two
missing edges. Some u in U must see both parts, as H cannot be bipartite.

* With just one missing edge, the mixed neighborhood is precisely its
  two ends. The other two U vertices have three neighbors each, hence
  whole parts, one of each by deleting u. Given any R-edge take a
  disjoint second edge from the remaining 2×2 block. Match the two
  remaining vertices to the respective whole-part vertices of U.
* With two missing edges every U vertex has three neighbors. For a
  mixed neighborhood to exist the missing edges must share an end x
  in A, after swapping parts if needed. Let y,z in B be their other
  ends and let c be the third element of B. The mixed neighborhood is
  {x,y,z}. Some U vertex sees all of A, since otherwise deleting x
  would force U entirely onto B, leaving two unmatched vertices in A.
  Given an R-edge, take a disjoint second edge through c if c is free.
  If c was already used, take any remaining element of A other than x
  and join it to y or z. One element of A and one of {y,z} now remain.
  Send them respectively to the whole-A and mixed vertices of U.

The exhaustive check used all labeled graphs on R with the three U
neighborhoods in nondecreasing order. It found 450 admissible cases,
equivalent to 2,160 fully labeled graphs with the designated U. Every
one of the 3,240 R-edges and all 6,750 four-sets passed both checks.

This was a separate check of a possible fixed-partition argument at
order thirteen. Its assumptions on U and R are additional restrictions.
The proof in [STRUCTURE.md](../STRUCTURE.md) instead allows recoloring
on both sides and does not require this lemma. No claim of novelty
is made for either argument.

Run from the repository or bundle root using the pinned seed.

```sh
umask 077
work=$(mktemp -d)
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < examples/learn-earth-moon/matching/main.mkt > "$work/main.c"
cc -std=c11 -O2 -DMAKOTO_TEST "$work/main.c" -o "$work/test"
"$work/test"
cc -std=c11 -O2 "$work/main.c" -o "$work/main"
"$work/main"
```

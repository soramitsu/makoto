# Critical deletions on a split side of order eighteen

**Proposed reduction.** In the [four separate-edge cases](SEPARATE.md),
suppose |A| = 18 and write D = A − {y,h}. Every induced vertex-minimal
nine-chromatic J in D has order fifteen or sixteen. At
sixteen, **D must have 75 edges and y,h must each have degree
eight in A**. The last assertion combines a matching argument and a
[finite calculation](split18/main.mkt). The follow-on arguments
exclude [sixteen](EQUALITY18.md) and [fifteen](MIDDLE18.md).

## The deletion

Use the [two alternatives](SEPARATE.md#consequences-for-every-a-coloring)
and the [degree bounds](SEPARATE.md#what-equality-would-require).
There are 91 edges on A. The vertices y,h are nonadjacent of
degrees at least seven and eight respectively. D needs nine colors
and has at most 76 edges. Its minimum degree is at least seven
except possibly at l, where it is at least six. These facts come
from the recolorings and contact counts and are independent of
the order in that earlier argument.

For j = |J| and s = 16−j, add at least 7s−1−s(s−1)/2 edges for
the other vertices when s > 0. The [critical bounds](RAINBOW18.md#critical-deletions)
at j = 12,13,14 give respective totals of 77,78,77, all too large.
The next argument excludes j = 11.

## Excluding eleven

Suppose J is the [join of a six-clique and a pentagon](CORE11.md)
on eleven vertices. Call the six universal vertices hubs. Put
W = D − J and r = |W ∩ F|. At most 26 edges of D touch W, since
J has 50 edges. All F corners have degree at least eight in D.
Indeed in construction 1 with t = x and a chosen lower corner f,
recoloring f alone destroys both alternatives. The other two
corners cannot share the color of h, and y avoids f₂.
For f₂ use the degree bound already proved using construction 2.
The F corners lose neither y nor h in D. So the five vertices
of W cost at least 35−1+r−10 = 24+r edges. Thus r ≤ 2 and at
least one F corner is in J.

Write L for the number of edges from y,h to J. Since every
vertex of W has degree at least eight in A, counting edges
incident to W gives

```text
L ≤ 91 − 50 − (40 − 10) = 11.
```

We will extend colorings of J with prescribed colors on y,h.
Repeatedly remove a vertex of W having at most eight possible
forbidden colors from its remaining neighbors and any explicit
avoidances, then color in reverse. This works if removal empties W.
When at most two colors besides those from D need to be avoided
at each vertex, a stuck set of k vertices has degrees at least
seven in the remaining D. For 1 ≤ k ≤ 4 this would require at
least

```text
7k − k(k−1)/2 + 7(5−k) − 1 − (5−k)(4−k)/2 ≥ 28
```

edges touching W in D. The second term group uses the original
degrees of the removed vertices, counting all edges from them
to the stuck vertices there. This exceeds 26.

First every vertex in J outside F must see at least one of y,h.
Otherwise expose it alone in its color by criticality, assign
that color to both y,h and forbid it everywhere on W. All five
cannot be stuck since this would cost at least 5·8−10 = 30 edges
of D touching W. This extension violates both alternatives,
since neither h nor y shares its color with an F corner. Hence

```text
L ≥ 8 + r.
```

Next suppose a hub outside F misses one of y,h. Give that vertex
the hub color and the other vertex the color of an F corner in J.
If possible choose a lower corner. Both chosen colors can be
singletons simultaneously in J by criticality and universality.
Force x to avoid the color of h if x is in W. In J this is
automatic since x is neither an F corner nor a hub, being
nonadjacent to a corner in J. Thus the first alternative fails,
as y and h have different colors.

If f₂ is in J and a lower corner was chosen, f₂ already avoids
the color of y. Otherwise, when needed, require one of f₂,m
in W to avoid that color. If both are in J they cannot both
share a singleton color. This extra restriction can be needed
only when r ≥ 1. These conditions prevent the second alternative.
Each vertex of W still avoids at most the two colors on y,h
besides its neighbors in D. If all five vertices were stuck,
their degree sum in A would be at least 45 minus the number of
extra restrictions, hence at least 44 for r = 0 and 43 otherwise.
As above this would give L ≤ 7 for r = 0 and L ≤ 8 otherwise,
contradictions. This proves that every hub outside F sees both
y and h.

The lower bound on L therefore increases by at least 6−(3−r)
for these twice-counted hubs, giving L ≥ 11+2r. Thus r = 0
and all three corners of F must be hubs. But now assign h the
color of f₂ and y that of f₀. These are singleton colors in J.
Again x need only avoid the color of h, and f₂ already differs
from y. The same extension works, the last contradiction.

## Sixteen vertices

At j = 16 expose x in J as a singleton color, by eight-coloring
its deletion. Give h this color. If y has degree seven it has at
least two choices, so it can avoid the color of m. Neither required
alternative holds. Thus d(y) ≥ 8 and D has at most 75 edges.

Suppose for the rest of the argument that j = 16 and D has at most
74 edges. Its complement is [triangle-free](TRIANGLE18.md#a-critical-graph-on-sixteen-vertices).
By the [structure argument](STRUCTURE.md#structure-of-one-side)
it consists of a single isolate and a factor-critical component H
of order fifteen. To see the component sizes, a maximum matching
has seven edges and can expose any specified vertex by criticality.
The odd factor-critical components thus number two. If neither
were trivial they would have sizes at least five and the odd-cycle
edge bounds would give at most 5 + 26 or 10 + 17 edges, below 46.
The isolate is called the hub. Write E for the number of edges
of H. Its maximum degree is at most seven by criticality. We have

```text
46 ≤ E = 120 − (91 − d(y) − d(h)) ≤ 50.
```

## Restrictions from the drawings

The separate edge xy can move in the first layer. Thus x or y
can be joined to any specified vertex of the first main part
without losing biplanarity. Place the edge near that vertex in
one of its incident faces. Either endpoint can instead be joined
to all three corners of F at once by placing it inside F, then
putting the other endpoint alongside it. These drawings only test
for a forbidden [nine-clique](GENERAL.md#cut-bounds). We do not
assume further coloring constraints on the augmented graphs.

In H, x is adjacent to all three vertices of F and m is adjacent
to f₂ by the forced triples, so the five vertices are outside the
hub. Both y and h see the hub in A. Otherwise expose f₀ in J,
give one of y,h the hub color it can use and the other the
singleton color of f₀. Neither alternative holds. Write

* F ∪ P for the nonneighbors of h in J, with x in P,
* F ∪ Q for the nonneighbors of y in J, with m in Q.

Here F,P,Q are pairwise disjoint. A common nonneighbor outside F
could be exposed as a singleton and both y and h could join its
color, again violating both alternatives. Put P′ = P − {x} and
Q′ = Q − {m}. Since |P| = 13−d(h) and |Q| = 13−d(y),

```text
|P′| + |Q′| = 53−E,        |P′|, |Q′| ≤ 4.
```

Every independent seven I in H forms an eight-clique with the
hub in A. Hence I meets F ∪ P. It meets F ∪ Q at least twice
and meets Q itself by the one-edge and three-edge augmentations
at y. Similarly if x is outside I it has at least two H neighbors
in I and at least one there outside F. The graph H has no
independent eight.

## An edge in H and an exposed vertex

Fix an edge ab in H and put M = H − {a,b}. It has at least
46−13 = 33 edges, maximum degree at most seven and minimum degree
at least one. Indeed H has no leaf by factor-criticality and no
vertex can lose both neighbors a,b. At equality a,b each had
degree seven, so their twelve other neighbors are distinct and
at most one vertex of M still has degree seven. A perfect matching
of H − a minus the edge at b gives a six-edge matching in M.

Either M is factor-critical or, as in the
[smaller matching argument](CORE15.md#the-odd-components),
a largest deletion of s vertices leaving s+1 odd components
is nonempty, leaves no even component and has each odd component
factor-critical. These assertions follow by the Berge–Tutte formula.
The six-edge matching bounds the excess of odd components by one.
An even component would allow deleting one more vertex. In an odd
component failing factor-criticality, delete a vertex whose removal
precludes a perfect matching, then t more leaving at least t+2 odd
components. This enlarges the deletion by t+1 while increasing the
odd count by at least t+1. The same reasoning in M gives nonemptiness.

Every nontrivial odd component has order at least five and is
nonbipartite. Use the shortest-odd-cycle bounds 5,10,17,26 at
orders 5,7,9,11 respectively. We have s ≤ 6.

* For s = 1 the orders are 5,7 or 1,11. The former gives at
  most 22 edges including the deleted vertex. The latter gives
  at most 33 and equality would need six independent neighbors
  in the order-eleven component. Deleting a vertex outside such
  a six-set would leave too few partners for a perfect matching.
* For s = 2,3 the respective maxima are 14+17 and 21+10, both
  below 33. For s = 4 the maximum is 28+5 and equality requires
  four vertices of degree seven, impossible. For s = 5 six odd
  components on eight vertices would include a component of
  order three.

Thus s = 6 and the deletion set Z leaves an independent seven I.
Any matching of six matches Z into I. For a set of k vertices of
Z with at most k neighbors in I, the edges away from the remaining
6−k vertices lie on at most 2k nonisolated vertices. Hence Mantel's
bound gives

```text
|E(M)| ≤ 7(6−k) + k².
```

For k = 2,3,4,5 these bounds are 32,30,30,32. For k = 6 every
member of I has a neighbor by minimum degree. Thus after any
one deletion in I, Hall's condition for Z can fail only on a
singleton. At most one vertex u in Z has just one neighbor w
in I, by the k = 2 bound. Every member of I except possibly w
can therefore be exposed by a matching of six. In the exceptional
case uw is in every six-edge matching and I − {w} plus u is
another independent seven.

## Which edges can be used

We claim that in H

1. the only edges inside F ∪ P are the three edges from x to F,
2. the only edge inside F ∪ Q is mf₂.

First fix ab in F ∪ P. We can include it in a seven-edge matching
of H exposing a vertex in F ∪ Q. If M is factor-critical choose
any vertex there outside a,b. Otherwise the independent seven I
meets F ∪ Q at least twice, so some member can be exposed. Restore
ab to obtain seven pairs and a singleton on H. Together with the
hub these are nine colors on J. Assign h the color of ab and y
the singleton on H. Since y cannot share both f₂ and m, ab must
be x with an F corner.

Next fix ab in F ∪ Q. If a vertex of F ∪ P can be exposed, assign
h its singleton color and y the color of ab. The first alternative
is impossible, so ab must be mf₂. Otherwise we must be in the
exceptional case with I meeting F ∪ P only at w. The second
independent seven I − {w} plus u must also meet F ∪ P, so u is
there too. Thus uw is an edge inside F ∪ P and by the first
claim consists of x and an F corner. One of the two independent
sevens contains the F corner and excludes x. The only H neighbor
of x there is that corner. This violates the augmentation condition
at x. This proves both claims.

## Finite check

The [Makoto enumeration](split18/main.mkt) uses a shortest odd
cycle of H. It must have length five. At length k ≥ 7 each outside
vertex has at most two contacts, or some odd gap and two such
contacts give a shorter odd cycle. The bound
`k + 2(15−k) + ⌊(15−k)²/4⌋` is then at most 39.

The remaining ten vertices have at least 21 edges. If bipartite
their parts must be five and five. With a smaller part of size
s ≤ 4 the degree bound would give at most 5 + 7s + 2(10−s) ≤ 45
edges overall. Give each vertex a mask of up to two independent
cycle positions, sorting within the parts and ordering the two
minimum masks. Relative to fifty edges, charge one for each
absent cycle contact below two and each omitted edge between the
parts. Shared cycle contacts require an omission. Try all further
subsets of omissions up to the remaining budget.

If nonbipartite the ten have at most 21 edges by the same cycle
bound, requiring equality. Thus they contain a second pentagon
with two contacts each from the other five, which themselves
induce a triangle-free six-edge graph, necessarily K₂,₃ by Mantel
equality. All ten vertices have two contacts on the first pentagon.
Label each by the unique vertex of that pentagon with those same
neighbors. Adjacent vertices have consecutive labels by
triangle-freeness. The second pentagon maps to a closed five-step
walk on the first and so copies it up to rotation and reflection.
Each of the last five vertices must therefore see the same two
labels on both pentagons. Enumerate their labels in sorted order
on each part of K₂,₃.

For each graph description check degrees two through seven and
recursively generate all independent sevens, rejecting an independent
eight. Try all x, all triples F among its neighbors, and any m
meeting exactly one member of F, which serves as f₂. The pool of
vertices for P′,Q′ consists of those away from x,F with no H
neighbor in F. Check both induced-edge restrictions and the tests
on all independent sevens. The bound |Q′| ≤ 4 follows from
|P′| + 4 ≥ 53−E and the exact sum test. The search need not verify
factor-criticality of every generated description.

| Outside the first pentagon | Degree filter | Independent-set filter | Choices of x,F before m | Survivors |
| --- | ---: | ---: | ---: | ---: |
| Nonbipartite | 25 | 25 | 0 | 0 |
| Bipartite | 851,555 | 851,555 | 2,175,050 | 0 |

The third count already requires enough pool vertices and the
tests involving x. Counts include repeated isomorphic descriptions.
The [expected output](split18/expected.txt) has the nonbipartite
row first. From the repository root with a self-hosted seed the
following commands repeat the test and the comparison.

```sh
work=$(mktemp -d)
sh toolchain/maintainer/reference-input.sh examples/learn-earth-moon/split18/main.mkt \
  "$work/src" -- > "$work/input"
target/toolchain/makoto-seed < "$work/input" > "$work/app.c"
cc -std=c11 -O2 -fwrapv -DMAKOTO_TEST "$work/app.c" -o "$work/tests"
"$work/tests"
cc -std=c11 -O2 -fwrapv "$work/app.c" -o "$work/check"
"$work/check" > "$work/actual"
cmp "$work/actual" examples/learn-earth-moon/split18/expected.txt
```

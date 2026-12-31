# One high vertex on the eighteen-vertex side

**Proposed reduction.** Take the [one-high case](SEVEN-OUTSIDE.md#one-high-vertex)
under the [seven connected cut hypotheses](SEVEN-WALKS.md).
Then the specified eight-set S consists of all six low vertices,
the high vertex t and one vertex c of J. The other specified
eight-set W equals S. The number of vertices of J missed by t
is between two and four. This hand argument needs independent
review. In particular, the [two-high enumeration](core11pair/main.mkt)
does not check it.

## Costs of the six low vertices

Use J for the eleven-vertex join of six hubs and a pentagon, H for
J plus t, and L for the six vertices of A outside H. Let M be the
nonneighbors of t in J, and put m = |M|. The earlier argument gives
1 ≤ m ≤ 4. Write C = S ∩ J. We use the following conclusions there.

* The set S contains t. All its missing edges run from t to low
  vertices, and at least one such edge is missing.
* The vertices of S ∩ L all see C. Each sees t or every member
  of M. Also t sees C, so C and M are disjoint.
* Every low vertex has degree at least seven in A, and each
  outside S has degree at least eight.

Write a = |L − S|. Then |C| = a+1 and 0 ≤ a ≤ 5. Exactly
91−50−(11−m) = 30+m edges of A touch L. Separate them into
three disjoint groups.

1. Edges incident to L − S cost at least 8a−a(a−1)/2.
2. The clique on S ∩ L costs (6−a)(5−a)/2.
3. Edges from S ∩ L to H cost at least (6−a)(a+2)+(m−1).
   Each low vertex here sees all of C and at least one vertex
   outside C in H. At least one sees all m members of M.

Subtracting m−1 from both sides leaves a budget of 31.

| a | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum required after subtracting m−1 | 27 | 33 | 37 | 39 | 39 | 37 |

Thus a = 0. The six low vertices form a clique in S, and C consists
of a single vertex c. All six see c.

## When t misses just one vertex

If m = 1, the missed vertex h is a hub. Otherwise t sees all six
hubs and two consecutive pentagon vertices, completing a forbidden
nine-clique. The two layers induced by H on twelve vertices have
60 edges in total. They are edge-disjoint and each meets its
simple planar bound of 30. Thus both are triangulations.

In each layer H − c contains a path from t to h by connectivity
after deleting one vertex. Keep this path, S and its edges, all
edges from h to L, and the contacts of S with B. Discard other
vertices of H along with extra edges at interior path vertices.
Contract the path onto t in each layer. Every low vertex now sees
t in the union, since each originally saw t or h. The remaining
eight vertices of A therefore form a clique. Contracting the
connected B in both layers gives a biplanar nine-clique, impossible
by [Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).
This uses the [same contraction](CORE11.md#a-vertex-with-many-neighbors-in-j)
as the smaller case and requires no assumption about W.

## Equality of the prescribed sets

Now 2 ≤ m ≤ 4. Some vertex of L has degree seven in A.
Indeed the degree sum on L is 30+m+15 = 45+m.
A low vertex missing t has degree at least 5+1+m = 6+m.
If the other five all had degree at least eight, the sum
would be at least 46+m.

For any coloring of H with the nine available colors we may extend
while avoiding any one specified color throughout L. Remove a
degree-seven vertex first. The [removal argument](SEVEN-OUTSIDE.md#extending-from-h)
now applies. A stuck set of two through five low vertices costs
at least 37 edges, exceeding 30+m, and a lone vertex has at most
seven neighbors in H. Reinsert in reverse, also avoiding the
specified color.

If any member of W ∩ H has a color different from those of c
and t, avoid that color on L. This violates the required equality
of the two eight-color palettes. Hence W ∩ H uses just the colors
of c and t in every H coloring. It has at least two vertices, since
|L| = 6, and they all receive distinct colors. Thus it has exactly
two and W contains all of L.

There is a coloring in which t can change color while J stays fixed.
For m = 4 it has only seven neighbors in J. For m = 3 its eight
neighbors cannot form a clique, and we can make a nonadjacent
pair among them share a color by [criticality](EIGHT18.md).
For m = 2 at least one missed vertex is a hub by the nine-clique
obstruction. Expose the other missed vertex as a singleton in J.
The missed hub also has its own color, giving two choices for t.
Thus t must belong to W. Expose c as a singleton in J and color t,
which sees c. Only c can be the second vertex of W ∩ H. We have W = S.

## Inputs to the drawing argument

Let X = J − {c} and let d count the low vertices missing t.
Only S can touch B. The missing edges in S are the d edges of
a star at t. The vertex t sees exactly 10−m vertices of X and the
d leaves must all see M. The number of further edges from L to X is

```text
30+m − 15 − 6 − (6−d) − dm = 4 − (d−1)(m−1).
```

Here the subtractions count the clique, the edges to c, those to
t and the required edges to M. This restricts d to at most 5, 3
or 2 for m = 2, 3 or 4 respectively. The [drawing argument](PENDANTS.md)
proposes to exclude the resulting configurations.

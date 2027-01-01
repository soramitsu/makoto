# An extra vertex of degree nine

**Proposed lemma.** Let B be biplanar on sixteen vertices with
80 edges. Suppose v has degree nine and J = B − v is vertex-critical
nine-chromatic. Then no fixed set S of nine vertices of B takes nine
distinct colors in every proper nine-coloring.

This checks the 71-edge case of
[the order-sixteen reduction](FIFTEEN.md#restrictions-at-order-sixteen)
even when the complement of J has a triangle. It needs only one
prescribed set. A separate observation below uses both sets from
the separate-edge argument.

## Consequences of criticality

Call such a set S rainbow and suppose it exists. Write T for the six
nonneighbors of v in J and C for its nine neighbors. Any specified
vertex of J can be a singleton color, by eight-coloring its deletion.
Any two nonadjacent vertices of J can receive the same color by
exposing one as a singleton and moving the other to that color.

If v belongs to S, then T avoids S. Indeed expose any t in T and
give v its color. Now S − v lies in C. A nonadjacent pair there
could receive one color in J. Then C would use at most eight colors,
so a color would remain for v. This contradicts the rainbow property.
Thus S would be a nine-clique, impossible by
[Tutte's biplanar obstruction](https://doi.org/10.4153/CMB-1963-026-x).

Hence v lies outside S. Each t in T must belong to S. When exposed
as a singleton and joined by v, its color would otherwise be absent
from S. Moreover T is a clique in J. For a nonadjacent pair there,
expose one, move the other to its color and give v that color as
well. This would repeat a color on S. The previous argument on C
also shows that S ∩ C is a clique.

## A matching avoiding one specified vertex

Let D be the complement of J. It has 105 − 71 = 34 edges.
We use just the [isolated-vertex argument](SPLIT-A.md#isolated-vertices)
of the complement bound. Here is why its conclusions needed below
hold at 34 edges.

* A component with edges must save at least two colors in an optimal
  clique partition of D, relative to singleton classes. Indeed each
  component is critical for its clique partition number by additivity,
  and its maximum degree is at most its saving by the minimum-degree
  bound for its critical complement. A connected component saving
  one would therefore be a single edge and fail criticality. The
  total saving is six. Two or more components with edges would give
  maximum degree at most four and at most thirty edges.
* In the sole component L containing edges, every nonempty independent
  set I has more than |I| neighbors. Otherwise take a smallest
  violation with neighborhood N. Hall's condition holds for matching
  N into I. Indeed if a subset U of N had fewer than |U| neighbors
  in I, removing those neighbors from I would leave a smaller
  nonempty violation with neighborhood contained in N − U. Deleting
  the nonempty set N reduces the clique partition number. All of I
  then occupy singleton classes, so restoring N along the matching
  uses no extra class, a contradiction.
* If D had at most one isolate, L would have order n = 14 or 15
  and matching number at most six. As in the linked table,
  [Berge–Tutte](STRUCTURE.md#structure-of-one-side) gives a deletion
  of s vertices leaving at least s + n − 12 odd components. Here
  s ≥ 1 by connectivity. At most s − 1 of these are singletons
  by the strict neighborhood inequality. The table bounds the edge
  count by at most 33, using maximum degree six on the removed
  vertices. This already contradicts 34.

Thus D has at least two isolates. Call two of them hubs. Neither
lies in T. Otherwise every coloring of J extends by assigning the
hub's singleton color to v. Then any nonadjacent pair in S could
receive one color and S would have to be a nine-clique. The hubs
are therefore universal in B and both must belong to S, since their
colors occur nowhere else.

Delete these two hubs from D, leaving G on thirteen vertices.
The six vertices T form an independent set in G, and every vertex
of T lies in L by the preceding hub argument. Put X = V(G) − T.
It has seven vertices, exactly one of which, say b, belongs to S.
There must be an edge xy of G inside X − b. Otherwise those six
vertices form a clique in B adjacent to both hubs and v, giving
a nine-clique.

Every nonempty subset of T has strictly more neighbors than its
size, all in X. Even after discarding x, Hall's theorem gives a
perfect matching between T and X − x. Remove the edge pairing y
to a vertex t of T and insert xy. This gives six disjoint pairs
of G, leaving t exposed. In particular b is still paired with a
member of T. In J give each pair a color, t a singleton color and
the hubs two more colors. Assign v the color of t. This proper
nine-coloring repeats a color on S at b and its partner, proving
the lemma.

## When two rainbow sets are prescribed

Keep the same critical deletion J, now allowing v to have degree
nine **or ten**. In the
[four surviving rows](SEPARATE.md#a-rainbow-set-and-three-exclusions),
the [two rainbow sets](SEPARATE.md#a-second-rainbow-set) both
contain the disjoint union of {w}, X and V in that note's notation.
Indeed w belongs to P, X is contained in Y, and V is contained in U.
Their shared subset has size 1 + g + e, respectively 6, 5, 6 and 5.
Each set therefore has at most four vertices outside the other.

The singleton argument shows that a rainbow set containing v must
avoid T, while one omitting v must contain T. If v belonged to
exactly one of the sets, the other would have at least |T| ≥ 5
vertices outside it. Thus v belongs to both sets or to neither.
This restriction alone does not exclude degree ten.

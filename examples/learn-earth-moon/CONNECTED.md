# A density bound for cuts connected in both layers

**Proposed theorem.** Let G have the fewest vertices among finite simple
biplanar graphs that cannot be colored with nine colors. Fix a partition
of the edges into planar layers. Partition the vertices into A and B,
each of order at least two, such that each side induces a connected
graph in each layer. Set

```text
a = 6|A| − 12 − |E(A)|,     b = 6|B| − 12 − |E(B)|.
```

It is impossible to have **a ≤ 5 and b ≤ 4**, or the reverse. Thus if
one side has at least 6n − 16 edges on its n vertices, the other
has at most 6m − 18 on its m vertices. The previous
[unrestricted cut result](CUT.md) gives 6m − 17 without the four
connectivity hypotheses.

This is a structural restriction on a hypothetical smallest
counterexample. Neither its existence nor the Earth–Moon problem
is settled here. The argument is a hand proof under internal review.
There is no claim of novelty.

## Why it suffices to treat triangulations

Each side originally has order at least four since it has two disjoint
spanning trees. Under the supposed deficit bounds the orders are at
least ten by the complete graph bound. Enlarge each planar layer
independently on its original vertex set to a simple triangulation.
This can be done by adding edges up to a maximal simple planar graph.
For example a cut vertex would allow an edge between successive
neighbors in different components of its deletion, and a face of
length at least four with a simple boundary would admit a missing
diagonal. Two alternating diagonals cannot both be present on the
other side of the boundary.

A new edge may already be present in the other layer. In this argument
**count the two copies separately for edge bounds and positions**.
For coloring, take their simple union, which is biplanar and still
has no nine-coloring. Every smaller biplanar graph is nine-colorable
by the original minimality. This also holds for all auxiliary graphs
after repeated adjacencies are discarded. The original side orders
and four connectivity assumptions persist.

From here let a,b be the new deficits computed by subtracting the
two internal layer counts with multiplicity. Neither increases.
They are sums of nonnegative planar deficits aᵢ and bᵢ. Write t
for the number of cross edges with multiplicity. Then

```text
t = 12 + a + b ≤ 21.
```

The connected arguments in the linked proofs use only simplicity
within each layer. A meeting of two classes takes at least one
cross edge, even if other meetings have two copies. A class of load
two that meets two colors has two distinct neighbors. Every use of
planarity or a facial walk below is in one simple layer at a time.

## The possible failures of matching

Contract each side to a terminal in both layers in turn, discarding
loops and duplicate edges. As in [the terminal argument](CUT.md#two-terminal-contractions),
we obtain nine-colorings on the two sides with at most eight active
classes apiece. An active class has an endpoint of a cross edge.
A perfect matching between classes with no joining edge would color
the whole graph. Hall's theorem and the bound on t leave only
two-by-eight and, at t = 21, three-by-seven rectangles of meetings,
in either orientation.

At t = 21 both deficits are at most five, so the
[three-by-seven argument](CUT.md#the-first-21-edge-case) excludes
either orientation. For the remaining obstruction rename the sides
so eight classes of A all meet the same two classes of B. Hence the
ordered deficits satisfy either a ≤ 5, b ≤ 4 or a ≤ 4, b ≤ 5.

Freeze the A partition. In **every** nine-coloring of B two classes
must still meet all eight active A classes. Each active A class has
load between two and 21 − 14 = 7. Together with the inactive class
this excludes all other obstructions except a possible three-by-seven
at t = 21. That would use every edge and require exactly three or
seven active A classes.

Let rᵢ count classes using one boundary position in total, in layer i.
The [position count and star argument](CUT.md#counting-boundary-positions)
now give

```text
10 − a ≤ r₁ + r₂,     rᵢ ≤ max(2, floor((3 + bᵢ)/2)).
```

The proof of the star bound needs only the just-established property
of the frozen partition. It makes no further use of t ≤ 20.

## Exhausting the ordered deficits

If b ≤ 2 the upper bounds sum to at most four. If b is three or four
they sum to at most five. If b = 5 they sum to at most six. Thus the
only possibilities after ordering the layers are the following.

| a | b | (b₁,b₂) | (r₁,r₂) | Exclusion |
| ---: | ---: | --- | --- | --- |
| 5 | 3 | (3,0) | (3,2) | Six-position walk |
| 5 | 4 | (3,1) | (3,2) | Six-position walk |
| 5 | 4 | (4,0) | (3,2) | Seven-position walk |
| 4 | 5 | (5,0) | (4,2) | Eight-position walk |

In each row the position count is tight. Every other active class
uses exactly two positions. All boundary positions are used.

* **Six positions.** Apply the [six-position proof](BOUNDARY.md)
  and [reverse coloring](BOUNDARY.md#reversing-the-argument). That
  proof is written with b₂ = 1. For b₂ = 0 the second B walk is a
  triangle. Its three steps force at least one of the two selected
  positions to have load two. Both must see those two B endpoints
  by the star argument. One uses the edge between them and the other
  must use the other two steps. All additional second-layer positions
  therefore have load one, just as in the proof with b₂ = 1. The
  first-layer reasoning needs only b₁ = 3, and the bound on remaining
  edges in the reverse coloring only improves at t = 20.
* **Seven positions.** The three single-position classes in the first
  layer have loads at least three. They use at least six of the seven
  steps of the opposite walk. Loads 3,3,4 are excluded by the
  [seven-position reduction](FOUR.md). For loads 3,3,3 the remaining
  step closes the three consecutive runs into a walk of length seven.
  The [heptagon lemma](HEPTAGON.md) gives a coloring of B with at most
  one color common to the three runs. This contradicts the frozen
  partition. The argument does not require any assumption about
  the class at the unused step.
* **Eight positions.** The [reverse orientation proof](REVERSE.md)
  treats four single-position classes in layer one and two in layer
  two. It forces a length-six facial walk on just four vertices in
  the second layer of A, which is impossible at this order.

This exhausts the matching failures and proves the proposed bound.

## Remaining boundary of the argument

If one of the four induced layers is disconnected, contracting it to
a single terminal may lose planarity. The table does not cover that
case. For higher deficits a new matching obstruction or additional
positions can also invalidate the count. The finite heptagon check
tests only its stated local lemma.

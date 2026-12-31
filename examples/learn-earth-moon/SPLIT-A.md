# The fifteen-vertex critical core on A

Take the hypotheses and notation of [the separate-edge study](SEPARATE.md).
Suppose |A| = 17. Then J = A − {y,h} is a vertex-critical nine-chromatic
graph on fifteen vertices with at most 69 edges. In particular its
complement D has at least 36 edges and maximum degree at most six.

## A complement bound

We first prove that **D is triangle-free**. The argument in this
section only requires the criticality, order, chromatic number and
edge bound just stated. A clique of order s in D saves s−1 colors.
Disjoint cliques cannot save seven altogether.

### Isolated vertices

There is just one component of D containing edges. Indeed the minimum
numbers of cliques in partitions add over components, as do savings.
Each component is critical for its own partition number, in the sense
that deleting any vertex reduces this number by one. Its maximum
degree is at most its savings, since in the complementary graph a
vertex of degree below the chromatic number minus one could be
colored greedily after deletion. An edge component cannot have savings
one. It would then be a single edge and fail criticality. With two or
more edge components the maximum degree would therefore be at most
four, giving at most thirty edges.

Write L for the edge component. Every nonempty independent set I in L
has strictly more than |I| neighbors. Otherwise choose such an I
violating the assertion with least size. There is a matching of its
neighborhood N into I. Indeed if a subset U of N had fewer than |U|
neighbors in I, discarding those neighbors from I would leave a
smaller nonempty violation. Apply Hall's theorem. In any clique
partition after deleting N, each vertex of I forms a singleton.
Restoring N along the matching uses no further class, contrary to
criticality.

Suppose D has at most one isolate. Then L has order n = 14 or 15
and matching number at most six. By the [Berge–Tutte formula](STRUCTURE.md#structure-of-one-side)
there is a set of s vertices whose removal leaves at least
s + n − 12 odd components. Here s is positive by connectivity.
At most s−1 of the components are singletons by the preceding
neighborhood inequality. At least n−11 odd components have order
at least three. This gives s ≤ 3 for n = 14 and s ≤ 2 for n = 15.
The following bounds allow up to six incident edges per removed
vertex and complete graphs on the remaining components.

| n | s | Component sizes maximizing the bound | Maximum edges |
|---:|---:|---|---:|
| 14 | 1 | 7,3,3 | 33 |
| 14 | 2 | 5,3,3,1 | 28 |
| 14 | 3 | 3,3,3,1,1 | 27 |
| 15 | 1 | 5,3,3,3 | 25 |
| 15 | 2 | 3,3,3,3,1 | 24 |

For these upper bounds one can allocate the required components
their minimum sizes, then put all remaining vertices into one largest
component. This contradicts 36 edges.

Discard two isolates and denote the thirteen-vertex graph left by G.
It still has at least 36 edges. An independent set of seven in G
would give a nine-clique in J including the discarded vertices.
This is impossible in a vertex-critical graph of larger order.

### Three disjoint triangles

Suppose G has three disjoint triangles. The other four vertices I are
independent since the triangles save six. In each triangle at least
one vertex has no neighbor in I. Otherwise assign each of the three
vertices to a neighboring singleton class of I. Several can use the
same class since they are mutually adjacent. With the other triangles
this saves seven colors.

There are at least eighteen edges from I to the triangles. Indeed,
twice the edge count is at least 72, and the nine triangle vertices
contribute at most 54 to the degree sum. Designate one vertex in each
triangle with no neighbor in I. Among the six other vertices, at most
six incidences with I are missing out of 24.

First suppose the remaining six all have neighbors in I. Two designated
vertices must be adjacent since otherwise they and the third together
with I give an independent seven. Pair two adjacent designated vertices.
Keep the third triangle as a class. The four remaining vertices in
the first two triangles could join classes of I if we could split I
into two labeled pairs, each meeting both neighbor sets of its assigned
triangle. This would give six classes on G, impossible.

There are six such splits. A vertex with d neighbors in I prevents
at most 4−d of them, since for d = 1,2,3,4 the respective counts
are 3,1,0,0. Thus all six missing incidences must be in the two
triangles in question. In particular every triangle vertex has
degree six by equality in the degree count. In the third triangle
the two vertices with neighbors in I already have degree six from
I and their triangle. Each of the paired designated vertices needs
four neighbors outside its triangle, so must also be adjacent to
the third designated vertex. The same argument now applies to each
of the three pairs of designated vertices. It forces no missing
incidences in any triangle, a contradiction.

Otherwise exactly one triangle has a second vertex without neighbors
in I. Call these two vertices a,b. The other five vertices with
neighbors in I have at most two missing incidences altogether.
Write c,d for the designated vertices of the other two triangles.
We can partition a,b,c,d into at most two cliques. If c,d are
adjacent, use the pairs ab and cd. If not, each of a,b must touch
c or d to prevent an independent seven with I. Use separate pairs
if possible, and otherwise a triangle and a singleton.

To finish the partition of G, assign the remaining vertex of the
first triangle to any neighbor in I. Each of the other two triangles
has two vertices left. Their common neighbor sets in I each have
size at least two, with at least one of size at least three by the
two-missing-incidence bound. They can therefore use different
representatives after avoiding the first choice. Again G uses only
six classes.

### Two disjoint triangles

Suppose the largest disjoint family consists of two triangles T,T′.
The remaining seven vertices induce a triangle-free graph M with
matching number at most two. It has at least six edges since each
triangle accounts for at most fifteen. It is bipartite. Otherwise
a shortest odd cycle has length five, and any further edge gives a
third match as in the [order-thirteen argument](SEVEN-WALKS.md#small-critical-graphs).
Thus M has a vertex cover S of size two by the bipartite matching
theorem. The other five vertices I are independent.

Let δ = 10 − |E(M)|. If the two vertices of S are adjacent, their
neighbor sets in I are disjoint, so M has exactly six edges.
Otherwise it has at most ten. Hence 0 ≤ δ ≤ 4. Counting the edges
touching the triangles as above, the number of edges between T and
T′ plus the sum of degree shortfalls from six on their vertices is
at most 4−δ. At most 2+δ edges go from S to the triangles by the
degree bound.

For each triangle measure the loss from twelve possible contacts
with I. The two losses sum to at most
2(4−δ)+(2+δ) = 10−δ and each is at most (4−δ)+(2+δ) = 6.
At least one triangle has all three vertices touching I. Otherwise
a vertex in each would lose four contacts, but their combined loss
is at most (4−δ)+1+(2+δ) = 7, since only the edge between these
two vertices can be counted twice.

Choose a triangle touching I at all three vertices, minimizing its
loss. This loss is at most the larger of ⌊(10−δ)/2⌋ and 6−δ.
Indeed if the other triangle fails to touch I at a vertex, it loses
at least four. We want to assign the two vertices of S to different
neighbors in I while leaving a neighbor for each vertex of the chosen
triangle. Then this triangle can also join the classes of I, and
the other triangle forms a sixth class.

* For δ ≤ 1, all ten unordered pairs of I are assignable to S.
  There is at most one missing incidence, so at least one ordering
  of each pair works. A vertex of the chosen triangle with only one
  neighbor in I excludes four pairs, one with two excludes just one,
  and all others exclude none. These restrictions cost respectively
  three, two and at least zero units of loss. A total loss of at
  most six allows at most eight exclusions.
* For δ = 2, the S lists have sizes 3 and 5 or 4 and 4. In the first
  case all but one pair work. In the second, at least six work even
  if the two lists omit the same vertex. If they omit different
  vertices their union is all five, and every pair works. The chosen
  triangle loses at most four, so it excludes at most four pairs.
* For δ = 3, the chosen triangle loses at most three. Its only
  possible restriction is a single forbidden vertex or one forbidden
  pair. The S lists have sizes at least two with sum seven. They
  admit different representatives avoiding any one given vertex,
  so either restriction can be met.
* For δ = 4 all triangle vertices have degree six and neither
  triangle touches the other. Each vertex has at least two neighbors
  in I, and the chosen triangle loses at most three. Hence it forbids
  at most one pair. If both S lists are nonempty, their sum of sizes
  is at least five and they admit at least two different pairs.
  If one is empty then M is a star with six leaves. Use the six
  leaves as singleton classes. Each triangle vertex has four leaves
  as neighbors since the center already has degree six. Two vertices
  of T can share a leaf and the third can use another. Each vertex
  of T′ still has a choice among the other four, so T′ uses at most
  three further leaves. Put the center with an unused leaf.

### Just one triangle at a time

Delete a triangle T. The remaining graph M on ten vertices is
triangle-free, has at least 21 edges and has matching number at most
four. By Berge–Tutte some s vertices leave at least s+2 odd
components, so s ≤ 4. For s = 0,1,2,3 the maximum edge counts are
respectively 20,18,18,20. Indeed allow six edges per removed vertex
and use Mantel's bound ⌊r²/4⌋ on each remaining component of order r.
This sum is maximized by putting all spare vertices into the largest
component, with sizes 9,7,5,3 respectively.

Thus M has a cover S of size four, leaving six independent vertices
I. At least eighteen edges join S and I, since the sum of degrees
on S is at most 24 and M has at least 21 edges. An edge within S
would have ends with disjoint neighborhoods in I, so there could be
at most eighteen such contacts, requiring the other two vertices
of S to touch all six vertices of I. Then at most one internal edge
is possible, giving fewer than 21 edges. Hence S is independent
and it misses at most three of the 24 possible contacts.

At least nine edges join T to I by subtracting the three triangle
edges and at most 24 edges touching S from 36. Each vertex of T
has a neighbor in I since an independent seven is impossible.
Two have a common neighbor by the count. Thus we can assign T to
at most two classes among the six singleton classes of I. Match
S to four of the remaining classes. At most three missing edges in
a four-by-four array cannot prevent a perfect matching, by Hall's
theorem. This again gives six classes on G.

All these cases are impossible since six classes on G and two
singleton isolates would give eight colors on J. Thus D contains
no triangle.

## The possible graphs after two isolates are removed

By [the triangle-free structure argument](STRUCTURE.md#structure-of-one-side),
D has exactly two isolates and G is factor-critical. Thus deleting
any one vertex leaves a graph admitting a perfect matching. For
clarity G here and below is the thirteen-vertex complement component,
not the full biplanar counterexample.

The shortest odd cycle in G has length five. Indeed for length
2t+1 with t ≥ 3, the bound in that argument is
36 + 2 − (t−1)² ≤ 34. The five-cycle is chordless. Its eight
outside vertices send at most sixteen edges into it since each
sees at most two cycle vertices. They therefore span at least
36 − 5 − 16 = 15 edges. They induce a bipartite graph. Otherwise
a shortest odd cycle among these eight has length five or seven.
For length five there are at most five cycle edges, six contacts
and two further edges. For length seven there are at most seven
cycle edges and three contacts.

The parts must be four and four. A split three and five would
require every possible edge between the parts and all sixteen
contacts. The vertices on the smaller side would have degree seven,
impossible. Hence G has 36 or 37 edges. Starting with the pentagon,
a complete bipartite graph on parts of order four, and two contacts
per outside vertex, at most one edge or one contact is missing.

## Restrictions from y and h

Write F for the set of three F vertices. In G, x is adjacent to all
of F and m is adjacent to f₂. Indeed those pairs can be monochromatic
in A by constructions 1 and 2 in [the separate-edge argument](SEPARATE.md).
These five vertices are all distinct and outside the two isolates.
In particular m is distinct from each F corner since it is adjacent
to h in A.

Both y and h in A are adjacent to both isolates of D. Otherwise
expose f₀ as a singleton in J by criticality. Give the nonneighbor
of an isolate its color, and give the other vertex of the pair y,h
the color of f₀. This works since each isolate of D is a singleton
in every coloring of J, and neither y nor h is adjacent to f₀.
Neither [required monochromatic triple](SEPARATE.md#consequences-for-every-a-coloring)
can occur. If h takes the isolate color it misses F, and if y
takes that color then h has the singleton f₀ color, different
from x and y. In either case y cannot share both f₂ and m.

For this note only let P and Q be the nonneighbors in J of h and
y respectively, each **excluding F**. They are disjoint. Expose a
common nonneighbor as a singleton and give both h and y that color
to violate both required alternatives. We have x in P and m in Q.
For e = |E(G)| − 36 the internal degree sum of y and h in A is
85 − (105 − 36 − e) = 16 + e. Each degree is at least eight and
the other twelve vertices of J besides F include all their neighbors.
It follows that

```text
|P|, |Q| in {3,4},       |P| + |Q| = 8 − e.
```

Consider any matching of six edges in G. Its pairs, together with
the exposed vertex and the two isolates, give nine colors on J.
We use only the following two necessary tests.

* If a matched pair lies in P ∪ F and the exposed vertex in Q ∪ F,
  give h the pair color and y the singleton color. The pair must
  consist of x and an F vertex, since y cannot share both f₂ and m.
* If a matched pair lies in Q ∪ F and the exposed vertex in P ∪ F,
  give y the pair color and h the singleton color. The pair must
  consist of f₂ and m. Indeed h has a different color from y, and
  its singleton color on J cannot cover both x and an F corner.

Both assignments are proper since y and h are nonadjacent. The tests
apply to every such matching, without any requirement that its
coloring extend in other ways.

## Finite check

The [Makoto checker](split-a/main.mkt) numbers the cycle 0 through
4 and the two parts 5 through 8 and 9 through 12. The bits of each
entry of s specify a vertex's cycle neighbors. If a bipartite edge
is missing, label its ends 5 and 9. In either case sort the masks
within each part, except for the designated ends. This only removes
permutations among interchangeable vertices. The search excludes
adjacent cycle neighbors, common cycle neighbors at opposite ends of
an edge, degrees above six and graphs failing factor-criticality.

For an edge ij the mask at 13i+j records every possible exposed
vertex k when that pair is used. Deleting i,j,k must leave a perfect
matching, a sufficient as well as necessary condition. The recursion
pairs the lowest remaining vertex with each available neighbor in
turn and caches by vertex set. It starts a new cache for each graph.

Try every x, three-element subset F of its neighbors, a = f₂ in F
and neighbor m of a different from x. Triangle-freeness puts m
outside F. The other eight vertices are available to enlarge
{x} to P and {m} to Q. Loop over all nonempty submasks for these
enlargements, applying the size constraints above. For fixed P,
the first test forbids the union of exposure masks from its
disallowed pairs. Reject if this union meets F or m and remove it
from the choices for the rest of Q. Apply the second test for each
remaining Q.

The [expected output](split-a/expected.txt) counts 300 graph
descriptions after the graph filters and zero surviving labelings.
Descriptions can represent isomorphic graphs. The unit control
checks the matching routine on a path and a cycle, including which
vertices a matching containing a specified edge can expose.
Thus the proposed bound for a separate edge is **|A| ≥ 18**.
The [next deletion argument](SPLIT18.md) restricts the critical
cores possible at order eighteen.

For a focused replay from the repository root, use the self-hosted
seed and a fresh output directory. This single-module program takes
no imports.

```sh
src=examples/learn-earth-moon/split-a
out=$(mktemp -d)
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$src/main.mkt" > "$out/study.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$out/study.c" -o "$out/test"
"$out/test"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$out/study.c" -o "$out/run"
"$out/run" > "$out/results"
cmp "$src/expected.txt" "$out/results"
```

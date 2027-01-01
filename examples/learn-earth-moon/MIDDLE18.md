# Excluding one extra vertex on the separate-edge side

**Proposed conditional bound.** In the four [separate-edge cases](SEPARATE.md),
**|A| ≥ 19**. Together with the [order bound for B](TRIANGLE18.md)
this would give **at least 38 vertices**. A small
[finite calculation](middle18/main.mkt) independently checks the
hand argument in one exceptional case.

## Where the extra vertex can be

Suppose |A| = 18. As in [the deletion argument](SPLIT18.md) and
[the 75-edge exclusion](EQUALITY18.md), D = A − {y,h} contains a
vertex-minimal nine-chromatic induced graph J on fifteen vertices.
Let z be the remaining vertex and f = f₂. We retain the two
alternatives and drawing augmentations in the 75-edge exclusion.
In particular y,h are nonadjacent. Write d for degree in A and
r for the number of neighbors of z in J. Then

```text
|E(J)| + r + d(y) + d(h) = 91,
|E(J)| ≥ 68,    r ≥ 6,    d(y) ≥ 7,    d(h) ≥ 8.
```

Thus J has at most 70 edges and r ≤ 8. Also d(z) ≥ 8, and if z
is an F corner then r ≥ 8, by the [degree argument](SPLIT18.md#excluding-eleven).
Only l can have r = 6, in which case z sees both y,h.

Put P = V(J) − (N(h) ∪ F), where neighborhoods are taken in A.
It is nonempty since d(h) ≤ 10. For v in P take any eight-coloring
of J − v and give v,h a fresh ninth color.

* If z lies outside F and d(y) = 7, try coloring z first.
  If z can be colored then y can avoid m's color. Neither
  alternative holds since no corner shares h's color. Thus r = 8,
  z sees h and every such coloring blocks z. We exclude this below.
* If z is in F, then r = 8, d(y) = 7 and d(h) = 8. Restrict to v
  different from x, possible since |P| = 5. Color z freely from its
  available colors. If z = f and takes the ninth color, y can avoid
  that color since m is in J and does not have it. If z = f takes
  another color, y can avoid m's color and no corner has h's color.
  Thus z is a lower corner. Here **m and f must share a color**,
  or y can avoid h's color.
* Otherwise d(y) ≥ 8, r ≤ 7 and z is outside F. If z = x then
  d(y) = 8 since r ≥ 7. Color y before x, avoiding m since y
  has only seven neighbors in J. Now x sees at most eight colored
  neighbors, impossible since h's color occurs nowhere on F.
  If z = m, then also r ≥ 7 and d(y) = d(h) = 8. We treat this
  in the final section.
* In the remaining case z is outside F and different from x,m.
  Color z before y if d(y) = 8. Otherwise d(y) = 9, r = 6 and
  z sees both h,y. Color y first using its eight neighbors in J,
  then z. In either order a coloring exists, forcing **m and f
  to share a color** since h's color occurs nowhere on F.

## When z is blocked

Here J has 68 edges. Its complement has two isolates and a
triangle-free component H on thirteen vertices with 37 edges
and maximum degree six by the [complement bound](SPLIT-A.md#a-complement-bound).
Call the isolates hubs. Put N = N(z) ∩ V(J), of size eight.
Since z sees h, there are five vertices in P. For every v in P,
N must use all eight old colors, or z can be colored. Thus N
avoids P and includes both hubs by exposing a nonhub of P.

N cannot be a clique, since z would complete it to nine. For any
edge ab of H inside N, the [matching lemma](CORE15.md#a-matching-lemma-after-removing-an-edges-endpoints)
implies that H − {a,b} has an independent six avoiding P. Indeed
any matching of five there exposing a member of P would give,
with ab and the two hubs, a coloring with the exposed vertex
alone in its color and a repeated color in N. Thus every vertex
exposable by such a matching lies outside P.

Put U = V(H) − P. Then U − {a,b} is precisely this independent
six. At least 37−5·6 = 7 edges lie inside U, so each of the six
sees exactly one of a,b by triangle-freeness. Both a and b must
see at least one of the six or there is an independent seven,
giving a nine-clique with the hubs. Four members of the six
belong to N. Choose one, say t adjacent to a. Repeating the
argument with the edge at requires U − {a,t} independent, yet b still
has a neighbor there.

## A forced equality on deleting vertices of P

Now assume the cases above giving equality of m and f. We have
x,m,f in J. If z is a lower F corner put P′ = P − {x}, otherwise
P′ = P. In either case |P| ≥ 4. Indeed when d(y) ≥ 8, h has
at most eight neighbors in J. Degree nine at h would require
r = 6, in which case h sees z.

Put G = J + mf. Every G − v for v in P′ requires at least nine
colors by the forced equality. It has at most 71−8 = 63 edges
and minimum degree seven. By the same [critical counts](EQUALITY18.md#five-deletions-forcing-one-equality)
as before a nine-clique is necessary. At critical orders 11
through 14 on fourteen vertices the respective minimum totals
are 68,69,68,65. Thus G has a nine-clique consisting of m,f and
a seven-clique C. It is unique. Two such cliques differing by
j vertices on each side require 33 + j(6−j) edges beyond the
first by the degree count in the [uniqueness argument](EQUALITY18.md#a-unique-clique-and-an-identification),
against at most 71−36 = 35. If j = 6 then m,f each miss only
the other in J, impossible by criticality as before.

Thus the six vertices S outside this clique include P′ and also
x, since x misses f. Therefore P ⊆ S. Identify m,f in J to one
vertex M. The result has at most 70−7 = 63 edges and contains
the eight-clique C ∪ {M}. Every vertex-minimal nine-chromatic
subgraph must contain S, since in an eight-coloring of J minus
any vertex of S the colors of m and f necessarily agree. Missing
vertices from the eight-clique cost at least seven edges each
before subtracting pairs. The same totals 68,69,68,65 therefore
force another nine-clique containing S.

In particular S is a clique, joined to M and two members of C,
say w,w′. Three members of C would already give a nine-clique
in J. No F corner lies in S since x misses F. Each of w,w′ is
universal in J and is not an F corner. The two cliques and
eighteen joining edges in the identified graph cost 28+15+18 = 61.
Thus between S and I = C − {w,w′} at most two edges occur.
If J has 68 edges there are none.

Some s in S − {x} misses f. Otherwise joining x to f completes
a nine-clique with S and w,w′. Color J − m with eight colors
named by C ∪ {f}. Give s the color of f. Assign the five
vertices of S − s bijectively to compatible colors of I. We
require a lower F color from J on some vertex of P − {x,s}.
There are at least two candidate vertices. When z is a lower
corner J has 68 edges and all assignments are compatible. Otherwise
there are two lower colors in I and at most two forbidden incidences,
so one of the four choices works. The remaining four-by-four
array still admits a bijection by Hall's theorem, since failure
would require at least four omissions.

Give y,m a fresh ninth color. Give h the chosen lower color.
This is proper since h misses both occurrences. Also h differs
from x,y and f differs from m. It remains to color z. This is
automatic if d(z) ≤ 8. Otherwise r = 7 and z sees both h,y,
so d(y) = d(h) = 8 and J has 68 edges. Both lower colors are
in I and all assignments are compatible. Arrange for both to
occur on distinct vertices of P − {x,s}. Before coloring h,
z has at most eight colored neighbors and hence a choice. Color
z and give h a different one of the two lower colors. Thus we
always contradict both alternatives.

## The exceptional middle vertex z = m

Here J has 68 edges, r = 7 and d(y) = d(h) = 8. Put
N = N(m) ∩ V(J), Y = N(y). As in the blocked case use the
complement component H and its two outside hubs. We have
|N| = 7, |Y| = 8, |P| = 5 and x in P.

For every v in P, give v,h the fresh ninth color as above.
The vertices m,y can be colored independently since each has
degree eight. Thus each must have **only** the color of f
available. Consequently N and Y − {v} each use all seven old
colors except that of f, and v belongs to Y and is outside N.
In particular P ⊆ Y and P avoids N. The two hubs belong to
both N and Y by exposing x, since neither x nor f is a hub.
Also P is independent in H. If two members were nonadjacent
in J, expose one in J, move the other into its color and give h
that color. Now y sees a duplicate so can avoid f's color, and
m still extends. No F corner shares h's color.

Every independent six in H contains at most four vertices of Y.
Otherwise the two hubs and this six would form an eight-clique
seeing y with at most one exception. The [one-edge augmentation](SPLIT18.md#restrictions-from-the-drawings)
at y completes a nine-clique. Similarly for x outside such a
six, it has at least two H neighbors in the six. Both x,y can
also be joined separately to all three corners of F, so the six
must still contain a nonneighbor of each outside F when the
endpoint is outside the six. Every independent six meets
P ∪ F, since h sees the two hubs and every vertex of H outside
P ∪ F.

### A hand check

By the [pentagon description](SPLIT-A.md#the-possible-graphs-after-two-isolates-are-removed)
at 37 edges, H is a blowup of a five-cycle with successive
independent parts A₀,B₀,C₀,D₀,E₀ of sizes 5,a,1,1,b where
a+b = 6 and a,b ≥ 1. Indeed the two outside parts of size four
have disjoint sets of contacts on the pentagon, with each vertex
having two nonconsecutive contacts. One part must use just two
positions. Label those 4 and 1. Its vertices are copies of 0.
The other part must use {0,2} or {0,3}, giving copies of 1 or 4.

The independent five P cannot be extended to six since P ⊆ Y.
Independent sets occupy at most two nonconsecutive parts. The
pairs A₀ with C₀ or D₀ and the pair B₀,E₀ all have size six.
Thus up to reflection P = B₀ ∪ D₀ with a = 4. We cannot have
x in D₀ since it has just one neighbor in the independent six
A₀ ∪ C₀. Thus x is in B₀ and its H neighbor f is in A₀ or C₀.

If f is in A₀, pair it to one member of B₀ and expose a second
member of B₀. Pair C₀ with D₀ and match the four remaining
members of A₀ to the remaining two of B₀ and the two of E₀.
If f is in C₀, pair it to a member of B₀ and expose D₀. Match
A₀ to the remaining vertices of B₀ and E₀. Either way the six
pairs and two hubs give an eight-coloring after exposing a
member v of P, with f paired to a member of Y − {v}. This
contradicts the forced seven colors.

### Independent Makoto check

The [program](middle18/main.mkt) follows the [earlier enumeration](split-a/main.mkt)
using exactly two contacts per outside vertex and all sixteen
edges between the outside parts. It sorts masks within each part
and checks degrees and factor-criticality. For every edge ij
of H the mask at 13i+j records each v exposable in a six-edge
matching containing ij, by testing for a perfect matching after
deleting i,j,v.

The [output](middle18/expected.txt) counts 40 descriptions,
750 independent choices of P across these descriptions and
680 surviving choices of P,f before selecting N. Namely f must
have a neighbor in P, and possible partners of f while exposing
a member of P must avoid P and N. At most two positions remain
for those partners after removing P,f and the five members of
N in H. Then the program tests every such N, excluding pairs
within N possible when exposing a member of P. It tries x in P,
F among its neighbors including f and the sixth member of Y
in H outside P. It checks the analogous exclusions for this
member of Y and the independent-six requirements. Zero choices
survive. Counts may include isomorphic descriptions.

For reproduction follow the [same commands](SPLIT18.md#finite-check)
with both occurrences of `split18/` replaced by `middle18/`.
The controls check the exposure masks on a path and a cycle
and exercise acceptance and rejection in the placement test.

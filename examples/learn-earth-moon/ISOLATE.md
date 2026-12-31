# A split of deficit five with an isolated vertex

**Proposed exclusion.** In the [one-sided split argument](ONE.md), suppose
the completed side A has deficit five, with an isolated vertex z in
layer one. Suppose B is connected in both layers and has deficit
b ≤ 4. This case is impossible.

We use the same minimality hypothesis, with both sides of order at
least three before completion. The order bounds in that argument
give at least ten vertices on each side. Count copies of an edge in
the two completed triangulations separately. Each layer is simple.
For coloring take the simple union, so every smaller auxiliary
biplanar graph is nine-colorable. An added adjacency already present
can be kept in just one copy.

## The three opposing walks

Use the notation and [face counts](ONE.md#completion-and-notation)
from the one-sided argument. In layer one the main part of A and z
occupy different faces of B. Let Q and Z be their respective boundary
walks on B. Let R be the boundary walk on B facing A in layer two.
The corresponding positions on A are those of F, z and H respectively.

| A | B | Cross edges between them |
|---|---|---|
| F, length f | Q, length 3 + i | f + 3 + i |
| z | Z, length 3 + j | 3 + j |
| H, length h | R, length 3 + k | h + 3 + k |

Here f + h = 8, i + j + k = b, and t = 17 + b ≤ 21. All nine
positions on A are active, meaning they send cross edges. Count
positions even if a vertex recurs. Write d(s) for the number of
cross edges at a position s and r = d(z) = 3 + j for its layer-one
load. Everywhere d(s) ≤ 7, since the opposite walk has at most
seven positions.

At each edge of F or H, **mark** the color of the third vertex of
the incident triangle on the B side. For a fixed B coloring these
marks and all cross-edge colors are fixed. The contacts at a
position form a [consecutive run](FOUR.md#where-the-contacts-go)
on the opposing B walk. Its ends give the marks on the two incident
edge sides. With one contact the marks coincide. Each transition
from one A position to the next takes place at a B position, and
each step on the B walk belongs to exactly one run.

By [the one-sided reductions](ONE.md#when-a-has-an-inactive-color),
when an A coloring has at most eight active classes, failure of
matching must have one A class meeting all nine B colors, or two A
classes meeting the same eight. Call a class heavy if it has at
least eight cross edges. If z is separated in color from F, the
[terminal construction](ONE.md#reserving-colors) therefore forces
two heavy classes alternating on F or H. Alternation means four
positions in cyclic order colored C,D,C,D. We first justify using
these reductions for **every** A coloring.

## Nine active colors on A are impossible

Suppose one A coloring gives the nine positions different colors.
Each of its classes has load at most seven. Against any B coloring,
Hall's theorem and [the three-by-seven exclusion](ONE.md#no-three-by-seven-obstruction)
require a B class seeing all nine positions or two B classes seeing
the same eight.

There are also A colorings with an inactive class. Contract B to a
terminal T in each layer. Its color is absent at all nine positions.
Moreover, for **any consecutive pair on F**, we can require that
neither corner shares the color of z. To see this, draw T inside F
joined to all its corners, as obtained by contraction. Place z in
the triangle on T and the chosen pair, joining it to all three.
Use the contracted drawing in layer two. Under the supposed
nine-color pattern, all nine positions are distinct vertices.

Compare an inactive A coloring with any B coloring. If two B classes
each have load at least eight, there are at most seven active B
classes, too few for either remaining Hall obstruction against an inactive A
coloring. Thus every B coloring has a class X meeting all nine positions of A. Two A classes cannot
each meet the same eight B colors, since at least fourteen further
edges besides the nine at X would be needed. Consequently every
inactive A coloring has a class W meeting **all nine B colors**.
In particular all nine B colors are active.

For any fixed inactive A coloring the class W is independent of
the choice of B coloring. Indeed each position already sees X, so
to see the other eight colors W needs

```text
Σ over its positions s of (d(s) − 1) ≥ 8.
```

The sum over all positions is t − 9 ≤ 12, allowing at most one such
class. To see that W contains z, color B after contracting the first
main part of A and all of A in layer two to a common terminal,
deleting z in layer one. Only the position z can reach its color.

Now choose a B coloring as follows. In layer one keep z as a terminal,
deleting the first main part of A. In layer two contract all of A to
that same terminal. If Q is a quadrilateral add a diagonal there in
layer one, possible since Z and Q are different faces. A four-step
walk here is a simple cycle by the [face-walk bound](BOUNDARY.md#reversing-the-argument).
The terminal color is absent from Z and R. It differs from X since X
occurs on Z. For every choice of the consecutive pair above, W must
get this terminal color from Q.

Let c ≥ 1 be the number of occurrences of X on Q. The open gaps between
successive occurrences are nonempty since adjacent colors differ.
If c = 1 take the full walk from that occurrence back to itself.
All contacts from F at positions in any one open gap come from at
most two consecutive positions of F. Indeed two transitions between
F positions inside the gap would leave an intervening run with no
X, even if both transitions were at the same position. This would
contradict the definition of X.

Choose the pair on F covering this gap and exclude both corners from
the class of z. The corresponding W must still see every color.
Thus every color in the gap has an occurrence outside the gap on
Q, Z or R. Count visits separately even if one vertex occurs both
in a gap and on another part of the boundary. Since the gap was
arbitrary, the terminal color occurs in at least two
different gaps, so c ≥ 2.

The three B walks have 9 + b ≤ 13 positions together. At least c + 2
are X, leaving at most 11 − c positions for the eight other colors.
Deleting the entire open gap must leave all eight of those colors.
Hence each gap has length at most 3 − c, counting positions strictly
between the two occurrences of X. This forces c = 2 and both gaps
to have length one. Q is a quadrilateral with X and the terminal
color alternating, contrary to the added diagonal.

## The initial coloring on A

We can now always use the inactive-class reductions. Start with z
inside F joined to all its vertices. We will vary added edges inside
H. Whenever this is done, **two heavy classes must alternate**.
All positions outside those two classes have total load at most
21 − 16 = 5.

A boundary of length three or four is a cycle. A nonsimple boundary
of length five consists of a triangle and a pendant edge traversed
twice. Indeed a repeated vertex splits a five-step walk into a
two-step return and a triangle, and the immediate return at the tip
requires degree one there. The main parts are connected non-trees by
their edge counts.

### A triangle F and a five-step H

Alternation is required on H. If H has a pendant edge, join its tip
to the two other vertices of the triangle through the face. All
four distinct vertices now form a clique, so no two classes can
alternate.

Otherwise choose a position p of maximum load on the pentagon H
and add the diagonals from p. Its color differs from the other four,
so it lies outside the alternating pair. Its load is at least two
since H sends 8 + k edges. The two heavy classes cannot both avoid
z, since z, p and at least one corner of F would then contribute
at least six outside edges. Let C contain z and call the other
class D. Only D can use F, at a single corner. The other corners
contribute at least three edges, since F sends 6 + i edges and no
corner sends more than 3 + i.

This exhausts the five outside edges. Thus p has load two, D uses
one corner with **all** 3 + i opposite vertices, and C and D have
load eight each. They must meet identical sets of eight colors in
every B coloring. In particular their eight contacts apiece have
distinct colors within each class.

The four positions after p alternate. The two inner positions
cannot have just one contact, since each would make its neighbors
in the same class hit the same vertex. Thus the positions two
steps from p in both directions also have maximum load two. Repeat
the fan construction with either as center. Steps of two reach
every position of a pentagon, so **all five loads are two**, and
every center is available.

Fix one B coloring for these choices. In each choice C and D each
see four of the five H marks via their contacts on H. They share
the three marks internal to the alternating path and take different
ones of the two marks incident to p. The five marks have distinct
colors. Indeed any two occur among the four of a single class for
some choice of p, and contacts in that class are distinct in color.
Each mark is internal to the path for some choice. It is therefore
absent from the palettes on Z and Q, since C sees all of Z and D
all of Q in every choice. Thus the different sets of four marks
cannot give identical eight-color sets after adjoining those
palettes. This is a contradiction.

## Four alternating positions on F

The remaining lengths are (f,h) = (4,4) or (5,3). Add a diagonal
on H if it is a quadrilateral. Alternation is forced on F. Keep
this A coloring for now. Also fix a B coloring by contracting the
first main part of A and all of A in layer two to one terminal,
deleting z in layer one. Write τ for the terminal color and S for
the eight other colors. Only the position z can see τ.

The alternating heavy classes C and D exclude z. All other classes
together have at most five edges. Thus C and D each meet every
color of S, and both must use H since Q has at most seven positions.
There is at least one unused position on H, since the added diagonal
or triangle requires at least three colors. Here unused means
outside C and D.

We show that four distinct colors K are marked around the alternating
positions on F. Each such color occurs exactly once among the
contacts of C and once among those of D. **No contact from H has a
color in K.**

### Both walks have length four

Let T denote the total load of the unused positions of H. We have
r ≥ 3, T ≥ 1 and r + T ≤ 5. If the two heavy classes have any load
beyond sixteen, there is just one extra edge. Then r = 3, T = 1,
and there is a single unused position on H with just one contact.
Its two neighbors on H belong to the same heavy class, since the
three used positions form a path colored with two colors. They hit
the same B vertex. This accounts for the sole repeated color within
the heavy classes, with both occurrences on H.

In all cases no contact from F of either heavy class can repeat a
color in that class. Each F corner therefore has at least two
contacts, as otherwise its neighbors in the other class would hit
the same vertex. The four marks are distinct, since all four occur
on different contacts of C. They also occur on four different
contacts of D. Take these as K. All used H positions avoid K.
If there is just one unused H position it has at most two contacts,
all shared with its neighbors. If there are two, both have load
one and their colors occur also at used neighbors. Hence the
unused positions avoid K as well.

### A five-step F and a triangular H

The fifth position e of F is adjacent to both classes, hence unused.
The outside edges include z, e and the third corner of H. They
exhaust the five allowed, so r = 3, e and the third corner have
load one each, and C and D each have eight distinct contact colors.

Write the cyclic positions as 0,1,2,3,e, with 0,2 in C and 1,3 in
D. The marks on 3–e and e–0 coincide. Count this as one mark 30,
along with 01, 12 and 23. Each of 0,1,2,3 has at least two contacts,
since otherwise its two neighboring positions in the reduced
four-cycle hit the same vertex despite lying in the same class.
Thus e is the unique position of load one on F. Again the four
marks are distinct, each seen exactly once by each class. They
form K. All H contacts avoid K, including that of the unused corner
since it is shared with its neighbors.

If F is nonsimple, the repeated vertex must appear at 0 and 2
or at 1 and 3, as e has a different color. Say 0 and 2 coincide,
reversing the path if needed. Then 1 is the pendant tip. We can
retain the star from z and also impose the edge 1–3. In the
triangle with corners 0,3,e put z joined to all three. Place the
tip inside the triangle 0,3,z joined to all three, retaining its
original pendant edge. Color again. The argument forcing alternation
still applies and the unique load-one position must again be the
omitted one. But alternation on 0,1,2,3 is now forbidden. Thus it
remains to consider simple F only.

## The last change of coloring

When F is a quadrilateral, label the alternating positions 0,1,2,3
in order and call the marks 01, 12, 23 and 30 as above.
Keep the B coloring fixed. Start afresh on A,
replacing the star from z. For v = 1 and then v = 2, draw the
diagonal joining its two neighbors. Put z on the side away from
v, joined to all the remaining corners. Keep the same augmentation
of H. In a coloring of this graph z must share a class W with v.
Otherwise the terminal argument forces alternation on F. For a
quadrilateral the diagonal forbids it. For a pentagon the unique
load-one position e must again be omitted, and the diagonal
forbids alternation on the other four.

No other class can meet eight colors against the fixed B coloring.
It misses τ and must miss a color of K. For a quadrilateral this
follows since the other three corners form a triangle and each
sees just two colors of K. For a pentagon consider v = 1. The
remaining cycle is 0,2,3,e. Its opposite pairs are 0,3 and 2,e.
The first pair shares mark 30 and sees only three colors of K.
The second also sees only three, since e sees just mark 30. The
case v = 2 follows by reversing the path. In all cases H contributes
no color of K. Thus W alone must meet all nine colors.

At position 1 the colors of K seen are 01 and 12, and at position
2 they are 12 and 23. Across the two choices the first-layer
contacts of z must therefore supply 01, 23, 30 and τ. This already
contradicts r = 3 for the pentagon. For the quadrilateral we may
also take v = 0 by the very same construction. Now z must supply
12 as well, contradicting r ≤ 4.

This excludes all three face-length pairs for the isolated vertex.
The other small component allowed at deficit five is a separate
edge. Its analysis is independent of this proof and starts in
[the one-sided argument](ONE.md).
No conclusion about cuts outside these hypotheses follows here.

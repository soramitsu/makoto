# Intersecting independent triples on A with an independent four

**Proposed conditional result.** Suppose a minimum-order counterexample
has one of the [seven connected cut patterns](SEVEN-WALKS.md), with
|A| = 19. If every two independent triples in A meet and A has an
independent four, then **A has at least fifteen independent triples**.
This strengthens the [earlier count](FOUR-A.md#if-there-is-a-four-clique)
in this case. It gives no increase in the proposed order bound and
needs independent review together with the earlier reductions.

The [matching argument](MATCH-FIFTEEN.md) and [finite check](CYCLE15.md)
address equality at fifteen under the same assumptions.

Write G for the complement of A. It has 74 edges and independence
number at most eight, by the side counts and the exclusion of a
biplanar nine-clique. Fix one prescribed eight-set S from the
[reverse coloring argument](SEVEN-WALKS.md#a-reverse-coloring-observation).
As in [coloring by pairs](RAINBOW19.md#coloring-by-pairs), every
nine-coloring of A gives eight distinct colors on S. There is at least
one G edge in S, since otherwise contracting B in each layer gives a
biplanar nine-clique on S and the contracted vertex. Both layers of B
are connected and each member of S has a cross edge.

Call an edge of G *usable* if its ends lie together in one class of
some partition of G into nine cliques, allowing singletons. Such a
partition colors A. **No edge within S can be usable.**

## Counting the contacts

Let K be a four-clique in G, and call its vertices labels. Every triangle
contains at least two labels or it misses a triangle in K. Thus U = G − K
is triangle-free on fifteen vertices. A contact of a vertex in U is a
neighbor in K. Adjacent vertices of U have disjoint contact sets.
Two distinct vertices cannot have disjoint pairs of contacts, one pair
chosen at each, as this gives disjoint triangles.

No vertex has four contacts. A five-clique would leave a triangle-free
graph on fourteen vertices with at most one edge to the clique at each
outside vertex. A second edge would make a triangle missing a triangle
in the clique. By Mantel's theorem G would have at most 10+14+49 = 73
edges.

For a contact set of size t count max(0,t−1) units of excess. Write ε
for the total excess and n for the number of vertices without contacts.
We have

```text
e(U) = 74 − 6 − (15−n+ε) = 53−ε+n.
```

Each vertex with contacts contributes at least its excess in triangles
besides the four in K. We prove **ε ≥ 9**. Suppose ε ≤ 8, so e(U) ≥ 45.

## Finding an independent eight in U

Suppose first that U has independence number at most seven. As every
neighborhood is independent, its maximum degree is at most seven.
Every vertex can be left unmatched by a matching of size seven. Here
are the [Tutte argument](ONE-TRIPLE.md#locating-eight-independent-vertices)
and the extra calculation needed to include a prescribed edge.

If deleting a vertex leaves no perfect matching, by Tutte's theorem
and parity deleting k vertices of U including that vertex leaves ≥ k+1
odd components, with 1 ≤ k ≤ 7. For k ≥ 6 these give an independent
eight. Indeed seven odd components on nine vertices have either a
triangle-free component of order three or another component of order
two, either of which supplies the extra vertex. For k = 2,3,4,5 the
edge bound

```text
7k + ⌊(15−2k)²/4⌋
```

gives 44,41,40,41. We count incident edges of deleted vertices and
apply Mantel to each remaining component. The sum of these component
bounds is largest when all but one component are singletons, since
the successive differences of ⌊m²/4⌋ are nondecreasing. For k = 1
without a singleton the two required odd components have order at
least three, giving at most 7+30+2 = 39 edges. With a singleton
the other thirteen vertices have independence number at most six,
so are nonbipartite. The [odd-cycle bound](FOUR-A.md) gives at most
37 edges there, hence 44 in total.

Now fix an edge xy of U. Delete x,y and add a universal vertex. If this
graph of order fourteen lacks a perfect matching, a violating deletion
must include the new vertex. Deleting k further vertices leaves ≥ k+3
odd components on 13−k vertices. This forces k ≤ 4 by independence.
The edge count in U, counting xy just once, is at most

```text
7(k+2) − 1 + ⌊(11−2k)²/4⌋,
```

giving 43,40,39,40,43. Thus xy belongs to a matching of size seven.
With K and the remaining singleton this makes all edges within U or K
usable. To use a contact, leave its vertex in U unmatched, pair it
with its label and put the other three labels together. This makes
every edge usable, contradicting S.

## Why U must be bipartite

Take an independent eight I in U. Put H = U − I, write b = e(H),
and split n = n_I + n_H by the two sets. Every label sees I, or
we have an independent nine. The degree in U of a vertex with a
contact is at most seven, since its independent neighborhood can
be enlarged by adding that label. Other degrees are at most eight.

Write m_h for the number of vertices of I missed by h in H, and c_h
for 1 if h has a contact and 0 otherwise. Then

```text
m_h ≥ c_h + deg_H(h),
Σ m_h = 56 − e(U) + b = 3+ε−n+b.
```

If uv is an edge in H its ends have disjoint neighborhoods in I,
so m_u+m_v ≥ 8. Applying the first inequality to the other five
vertices gives

```text
Σ m_h ≥ 8+5−n_H + 2b − deg_H(u) − deg_H(v) ≥ 12−n_H+b.
```

The two degrees sum to at most b+1. Thus ε ≥ 9+n_I, impossible.
Consequently H is independent.

## Matchings across the cut

Let P_i and Q_h be the contact sets of i in I and h in H, respectively.
Write ε_I for the excess on I. Counting the missing edges and the
contacts on H gives

```text
s = Σ (m_h−c_h) = ε−4−n_I ≤ 4,
ε_I + Σ (|Q_h|−m_h) = 4+n_I.                         (1)
```

Call m_h−c_h the surplus of the row h. Each row misses at most five
vertices and there are at most eleven missing edges in all.

* After setting aside one member of I the seven-by-seven cut has a
  perfect matching unless a remaining member of I is isolated. Indeed
  by Hall's theorem a violating set of t rows with 2 ≤ t ≤ 6 requires
  t(8−t) ≥ 12 missing edges. A single row has a neighbor.
* After setting aside h and two distinct members of I, the six-by-six
  cut has a perfect matching unless a remaining member of I is isolated
  in this cut. A violating set of t rows with 2 ≤ t ≤ 5 requires
  t(7−t) missing edges, costing at least t(6−t) ≥ 5 surplus. Again
  a single row has a neighbor.

A seven-edge matching makes K usable as one clique. Its unmatched
vertex can also be paired with any one of its labels, with the other
three together. For a six-edge matching as above, the three vertices
set aside can absorb all four labels if their contact sets cover K.
Assign each label to any one of the three seeing it. Since K is a
clique this gives nine cliques, and each contact of those three is
usable by choosing its assignment first.

## No isolated vertex in I

In this case every i in I can be left unmatched. Thus every edge
from I to K or H is usable. For an edge ih to H, take a matching
leaving i unmatched and change h's partner to i. All edges within K
are usable too. The required edge inside S must therefore join a label
k to a row h. There is just one label in S. At most one of its seven
other vertices belongs to I. Indeed t such vertices have t ≤ 5
since h misses all of them, and if t ≥ 2 the 7−t rows of S cost
at least (7−t)(t−1) ≥ 5 surplus.

There is at most one vertex v of I of degree one in U, since two
would cost twelve missing edges. Only its sole neighbor is exceptional
in the following sense. Omitting any other row permits **any** two
vertices of I to be set aside in the six-edge matching. Omitting the
exceptional row permits v and any other vertex.

We claim that Q_h = {k} and every contact set on I of size at least
two has the form {k,x}. If h is ordinary and sees at least two labels,
the at most two remaining labels can be supplied by two vertices of I,
contradicting the unusability of kh. If h sees only k, a member of I
seeing two labels other than k would again suffice with a second
vertex. This proves the claim for an ordinary h.

If h is exceptional, the six other rows miss v. At least two of them
have zero surplus. Each such row has a contact and misses only v,
so P_v is nonempty. The sets Q_h and P_v are disjoint. Their union
cannot have size at least three since any remaining label can be
supplied by one further vertex of I. Hence Q_h = {k} and P_v = {a}.
The zero-surplus rows force a to occur only at v in I. No other
vertex in I can see both remaining labels, or kh would be usable.
This proves the claim in both cases.

Let r count the two-label sets on I. Then ε_I = r and h misses
at least r vertices, contributing at most 1−r to the sum in (1).
Every row avoiding k contributes at most zero, since each of its
labels requires a separate missed vertex of I. The same reasoning
for labels other than k bounds **any** contribution by one.
An ordinary row of S seeing k sees only k by the preceding covering
argument and contributes at most zero. Besides h we need allow at
most two contributions of one, for a possible exceptional row and
the possible row outside S. This gives at most r+(1−r)+2 = 3 on
the left of (1), a contradiction.

## An isolated vertex v in I

All seven rows miss v. At most s ≤ 4 edges are missing between H and
I − {v}. A seven-edge matching leaving v exists, and any existing cut
edge can be included by matching the remaining six pairs. Indeed at
most four missing edges cannot violate Hall on either balanced cut.
Likewise v and any i in I − {v} can be set aside with any h. Both
H ∪ {v} and I are independent eights, so each label outside P_v occurs
on both sevens. At least three rows of H have zero surplus. Each has
a contact occurring only at v in I, so P_v is nonempty.

If P_v is a singleton, its label is unique on I. Each contacted
vertex of I − {v} therefore needs a missing edge to H. This requires
7−n_I ≤ s, contradicting s ≤ 4−n_I.

If P_v has size three, its fourth label occurs on both sevens. To
use any contact on either seven, set aside its vertex and a vertex
of the other seven carrying the fourth label, together with v.
Every edge is then usable.

It remains that P_v has size two. Write c,d for the other labels.
No vertex sees both c,d, since that would give a triangle disjoint
from the one through v and its two labels. Call a vertex seeing
either c or d special. Every contact of a special vertex is usable
by setting it aside with v and a vertex on the opposite seven
carrying the other of c,d. Contacts of v itself are already usable.

Thus S consists of one label k in P_v and seven vertices other than
v, with a contact to k among them. They cannot mix the two sevens,
since this would need at least six missing edges between the sevens.
Exchange the sevens if necessary so that S = {k} ∪ H. This preserves
the setup because v is isolated in U. Recompute n_I and s in this
orientation.

Some label a in P_v is unique on I by the zero-surplus rows. Write
b for the other label. At most s vertices of I − {v} are special,
since each costs a missing edge to H. Thus at least 7−n_I−s ≥ 3
contacted nonspecial vertices there see only b. No row can see b.
It would miss those three vertices in addition to the two separate
missing edges required by c and d between special vertices. Thus
k = a. No special row can see a, since that contact would be usable
in S. Every row of H now has at most one contact. The only excess
on I comes from v and at most s special vertices, each contributing
at most one. This gives ε ≤ 1+s, contrary to ε = 4+n_I+s.

## From excess to triangles

We have proved ε ≥ 9. Let D consist of the vertices of U with at
least two contacts. Their contact sets pairwise intersect, since
otherwise there are disjoint triangles. Hence D is independent and
has size at most eight. Write t for the number with three contacts.
Then ε = |D|+t, so at least one vertex has a triple of contacts.
Every contact set on D lies in that triple. Otherwise a pair using
the fourth label leaves two labels in the triple, again giving
disjoint triangles. Thus D together with the fourth label is
independent, so |D| ≤ 7 and t ≥ 2.

The exact number of triangles is 4+ε+t, at least fifteen. This
leaves open higher counts, and the cases without this four-clique
remain outside the argument.

## A check of the bipartite cases

The [Makoto search](four-k/main.mkt) checks the contact argument
separately from the hand proof, using the same counts and Hall bounds
above. It does not use the contradiction from (1). It generates two
sorted lists of four-bit contact masks. The first eight must cover K.
Exclude a mask with all four labels and any two masks of size at least
two whose union has size four. Such masks permit disjoint pairs of
contacts. Every intersection between a row and a column forces a
missing edge. Charge each row for all of these misses beyond the first.
Reject a list if this cost exceeds s. The remaining budget can pay
for other misses.

For a column of degree at least two, removing a row cannot isolate it.
The program first tries the case where every column has this property.
Then S uses all seven rows, and any two columns can be set aside.
For each possible degree-one column, try each sole neighbor separately
and require the budget to pay for all other misses there. Leaving out
this row forces one of the two exposed columns. Test both ways to
form S, with all seven rows or with that column and the other six rows.
For each label used in S the program checks for a contact but no usable
contact inside S.

For an isolated column v, the contacts of v and H must cover K.
Every choice of one row and one other column is available. On labels
in the mask of v, test each whole side of seven. On the other labels
retain even a single unusable contact. These are necessary checks.
They can admit extra placements by ignoring how to spend leftover
budget. No placement survived.

| ε | Sorted placements after label comparisons | Without label comparisons |
|---:|---:|---:|
| 4 | 1,703 | 24,242 |
| 5 | 3,255 | 43,436 |
| 6 | 4,548 | 54,480 |
| 7 | 4,757 | 51,164 |
| 8 | 4,680 | 44,908 |

The first column of counts keeps a sorted list on I if none of
the three adjacent label swaps makes it lexicographically smaller.
A minimum labeling survives. This need not give one representative
per orbit. The tests repeat the enumeration with these comparisons
disabled. Counts are of mask lists before choosing a column of
degree zero or one, not of graphs. The [expected output](four-k/expected.txt)
also counts those choices. The four columns for open cases must all
vanish. Run `sh examples/learn-prizes/check.sh earth-moon` to include
the enumeration and its controls. Neither computation checks the
preceding graph reductions.

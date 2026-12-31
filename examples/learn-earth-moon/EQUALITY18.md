# The 75-edge deletion on the separate-edge side

**Proposed exclusion.** In the four [separate-edge patterns](SEPARATE.md),
suppose A has order eighteen. Then D = A − {y,h} cannot be
vertex-minimal nine-chromatic. Consequently every vertex-minimal
induced nine-chromatic subgraph of D has order **fifteen** by the
[earlier reduction](SPLIT18.md). The [one-extra-vertex argument](MIDDLE18.md)
addresses that case.

Suppose to the contrary that D is vertex-minimal nine-chromatic.
The earlier reduction gives 75 edges in D and degree eight for each
of the nonadjacent vertices y,h in A. Put f = f₂. We use that in
every nine-coloring of A one of two [alternatives](SEPARATE.md#consequences-for-every-a-coloring)
holds.

* Some vertex of F has the color of h and of one of x,y.
* The vertices f,y,m have one color.

Here x,y miss the whole triangle F and are adjacent to each other.
The vertex h misses F and x,y but sees m. The vertex m misses f and y.
Also x,y,m,h and the three corners of F are all distinct. We use
the [drawing augmentation](SPLIT18.md#restrictions-from-the-drawings)
at the separate edge xy, in particular that x can be joined to F,
or both x and y to f. The resulting biplanar graph cannot contain
a nine-clique.

## Five deletions forcing one equality

Put P = V(D) − (N(h) ∪ F) and Q = V(D) − (N(y) ∪ F), with
neighborhoods in A. Each has size five, x belongs to P and m to Q.
They are disjoint. Otherwise expose a common member alone in its color
by eight-coloring its deletion from D, then give both y,h that color.

Each of P,Q is a clique in D. For a nonadjacent pair in P expose one
alone, then move the other to its color. Give h their color. Both
are neighbors of y, so y has at least two choices and can avoid m's
color. Neither alternative holds. For a nonadjacent pair in Q give
y their color. Now h has at least two choices and can avoid x's color.
Again neither alternative holds.

For any v in P, take **any** eight-coloring of D − v and give v,h a
new ninth color. The first alternative fails. Since y has degree eight
it can be colored, and every choice must have the color of m and f.
Thus m and f are identically colored, and the seven vertices of
N(y) − {v} use the seven other old colors exactly once. Likewise
in any eight-coloring of D − m, giving y,m the ninth color and
extending over h forces **x to have the color of some F corner**.
Indeed h sees m, and f cannot have the ninth color.

Let G be D with the edge mf added, without assuming it is biplanar.
Every G − v for v in P requires at least nine colors. It has at most
76 − 8 = 68 edges, since D has minimum degree eight. Its minimum
degree is at least seven. A vertex-minimal induced subgraph requiring
nine colors has chromatic number exactly nine by single-vertex
deletion. Order ten is impossible. Its nonedges would have no pair
of disjoint edges and no triangle, thus all would share one vertex,
leaving a nine-clique. At orders 11 through 15 use the general
[critical edge bounds](RAINBOW18.md#critical-deletions), adding
7r − r(r−1)/2 edges for the r other vertices. The respective totals
are 72, 74, 74, 72 and 68. Thus either there is a nine-clique or
all fifteen vertices are critical with exactly 68 edges.

If G has no nine-clique, every v in P therefore has degree eight
in G. But P is a clique, so after deleting one of its vertices
the other four have degree seven, impossible in the critical
fifteen-vertex graph.

## A unique clique and an identification

Every nine-clique in G must consist of m,f and a seven-clique C,
since D has none. It is unique. If a second one introduced j new
vertices, they require at least 8j − j(j−1)/2 edges beyond the
first clique. The other 7−j vertices require another
8(7−j) − (7−j)(6−j)/2. Together this is 35 + j(7−j) against a
budget of 76 − 36 = 40. Thus only j = 7 could work, but then m
and f in D are adjacent to everyone except each other. An
eight-coloring after deleting one extends by using the singleton
color of the other.

No v in P belongs to C. Otherwise G − v has no nine-clique and
v has degree eight, all neighbors in the original clique. The
forced equality of m and f in an eight-coloring of D − v would
allow reinserting v with a spare color, impossible.

Write S for the seven vertices outside C ∪ {m,f}, so P ⊆ S.
Identify m and f in D as a single vertex M, with the union of
their neighborhoods, giving a graph J. There is a clique
K = C ∪ {M} of size eight. We have

```text
|E(J)| = 75 − 7 − t = 68 − t,
```

where t counts common neighbors of m and f in S. The graph J
requires at least nine colors. Yet J − s is eight-colorable for
every s in S, since the eight-clique C ∪ {m} forces f to use m's
color in any eight-coloring of D − s. A vertex-minimal nine-chromatic
subgraph thus includes all of S. If it omits r vertices, these
belong to K and cost at least 7r − r(r−1)/2 further edges.
The same edge bounds as above give just two possibilities.

1. S is in a nine-clique of J.
2. J is vertex-minimal nine-chromatic on fifteen vertices with
   68 edges and t = 0.

Use the names of K as colors on K. For each member s of S its
list consists of its nonneighbors in K in J. Call a vertex of C
a hub if it sees all of S. Such a vertex sees all of D except
itself, so is seen by both y,h. Indeed expose f₀ as a singleton
in D and give one of y,h the missed hub color and the other the
color of f₀. This violates both alternatives. The hub and f₀
are distinct since x misses F.

Put u = |C ∩ N(y)|, Y = S ∩ N(y), R = S − Y. Since y misses
m,f and sees P, we have

```text
|Y| = 8−u,     |R| = u−1,     1 ≤ u ≤ 3.
```

For every v in P, any coloring of S − v from its lists gives an
eight-coloring of D − v. Thus **Y − v uses exactly the colors
C − N(y)**, by the forced seven colors above. Also, if M sees
x then x's list contains a color in C outside F. Otherwise x sees
C except possibly F, and after joining it to F it completes a
nine-clique with C and whichever of m,f it sees.

## A nine-clique containing S

The two members of K completing S to a clique must be M and a
hub w in C, as two in C would already give a nine-clique in D.
Let I = C − {w}. The six lists on S − v for v in P have colors
in I, and every coloring gives a bijection to I. Over all seven
lists at most five incidences are missing from I. Indeed J has
at most 68 edges and the cliques K and S together with the
fourteen edges from w,M to S already cost 28+21+14 = 63.

If u = 1, y sees S and w and gives a nine-clique. If u = 3,
in a bijection for any v in P, four rows belong to Y − v and
two to R. Swapping the colors of any two rows across these groups
would violate the prescribed palette. Thus at least eight different
incidences are missing, impossible.

For u = 2 let R = {a}, and let c be the other member of C ∩ N(y)
besides w. In every bijection a uses c. The five swaps between
a and the other five rows each require one missing incidence.
Thus exactly five are missing, all on S − v, for every v in P.
In particular every row in P is full. Fix v again. All five
other rows besides a can be permuted freely among I − {c},
since every omission is either on a or in column c. A full row
among them can therefore trade any of these five colors for c
if a allows it. Hence a misses all five, using the entire budget.
In particular t = 0. Since S is a clique containing x, none of
F lies in S. Thus a belongs to Q, sees m by the clique Q and
misses f since t = 0.

Now color D − m with C ∪ {f} receiving eight distinct colors.
Give a the color of f. The other six rows use the six colors I
arbitrarily, so x can avoid F. This contradicts the forced
color of x in D − m.

## The critical graph on fifteen vertices

By the [fifteen-vertex complement bound](SPLIT-A.md#a-complement-bound),
the complement of J is triangle-free, with two isolates and
37 edges, and maximum degree six. Both isolates are in K since
any member of S can be assigned some color of K after deleting
a different member of S. Let I be the six nonisolates of K.
For each s in S its list is exactly its neighborhood in I in the
complement. Write k for the number of complement edges inside S.
We have k ≤ 5 since in D the 40 edges touching S and minimum
degree eight imply at least 56−40 = 16 edges within S.
Also k ≥ 1 since only 36 incidences with I are possible by
the degree bound.

There are exactly 42 − (37−k) = 5+k missing list incidences.
Each complement edge within S has endpoints with disjoint lists
by triangle-freeness, costing at least six omissions. There are
no two disjoint edges, so these k edges form a star. If k = 1 the
two endpoint lists partition I, and the other lists are full.
If k ≥ 2 let a be the center and d the size of its nonempty list.
Then 6−d+kd ≤ 5+k, forcing d = 1. Thus either

* there is one edge and both endpoint lists have at least two
  colors, or
* a center a has list {c}, its k leaves have list I − {c}, and
  all other lists are full. This includes k = 1 with a singleton.

In either case every list coloring of S − v, v in P, is a
bijection to I, since even nonadjacent rows of J have disjoint
lists. The prescribed palette of Y − v leaves u−1 colors for R.

In the first case choose v in P off the edge. A full row of
Y − v can receive any color, since after reserving that color
both endpoints still have disjoint nonempty lists and all
remaining rows are full. Hence u = 1. In the second case choose
v in P different from a. The five rows besides a can be permuted
arbitrarily on I − {c}, so u ≤ 2. If u = 2 then necessarily
R = {a}, since Y − v has five rows and a permutation cannot
move any prescribed color of R to those rows.

In fact **M is an isolate of the complement**. If u = 1 there
is room for only one hub in C. If u = 2 and M is not an isolate,
both hubs are in C ∩ N(y), so the one color of I reserved for
a must be M. This would mean a misses both m,f. But a is in
F or Q since it misses y. In the former case it sees f and in
the latter it sees m. Thus M is an isolate in either case.
Let w be the unique hub in C. Since t = 0 each member of S
sees exactly one of m,f. In particular x sees m and therefore
has a list color in C outside F by the augmentation at x.

### Finishing with the deletion of m

In the one-edge case designate one endpoint a different from x.
In the singleton-center case keep the center a. Here too x is
not a. Indeed at most one member of S lies in F, and if one
does it is a. If x were a then no member of S would lie in F
and both lower F corners would be in x's list, impossible.
Thus in both cases S − a is a clique containing x, seen in full
by y and w.

Suppose some z in S − {a,x} misses f. Color C ∪ {f} with
distinct colors in D − m, give z the color of f, and use a
bijection from S − z to I. We show x can avoid the colors on F.

In the one-edge case u = 1, so all F corners are in C ∪ {f}.
If x is an endpoint, choose its listed color outside F. The other
endpoint, if present, has disjoint choices. If x is a full row,
choose a color outside F and each remaining endpoint retains at
least one choice.

In the singleton-center case assign c to a and permute the five
remaining colors freely. At most two of these are F colors, and
any F corner in S is a itself. Again x can avoid F.

This contradicts the forced color of x in D − m. Hence every
vertex of S − {a,x} sees f. Join both x and y to f by drawing
the separate edge beside f in the first layer. The six vertices
of S − a together with w, y and f now form a biplanar nine-clique,
the final contradiction.

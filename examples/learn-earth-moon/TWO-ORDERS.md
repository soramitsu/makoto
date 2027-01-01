# Two further exclusions on the eighteen-vertex side

**Proposed reduction, 31 December 2026.** Under the [order-18 assumptions](EIGHT18.md),
the critical graph J after deleting a nonadjacent pair p,q from the
specified eight-set S cannot have order 12 or 15. Together with the
earlier exclusions, this would leave **only order 11**. We use a
finite Makoto calculation in one part at order 12 and include a
hand argument for the same step. The arguments need independent review.
These two exclusions alone leave the minimum at 37. The
[final drawing argument](PENDANTS.md) would raise it to 38.

Write P and Q for the neighbors of p and q inside J. Let C = S ∩ J.
There are 91 edges in A, the minimum degree in A is seven, and every
proper nine-coloring of A gives different colors to all of S. We use
a palette of nine throughout. Exposing a vertex in J means giving it
its own color after coloring its deletion with eight colors. This can
also make any two nonadjacent vertices of J share a color by moving
one into the singleton class of the other.

## Order fifteen

Here R = A − J consists of p,q and one other vertex t. At most
23 edges touch R. We have |C| ≥ 5. Put T = N(t) ∩ J. In a coloring
of A with the colors at p,q erased, the available sets at p and q
are disjoint subsets of the three colors outside S − {p,q}.
Indeed either endpoint can take any of its available colors, and they
are nonadjacent. Thus (9−d(p)) + (9−d(q)) ≤ 3. In particular

```text
d(p)+d(q) ≥ 15,        |T| ≤ 23−d(p)−d(q) ≤ 8.
```

### Eight neighbors at t inside J

For |T| = 8 we have d(p)+d(q) = 15, hence each has degree at
most eight. Every J coloring extends after any compatible choice
at t, since both p and q still have a choice. In particular
T ⊆ P ∪ Q. Otherwise expose a missed vertex in T. Its color is
forbidden at t and available at both p,q.

The set T cannot be a clique since t would complete a nine-clique.
Choose a coloring of J giving a nonadjacent pair of T the same
color. Then t has at least two choices, so P ∪ Q must already
display all nine colors. Otherwise choose t to avoid a missing
color and give that color to both p,q. Write b for the number
of edges from t to {p,q}. We have |P|+|Q| = 15−b.

If b = 0, P ∪ Q must cover J. Otherwise p and q could share a
missed singleton color independently of the choice on t. Yet every
member of C belongs to both P and Q by exposing it and testing its
color on each endpoint. This contradicts |P|+|Q| = 15.

For b ≥ 1 consider two possibilities.

* If t is outside S then C has six members. In the chosen coloring
  each of their six colors must occur on both P and Q. Otherwise
  pick a different available color for t and give the missing color
  to the corresponding endpoint. Hence the number of colors on
  P ∪ Q is at most 14−6 = 8.
* If t belongs to S, expose each member of C in turn. Every choice
  for t must differ from its singleton color, so both p and q must
  be adjacent to it. Thus |P ∪ Q| ≤ 14−5 = 9. As T lies in this
  union, our chosen coloring again uses at most eight colors there.

Both conclusions contradict the need for all nine.

### At most seven neighbors at t inside J

Now P ∪ Q covers J. A missed singleton would allow p,q to share
its color, then t can avoid that color since |T| ≤ 7. Consequently

```text
15 ≤ |P|+|Q| ≤ 23−d(t) ≤ 16,       d(t) ≤ 8.
```

We can always color t last. If |P| and |Q| are both at most eight,
exposing each member of C forces C ⊆ P ∩ Q, impossible since
|P ∩ Q| ≤ 1. Relabel so |Q| ≥ 9. Then 6 ≤ |P| ≤ 7 and
9 ≤ |Q| ≤ 10. Exposure gives C ⊆ Q since p and t can follow q.

The graph J has at most 91−7−15 = 69 edges. Apply the
[complement bound and structure calculation](CORE15.md#two-neighborhoods-in-j)
to J alone. Its complement has two isolates, called hubs, and a
triangle-free factor-critical component H on thirteen vertices
with 36 or 37 edges. Set Z = P ∩ Q and take a five-set F ⊆ C.
Both hubs belong to Q. Otherwise q takes a missed hub color and p
the singleton color of a vertex of F − Z. Also no hub belongs to
F − Z, since we could expose any vertex of J − Q for q and give p
that hub color.

Let U = Q ∩ H, of size at least seven. An independent six in H[U]
would give a nine-clique in A together with both hubs and q.
For every edge of H[U], the [matching lemma](CORE15.md#a-matching-lemma-after-removing-an-edges-endpoints)
therefore supplies a six-edge matching of H containing that edge
and exposing a vertex outside Q. Indeed after removing the two ends,
either every remaining vertex can be exposed or the six exposable
independent vertices cannot all lie in U. The matching, exposed
vertex and hubs color J. Give q the exposed color, then color p,t.

It follows that no edge of H joins two members of F, or joins a
member of F − Z to another vertex of U − Z. In the latter case p
could take the shared color since P ∩ Q = Z. If F misses Z, the
five vertices of F in U have at least one further vertex in U − Z
to add to their independent set. If F meets Z, four vertices of
F − Z are in U and at least three vertices of U lie outside that
four-set. None of those three has an edge in H to F − Z. Indeed
a vertex outside Z is covered by the second prohibition above,
and the only possible vertex of Z belongs to F, so the first
prohibition applies. Add two nonadjacent vertices among the three,
which exist by triangle-freeness. Again we obtain an independent six.
Counting outside all of F instead would only guarantee two choices.

## Order twelve

There are six vertices in R, and at most 35 edges incident to R.
The other four apart from p,q cost at least 4·7−6 = 22 edges.
Thus |P|+|Q| ≤ 13 and |C| ≥ 2.

If no vertex of R has eight or more neighbors in J, apply the
[removal argument](CORE11.md#the-six-vertices-outside-j). Its only
numerical inputs are six outside vertices, minimum degree seven
and at most 35 edges touching them. Any J coloring extends after
one compatible color prescription on R, or the same compatible color
on p and q. Indeed a stuck set of 2,3,4 or 5 unassigned vertices
would cost at least 37,39,39 or 37 edges respectively. By exposing
singletons we get P ∪ Q = J and C ⊆ P ∩ Q. That costs at least
12+2 = 14 edges, impossible.

Otherwise take t in R with k ≥ 8 neighbors in J. Put H = J + t and
L = R − {t}. At most 35−k ≤ 27 edges touch L. Thus k ≤ 10, since
7·5−10 = 25 edges are necessary. Each vertex of L has at most
13−k ≤ 5 neighbors in H, and the degree sum on L is at most 37.
At most one has degree above eight. After prescribing any one
compatible color on one vertex of L, or the same color on two
nonadjacent ones, color that higher-degree vertex first if needed,
then the others greedily. All H colorings extend with such prescriptions.

If p,q both lie in L then their neighborhoods in H must see all
nine colors in every H coloring. Reserving 3·7−3 = 18 edges for
the rest of L leaves at most 35−k−18 ≤ 9 for the two neighborhoods.
Thus k = 8 and exactly nine vertices of H must always be differently
colored. Every J coloring extends to t, which can also take the
singleton color of any nonneighbor in J. Hence those nine vertices
form a forbidden clique.

Relabel so t = q, k = |Q|. Any missed singleton in J can be used
on q, then tested on p. Thus P ∪ Q = J and C ⊆ Q. If k = 8
then every J coloring extends to q, so C ⊆ P as well, impossible.
Likewise if q misses a universal vertex of J, its singleton color is
always available and again C ⊆ P. We are left with

```text
k = 9 or 10,    |P| ≥ 7−4 = 3,    |P ∩ Q| ≤ 1.
```

### The seven nonuniversal vertices

Write D for the complement of J. Its edge count m is at least
66−(91−22−12) = 9 and at most 10. Its maximum degree is three.
It has no leaf. Otherwise expose the unique nonneighbor in J of that
leaf by coloring its deletion with eight colors. The leaf already
has its own color there, so the deleted vertex could share it.

If D is triangle-free, [the structure calculation](STRUCTURE.md#structure-of-one-side)
gives five isolates and a component on seven vertices. If D contains
a triangle then outside it there are at most three edges and at most
three more run to the triangle, by the [small-order count](GENERAL.md#cut-bounds).
Equality is necessary. The three outside edges form a star since
a second triangle would save four colors in total. Its three leaves
need all three contacts to the triangle, one each. This again gives
five isolates and a seven-vertex graph G. In either case write G
for the nonisolates. The five isolates are hubs of J, all adjacent
to q. Write U = Q ∩ G and M = G − U. Then M ⊆ P, |M| = 12−k
and U has no independent triple in G, since q and the five hubs
would complete a nine-clique in A.

The [Makoto check](core12/main.mkt) below tests this remaining case
by enumerating colorings. Here is also a hand argument.

* For k = 10, |P| = 3 and m = 10 by the edge budget. The five
  vertices of U induce a five-cycle in G. Indeed they have neither
  a triangle nor an independent triple, so each degree is exactly
  two. The other two vertices send at most four edges to that
  cycle by triangle-freeness. Thus they are adjacent in G. Make
  them share a color in J, and give q that color. Then P sees at
  most two colors, but p must see the three distinct colors of q
  and any two members of C. Otherwise p could repeat one.
* For k = 9 choose any pair F from C and set Z = P ∩ Q.
  Every hub of F lies in Z, since q could take a singleton from M
  and p could repeat the hub color otherwise. For each edge ab
  of G[U] we will find a matching of three edges in G using ab
  and exposing a vertex of M. These pairs, the exposed vertex and
  five hubs give a coloring of J to which q can be added on the
  exposed color. Thus no such edge can join two members of F, or
  join F − Z to another member of U − Z, as p could take their color.
  If Z misses F, both vertices of F belong to U and a third vertex
  of U − Z gives an independent triple. If Z meets F then F − Z
  has one member with no neighbor in U. In this case m = 10
  because |P|+|Q| = 13. The other three vertices of U include a
  nonadjacent pair since G is triangle-free. This is again impossible.

To prove the matching assertion, remove a,b from G to leave five
vertices. None is isolated. A new isolate would have been a degree-two
vertex in a triangle, excluded by the description above. If m = 10
at least five edges remain. The graph is triangle-free, hence a
five-cycle or a bipartite graph with parts two and three and at most
one missing edge. In either case a matching of size two can expose
a vertex of M, since M has three members and any vertex of the larger
part can be exposed. If m = 9 then |P| = 3 and P = M. There is no
edge inside M. Otherwise put both ends in one class in J and give q
that color. This leaves at most two colors on P, impossible as above.
In the remaining graph every member of M therefore sees one of the
two other vertices. Both of those vertices must have a neighbor in M,
since otherwise the other would have to see all three and also its
partner, exceeding degree three. Thus a matching can pair the two
vertices to different members of M, proving the assertion.

### Independent finite check for order twelve

The [program](core12/main.mkt) enumerates labeled graphs G of minimum
degree two, maximum degree three and m = 9 or 10. It finds the minimum
number of cliques partitioning each subset by trying the clique
containing its first vertex. It requires four on all seven vertices
and three after each deletion. These are the exact chromatic tests
after removing the five hubs. Fix M to be the first two or three
labels by relabeling. The check omits the cases where U contains
an independent triple. It tries each P containing M with |P| ≥ 3
and |P|+k ≤ m+3, and all possible pairs F ⊆ Q. Only one hub need
be represented. Any hub in F must be in P and |P ∩ Q| ≤ 1.
For each four-clique partition of G with a class inside M, q can
take that class color. The two members of F must get different
colors and P must meet both color classes. The code checks these
conditions directly without the matching proof.

| Stage | Count |
| --- | ---: |
| Labeled graphs after degree and edge filters | 25,025 |
| Critical with nine edges | 4,620 |
| Critical with ten edges | 630 |
| Graph and fixed M passing the triple test and budget | 3,042 |
| Choices including P and F before the color test | 58,920 |
| Survivors | 0 |

The [expected output](core12/expected.txt) matched ordinary and
sanitizer runs. Controls include a seven-cycle and its broken path,
coincident and separated color classes, a missed hub and a case
where q has no legal class. Counts include equivalent labelings.
The finite check assumes the reduction to seven vertices. It does
not validate the geometric hypotheses or the order-fifteen proof.
Run `sh examples/learn-prizes/check.sh earth-moon` with the pinned
Makoto seed, and repeat with `SANITIZE=1` for sanitizer checks.

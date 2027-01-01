# Excluding the fifteen-vertex core in the 22-edge case

**Proposed lemma.** Suppose a biplanar graph A on seventeen vertices
has at most 85 edges and minimum degree at least seven. Let S be a set of
eight vertices with distinct colors in every proper nine-coloring
of A. If p,q are nonadjacent members of S, the graph J = A − {p,q}
cannot be vertex-critical nine-chromatic.

This excludes the order-fifteen choice of J in the
[22-edge analysis](ORDERS.md#cores-at-order-seventeen-on-a).
The proof is by hand. It uses the complement bound in
[the separate-edge study](SPLIT-A.md#a-complement-bound) but needs
neither that study's attachment assumptions nor its enumeration.

## Two neighborhoods in J

Suppose J is vertex-critical nine-chromatic. In particular any
specified vertex of J can receive a singleton color, by coloring its
deletion with eight colors. Write T = S − {p,q}. The neighborhoods
of p and q in J cover J. Otherwise expose a vertex missed by both
as a singleton and give both its color.

Name the vertices so that p has smaller or equal degree. If both
degrees are at most eight, every coloring of J extends, even after
choosing a compatible color for one of p,q. Both vertices must then
be adjacent to every member of T. Indeed if one misses a member,
expose it as a singleton and give the first vertex its color. With
six shared neighbors their neighborhoods could cover at most ten
vertices. Thus q has degree at least nine.

Since p has degree at least seven and pq is absent, J has at most
85 − 7 − 9 = 69 edges. The [complement bound](SPLIT-A.md#a-complement-bound)
therefore makes its complement triangle-free. The
[structure calculation](SPLIT-A.md#the-possible-graphs-after-two-isolates-are-removed)
gives two isolates and a factor-critical component H on thirteen
vertices with 36 or 37 edges. In particular J has 68 or 69 edges,
and H has maximum degree at most six by criticality of J. Every
vertex of H has degree at least two, as otherwise deleting its only
neighbor would preclude a perfect matching.

Thus the two degrees sum to at most seventeen, so p has degree at
most eight and q has degree nine or ten. Put

```text
C = N(q),       L = V(J) − C,       Z = N(p) ∩ C.
```

We have |Z| ≤ 2 by coverage of J. If q missed a member of T we could
give q that member's singleton color and extend to p. Thus T is
contained in C, and T − Z has at least four members.

Call the two isolates in the complement **hubs**. They are singleton
classes in every nine-coloring of J.

* Both hubs belong to C. Otherwise expose a vertex of T − Z as a
  singleton. Give p its color and q the color of the missed hub.
* No hub belongs to T − Z. Otherwise expose any vertex of L as a
  singleton, give q its color and p the color of that hub.

In both cases the resulting proper coloring repeats a color on S.
Thus L is a nonempty subset of H and
`C₀ = C ∩ V(H)` has at least seven vertices. It has no independent
set of six in H, since such a set together with the two hubs and q
would form a biplanar K₉, contrary to
[Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).

## A matching lemma after removing an edge's endpoints

Let ab be an edge of H. Write M = H − {a,b}. We show that either
M is factor-critical, or it has an independent set of six **each of
whose vertices can be left unmatched by a matching of five edges**.

The graph M has eleven vertices, minimum degree at least one, and
at least 36 − (6 + 6 − 1) = 25 edges. The minimum degree follows
because a vertex cannot be adjacent to both a and b in the triangle-free
graph H. If M has exactly 25 edges, both removed vertices had degree
six. Their ten neighbors other than each other are distinct. Thus
at most one vertex in M can still have degree six.

**Bipartite M.** Its parts have sizes five and six, since four and
seven would require more than six neighbors per vertex on the smaller
side on average. At most five of the thirty possible edges are missing.
Delete any vertex of the six-vertex part. A Hall failure for a set
of k vertices of the five-vertex part would cost at least k(6−k)
missing edges in the remaining five-by-five array. This is at least
eight for k = 2,3,4. For k = 5 it would leave an isolated vertex
already isolated in M. For k = 1 it needs all five omissions at one
vertex, leaving the other four with degree six in M when M has
exactly 25 edges. This too is impossible. Thus every deletion on
the larger side admits the stated matching.

**Nonbipartite M.** A shortest odd cycle is chordless and has length
five. In fact lengths seven, nine and eleven would give at most
7 + 4·3 + 4 = 23, 9 + 2·4 + 1 = 18, and 11 edges respectively,
by triangle-freeness and Mantel's bound on the outside vertices.
For a five-cycle the other six vertices send at most twelve contacts
to it. Hence they span at least eight edges and at most nine by
Mantel's bound. They induce a bipartite graph, since a shortest
odd cycle among them could only have length five, leaving one vertex
with at most two contacts.

The bipartition must be three and three. A split two and four would
require all eight edges and all twelve contacts, giving two vertices
of degree six in M when it has 25 edges. Thus the two parts have at
most one missing edge between them. At least eleven of the twelve
possible contacts by count are needed, so each outside vertex sees
the cycle.

Deleting a cycle vertex allows a perfect matching on the remaining
four-vertex path and a perfect matching between the two outside
parts. Deleting an outside vertex leaves parts of two and three.
Match a vertex of the larger part to the cycle. The remaining
two-by-two array has at most one omission and the remaining cycle
vertices again form a four-vertex path. This proves factor-criticality
and finishes the matching lemma.

## Consequences for the eight colors

For every edge ab of H within C₀, a matching of H on six edges
can include ab and leave a vertex of L exposed. In the first case
of the lemma choose any vertex in L. In the second, the independent
six cannot lie entirely in C₀, so choose a member in L. In either
case add ab to the matching of five edges.

Use the six pairs, the exposed singleton and the two hubs as the
nine classes of J. Give q the color of the exposed vertex. This
has two consequences.

1. There is no H edge inside T. Otherwise its two ends can now
   share a color, and p has at most eight neighbors so can be colored.
2. No H edge joins T − Z to a vertex in C₀ − Z. Both ends would
   be nonneighbors of p, so p could join their color class.

Both conclusions follow from the required distinct colors on S.
Set k = |T ∩ Z| ≤ 2. The six minus k vertices in T − Z are all in
C₀. They are independent and have no neighbors in H among the other
vertices of C₀ outside Z. There are at least

```text
7 − (6−k) − (2−k) = 2k−1
```

vertices of C₀ outside T ∪ Z. If k = 0 the independent set already
has size six. If k = 1 add any one of the remaining vertices.
If k = 2 add two nonadjacent ones, possible among any three by
triangle-freeness. In every case C₀ contains an independent six,
the contradiction above.

Thus the fifteen-vertex critical core is impossible. The case of
a smaller core requires a separate argument.

## Application to the separate edge on A

Here we change notation to that of [the split-side study](SPLIT-A.md).
This gives a hand proof of its last finite step. The earlier
complement bound and the matching lemma above are independent of
that computation.

Suppose |A| = 17 with the separate edge xy in layer one. By
[the equality reduction](SEPARATE.md#what-equality-would-require),
J = A − {y,h} is vertex-critical nine-chromatic with at most 69
edges. Denote the thirteen-vertex component of its complement by G.
The other two vertices are hubs. Write |E(G)| = 36 + e, with e = 0
or 1. The [restrictions from y and h](SPLIT-A.md#restrictions-from-y-and-h)
give the following data.

* Inside J the nonneighbors of h are F ∪ P and those of y are
  F ∪ Q. Here F = {f₀,f₁,f₂} and F,P,Q are disjoint subsets of G.
  The vertex x lies in P, and m in Q. The two sets P,Q each have
  three or four vertices, with |P| + |Q| = 8 − e.
* Whenever a matching of six edges in G has a pair inside F ∪ P
  and its exposed vertex inside F ∪ Q, the pair must be x with
  an F vertex. Indeed give h the pair color and y the exposed
  color. The [forced triples](SEPARATE.md#consequences-for-every-a-coloring)
  require the first alternative as y has a singleton color on J.
  Likewise a pair inside F ∪ Q with the exposed vertex inside
  F ∪ P must be m with f₂, by interchanging the two assignments.

Take **any** edge ab inside F ∪ P. Apply the matching lemma to
G − {a,b}. In the factor-critical case expose any vertex of F ∪ Q
other than a,b. In the bipartite case at least one of the six
exposable independent vertices belongs to F ∪ Q. Otherwise all
six are neighbors of y in A and with y and the two hubs they
form a forbidden nine-clique. Adding ab to the matching gives
the required six edges. Thus the only edges inside F ∪ P join
x to F. By the same proof, using h instead of y in the clique
argument, the only possible edge inside F ∪ Q is mf₂.

Only 13 − 3 − (8 − e) = 2 + e vertices of G are outside F ∪ P ∪ Q.
Thus f₀ and f₁ each have degree at most 3 + e in G, while f₂ has
degree at most 4 + e. Their three shortfalls from degree six already
sum to at least 8 − 3e. The whole graph G has maximum degree six
and total shortfall 6·13 − 2(36 + e) = 6 − 2e, strictly smaller.
This proves **|A| ≥ 18** in the separate-edge case.

## Application to one extra vertex on B

Suppose B is biplanar on sixteen vertices with 80 edges and has a
fixed set of nine vertices taking distinct colors in every proper
nine-coloring. Suppose B − v = J is vertex-critical nine-chromatic
on fifteen vertices with at most 69 edges. This case is impossible.

Indeed J has 68 or 69 edges by the same complement bound. Thus the
set T of nonneighbors of v in J has size three or four. Every
vertex in T can share a color with v by exposing it as a singleton.
If T contains a hub, every coloring of J extends by giving v the
hub color. Any nonadjacent pair in J can share a color by exposing
one as a singleton and moving the other to that class.

Otherwise T lies in the thirteen-vertex component H. For any
nonadjacent pair a,b in J, apply the matching lemma in H. If
H − {a,b} is factor-critical, expose a member of T outside the
pair. Otherwise one of its six independent exposable vertices
belongs to T since the six with v and the two hubs cannot form
a nine-clique. In either case, restore the pair ab and give v the
color of the exposed vertex. We have again made any nonadjacent
pair in J share a color.

Thus every nonadjacent pair of B can share a color. The specified
nine vertices would have to form a nine-clique, impossible.
The denser triangle-free cases admit the following direct proof.

## Denser cores with triangle-free complement

Suppose B is biplanar of order sixteen with 80 edges, and J = B − v
is vertex-critical nine-chromatic with **70 or 71 edges and
triangle-free complement**. We prove that every nonadjacent pair in
B can share a color in some nine-coloring. This rules out any set
of nine vertices with nine distinct colors in every nine-coloring,
since such a set would give a forbidden biplanar K₉.

The [structure argument](STRUCTURE.md#structure-of-one-side)
gives two isolates in the complement of J and a factor-critical
component H of order thirteen. H has 34 or 35 edges and maximum
degree at most six by criticality. The set T of nonneighbors of v
in J has five or six vertices. Any member of T can be exposed as
a singleton by eight-coloring its deletion from J. Give v its
color. If T contains a complement isolate, every coloring of J
extends by giving v that isolate's color. Any nonadjacent pair in
J could then share a color by exposing one as a singleton and
moving the other to that class. Thus we may assume T lies in H.
Every independent six of H meets T, since otherwise it forms a
nine-clique with v and the two complement isolates.

We want to pair any given edge ab of H in a coloring of J extending
over v. Put M = H − {a,b}. It has at least 34 − 11 = 23 edges and
minimum degree at least one. Indeed H has no leaf by factor-criticality
and no common neighbor of a,b by triangle-freeness. **At equality
at most one vertex of M has degree six**, as a,b then each have
degree six and all ten other neighbors of a,b are distinct.

M admits a matching of five edges by taking a perfect matching of
H − a and removing the edge at b. Any matching of five in M and
the pair ab give nine classes on J, with the unmatched vertex and
the two isolates as singleton classes. If M is factor-critical,
meaning that deleting any vertex leaves a perfect matching, we
can expose any member of T outside a,b and give v that color.

### The odd components

Otherwise choose a largest set D of vertices of M such that deleting
it leaves |D|+1 odd components. This is the maximum possible excess
of odd components over deleted vertices by the matching of size
five. D is nonempty. Indeed if M − w has no perfect matching, by
[Berge–Tutte](STRUCTURE.md#structure-of-one-side) some further
deletion of d vertices there leaves at least d+2 odd components.

Deleting D leaves no even component, since removing one more vertex
of such a component would create at least one more odd component.
Every odd component is factor-critical. Otherwise in that component
delete a vertex whose removal leaves no perfect matching and d more
vertices leaving at least d+2 odd components as above. This replaces
one odd component by at least d+2 and enlarges D by d+1, again
contradicting maximality.

An odd nontrivial factor-critical component is nonbipartite, since
deleting a vertex of the smaller part of a bipartition would leave
unequal parts. Here it must have order at least five. At orders
five, seven and nine the edge bounds are respectively 5, 10 and
17 by the [shortest odd cycle bound](STRUCTURE.md#structure-of-one-side).
There are |D|+1 components on 11−|D| vertices, so |D| ≤ 5.

* For |D| = 1 the sizes are 5,5 or 9,1. The first gives at most
  5 + 5 + 6 = 16 edges. The second gives at most 17 + 6 = 23.
  Equality would require at least five neighbors of the removed
  vertex in the component of order nine. These are independent by
  triangle-freeness, impossible in a factor-critical graph of order
  nine. Delete a vertex outside that five-set and there are only
  three partners left for the five.
* For |D| = 2 the sizes are 7,1,1, giving at most 10 + 12 = 22.
  For |D| = 3 they are 5,1,1,1, giving at most 5 + 18 = 23.
  Equality here needs three vertices of degree six, impossible.
  For |D| = 4 we would need five components on seven vertices,
  requiring a component of order three.

### The last six vertices

Hence D has size five and leaves an independent six I. Every
matching of five edges pairs D to five different members of I.
For any subset of k vertices in D with at most k neighbors in I,
the edges not incident to the other 5−k vertices of D lie on at
most 2k vertices apart from isolates. Thus Mantel's bound gives

```text
|E(M)| ≤ 6(5−k) + k².
```

This gives only 22,21,22 for k = 2,3,4 respectively. For k = 5 all
six neighbors are present since M has no isolate. So after deleting
one member of I, Hall's condition between D and the remaining five
holds for all subsets of size at least two. It can fail only when
the deleted vertex w was the sole neighbor in I of some vertex u
of D. Such a vertex u initially has at least one neighbor in I by
the existing matching. There is at most one such u by the k = 2
bound. Thus all vertices in I can be exposed except possibly w.

If any exposable vertex belongs to T, give v that singleton color.
Otherwise the exception must occur and w must be in T, since I
meets T. Replacing w by u in I gives another independent six, so u
must be in T as well. The edge uw occurs in every matching of
five edges in M. Give v the color of that pair.

Restoring ab as a pair thus always yields an extendible coloring.
Every nonadjacent pair can share a color. For 70- and 71-edge cores with a triangle in the complement,
see the [complement partition argument](FIFTEEN.md#excluding-order-sixteen).

## The eleven-vertex matching lemma

Here are two further applications, giving hand checks for the
conclusions of the [attachment enumerations](fifteen/main.mkt).
They use the [four templates](FIFTEEN.md#the-four-templates).
For a vertex-critical nine-chromatic biplanar graph J on fourteen
vertices with 65 edges, the complement consists of three isolates
and an eleven-vertex triangle-free component H with 26 edges and
maximum degree five. Again call the isolates hubs.

For any edge ab in H, the graph M = H − {a,b} has nine vertices,
at least 26 − (5 + 5 − 1) = 17 edges and maximum degree five.

* If M is bipartite, the two parts have sizes four and five, since
  a smaller part of order three or less could account for at most
  fifteen edges. At most three edges are missing between the parts.
  After deleting any vertex of the larger part Hall's condition
  holds, since failure for k vertices would cost k(5−k) ≥ 4
  omissions for 1 ≤ k ≤ 4.
* Otherwise a shortest odd cycle has length five. Length seven
  permits at most 7 + 2·3 + 1 = 14 edges and length nine permits
  only nine. Outside a shortest five-cycle are four vertices
  with at most eight cycle contacts and four internal edges.
  Equality is necessary to reach seventeen. Those four form a
  four-cycle, since a triangle-free graph on four vertices with
  four edges has a cycle and this cycle uses all four. Each vertex
  has two contacts. Deleting a pentagon vertex leaves a four-vertex
  path and a four-cycle that can be matched separately. Deleting a
  four-cycle vertex leaves a path on three vertices. Match one
  end to the pentagon and use the remaining edge and a perfect
  matching of the four remaining pentagon vertices.

Thus M is factor-critical or has five independent vertices each
of which can be exposed by a matching of four edges.

### The nine-element rainbow set

Consider the final configuration of [the order-fifteen argument](FIFTEEN.md#checking-the-possible-attachments).
There is an extra vertex v with five nonneighbors T in J.
If T includes a hub every coloring of J extends as above.
Otherwise, to give a nonadjacent pair a,b in J the same color,
apply the eleven-vertex lemma. In the factor-critical case expose
any member of T other than a,b. In the other case at least one
of the five independent exposable vertices belongs to T, since
otherwise they form a nine-clique with the three hubs and v.
Restore ab as a pair and assign v to the exposed singleton class.
Pairs consisting of v and a member of T can also share a color by
criticality of J. Again the specified rainbow set would be a
nine-clique. This proves the needed exclusion without a count of
the attachments.

### The two required singleton colors

Finally take [the order-fourteen core in the three-run argument](ORDERS.md#why-two-forced-singleton-colors-are-impossible).
Here the extra vertex z has **six** nonneighbors T in H and is
adjacent to all three hubs. Two distinct vertices u,v in T are
nonadjacent in H. Both must be blocked. In other words, for each of
them no matching of five edges in H exposing it may use a pair
contained in T. Any such pair would give z another available color.
The five vertices of H outside T cannot be independent, by the same
nine-clique bound.

Write A₀,B₀,C₀,D₀,E₀ for the five nonempty parts of H along
a five-cycle. Consecutive parts are joined completely and there
are no other edges. Their sizes in order are

```text
a, 4, c, 1, 1,       a + c = 5.
```

Indeed in [the four templates](FIFTEEN.md#the-four-templates), the
three outside vertices adjacent to 0 and 2 join the part of 1.
Those adjacent to 1 and 3 join 2, and those adjacent to 1 and 4
join 0.

An edge inside T cannot join two parts of size at least two.
Deleting its ends leaves all five parts nonempty, hence still
an odd cycle. By the lemma the remainder is factor-critical.
At least one of u,v is outside the edge since they are nonadjacent.
Expose that vertex and restore the edge, contradicting blockage.

* Suppose a,c ≥ 2. If T meets B₀ it avoids both A₀ and C₀, so
  its six members exhaust B₀,D₀,E₀. This leaves the independent
  five A₀ ∪ C₀ outside T. Thus T avoids B₀. It must contain both
  singleton parts D₀ and E₀, since either one together with B₀
  would give five independent vertices outside T. Delete the
  vertices of D₀,E₀. What remains is the complete bipartite graph
  on B₀ and A₀ ∪ C₀. Every member of T on the latter side can be
  exposed while using D₀,E₀ as a pair. Only the two adjacent
  endpoints could be blocked, impossible.
* Otherwise reflect the cycle so a = 1, c = 4. Since T has six
  members it meets one of the two parts of size four, and cannot
  meet both. By the reflection exchanging B₀,C₀ and A₀,D₀ we may
  suppose T meets B₀ and avoids C₀. Both singleton parts A₀ and E₀
  must belong to T since either forms an independent five with C₀.
  Pair their vertices. The remaining complete bipartite graph has
  parts C₀ and B₀ ∪ D₀. Every remaining member of T belongs to the
  larger part and can again be exposed. Only two adjacent vertices
  could be blocked.

This excludes two nonadjacent blocked vertices in all four templates.
The finite checks also give the counts of individual attachments,
which these arguments do not require.

# Excluding equality at fifteen independent triples

**Proposed conditional result.** Suppose A has order nineteen in a
minimum-order counterexample with one of the [seven connected cut
patterns](SEVEN-WALKS.md). If A contains an independent four and
every two of its independent triples meet, then **A has at least
sixteen independent triples**.

The [four-clique argument](FOUR-K.md) gives fifteen. Here we exclude
equality by hand. This does not increase the proposed order bound of
38 for the seven cuts. The proof and its inputs need independent review.

## What equality would require

Write G for the complement of A. Its independence number is at most
eight. Call an edge of G *usable* if its ends can be together in a
partition of G into nine cliques, allowing singletons. The [prescribed
eight-set](SEVEN-WALKS.md#internal-chromatic-numbers-and-degrees) S
contains an edge of G, yet none inside S is usable. We will show that
every edge is usable.

Assume there are exactly fifteen triples. Use the [sixteen-vertex
reduction](FIFTEEN-A.md#the-sixteen-vertices), its exclusion of the
bipartite case and its [bound on singles](FIFTEEN-A.md#why-there-is-a-five-cycle).
We do not need to choose a five-cycle.

* There is a triangle C of labels. The graph F = G − C is triangle-free
  and nonbipartite. Adjacent vertices in F have disjoint sets of contacts
  in C.
* The independent eight M contains three **full** vertices seeing all
  labels and five **doubles** seeing two each. Call the other eight
  vertices of F the **rows** R. A **single** is a row seeing one label.
  The other rows are **blank**. There are s singles, with 0 ≤ s ≤ 5,
  and e(F) = 52−s ≥ 47.
* Every row has a neighbor in M, or we could add it to M. Every
  neighborhood in F is independent, so degrees are at most eight.
  For a vertex with a contact, add any one of its labels to its
  neighborhood to see that its degree in F is at most seven.

A perfect matching of F together with C gives nine cliques. A matching
of size seven also suffices if its two unmatched vertices together see
all labels. Distribute the labels between these two vertices, assigning
any desired contact first. This makes every matching edge and every
contact at the two unmatched vertices usable.

## A perfect matching

Use Hall's theorem on edges between M and R. If it fails, take c
members of M whose neighbors fit into c−1 rows. Delete these vertices
and those c−1 rows. Only edges incident to the deleted rows are lost.
The remaining 17−2c vertices have independence number at most 8−c,
since we can adjoin the c deleted members of M. Their maximum degree
is at most 8−c.

For c = 3,4,5,6 this gives

```text
e(F) ≤ 8(c−1) + ⌊(17−2c)(8−c)/2⌋ = 43,42,42,45 respectively.
```

For c = 2 the remaining thirteen vertices are nonbipartite by the
independence bound. The [shortest odd cycle estimate](FOUR-A.md)
gives at most 37 edges there, hence at most 45 in F. For c = 7 the
two remaining rows both see the sole remaining member of M and so
are independent. They enlarge the deleted seven to an independent
nine. For c = 8 a row has no neighbor in M.

### An isolated member of M

For c = 1 the isolated vertex leaves a graph on fifteen vertices of
independence number at most seven. It is nonbipartite, has at most
50 edges by the same odd cycle estimate, and has maximum degree at
most seven. Thus s ≥ 2. Count at most 7(8−s) edges at blank rows.
At least 6s−4 edges must go from singles to doubles or between singles.

If at least two labels occur on singles, each double can see at most
s−1 singles. Mantel's theorem gives a combined upper bound of
5(s−1)+⌊s²/4⌋. For s = 2,3,4 this gives 6,12,19, below the required
8,14,20. At s = 5 equality would require all five doubles to see
four singles each. Those four must carry the same label, leaving the
fifth single without a neighbor in M.

Thus all singles have the same label and are independent. Let Z be
the blanks and write d_M for degree into M. Counting edges exactly gives

```text
Σ over singles (5−d_M) + Σ over Z (7−deg_F) + e(F[Z]) = 4−s.
```

If a blank z sees a single with t neighbors in M, then z misses those
t among the seven remaining members of M. Hence
deg_F(z) ≤ 7−t+s+deg_Z(z). Since e(F[Z]) ≥ deg_Z(z), the left
side of the displayed identity is at least
(5−t)+(t−s) = 5−s, impossible. Now two adjacent blanks would have
at most seven neighbors in M between them. Their degrees within Z
sum to at most e(F[Z])+1. This forces the left side to be at least
14−7−1 = 6. Consequently R is independent, contradicting
nonbipartiteness.

This proves Hall's condition. Fix a perfect matching with pairs
mᵢ rᵢ, with mᵢ in M and rᵢ in R. All edges in C are usable. Removing
a matched edge at a full vertex or a single makes all contacts of
that pair usable, since the mate of a single sees the other two labels.

## Closed sets of matched pairs

Here is a counting observation we will also use later. Let W be an
induced graph consisting of q matched pairs, with independence number
at most q. Let f count its full vertices and u its singles. Its maximum
degree is at most q. If its rows induce b_W edges, summing their degrees
gives e(W) ≤ q²−b_W. Each single misses the f full vertices, giving
e(W) ≤ q²−fu+b_W. Thus

```text
e(W) ≤ q²−fu/2.                                             (1)
```

Direct i to j whenever mᵢ sees rⱼ. Call an index set J closed if
no arc leaves it. Suppose J is nonempty and all its members of M
are doubles. Put c = |J| and let W consist of the remaining pairs.
An independent set in W can be enlarged by adjoining all of M indexed
by J. Thus (1) applies with q = 8−c and f = 3. Put u equal to the
number of singles in W and b_J equal to the number of edges within
the rows of J.
All edges outside W are incident to rows of J, so

```text
52−s ≤ 8c−(s−u)−b_J + (8−c)²−3u/2,
c(8−c) + b_J + u/2 ≤ 12.                                   (2)
```

As c ≤ 5, either c = 1 or c = 2. For c = 2 we have b_J = u = 0,
and W has 36 edges. Since e(W) + b_W ≤ 36, we have b_W = 0.
Every possible edge across the two parts of six must be present. The two doubles indexed
by J must miss different labels. Otherwise those two doubles, the
six blank rows of W and the common missing label are independent.

### Edges within R

For an edge rᵢ rⱼ replace the two incident matching edges by this edge,
freeing mᵢ and mⱼ. If a full vertex is reachable from either index,
take a shortest path from the two starting indices to such a vertex.
The path avoids the other starting index. Each arc lets us pair the
current free member of M to the next row, freeing its former mate.
At the end a full vertex is free, making the edge usable. Otherwise
the reachable indices form a closed set of doubles with c ≥ 2 and
b_J ≥ 1, contrary to (2).

### Edges between M and R

Consider an edge mᵢ rⱼ outside the matching. A path from j to i
would give a directed cycle with the arc from i to j. Reassigning
mates around the cycle uses the requested edge. Otherwise let J
consist of all indices reachable from j, including j. Insert mᵢ rⱼ
in place of the two incident matching edges. We can free any desired
member of M indexed by J by following a path from j as above.
If any is full we are done. Otherwise (2) applies.

For c = 2 the row rⱼ cannot see a row of W, since mᵢ sees them all.
As F is nonbipartite, there must be an edge within R. It must join
the other row of J to a row of W. Use that edge and mᵢ rⱼ, then
match the remaining five pairs of vertices in W across its complete
cut. The two unmatched doubles of J cover C. Thus the only case
left here is c = 1, when mⱼ is a double of degree one in F.

## A near-perfect matching lemma

We use the odd-order, one-unmatched-vertex case of the Gallai–Edmonds
structure theorem. See L. Lovász and M. D. Plummer, *Matching Theory*
(1986), §3.2. Here is the statement and a derivation from Tutte's
perfect matching theorem so the exact version can be checked directly.

Let X have a matching missing just one vertex. Write D for the vertices
which can be left unmatched by such a matching, L for their neighbors
outside D, k = |L|, and Y = X − (D ∪ L). Then

1. X[D] has k+1 components, each factor-critical, meaning that deleting
   any one vertex of that component leaves a perfect matching there.
2. Every near-perfect matching pairs L into distinct components of
   X[D] and matches Y internally.

To see this, choose an inclusion-maximal set U such that X − U has
|U|+1 odd components. There can never be more, by counting with the
given matching. The empty set works by parity. There are no even
components left, since adding any vertex of one to U would give at
least one more odd component. Each odd component is factor-critical.
Otherwise, after removing one of its vertices, Tutte's theorem and
parity would give a further deletion of t vertices leaving at least
t+2 odd components there. Adding those t+1 vertices to U would
contradict maximality.

The given matching pairs U into distinct components and leaves one
component without such a pair. In the incidence graph between U and
the components, start at that component and follow alternating paths,
using unmatched incidences toward U and matched incidences back.
Each reached vertex of U brings in precisely its matched component.
Thus there is one more reached component than reached vertices of U.
By switching along a path, any reached component can be left without
a pair to U. Factor-criticality then lets any vertex there be exposed.
All neighbors outside the reached components are precisely the reached
vertices of U. Counting the reached odd components shows that every
near-perfect matching must pair these neighbors to distinct reached
components and leave the one unmatched vertex in a reached component.
This identifies their union as D and proves both assertions.

### How the lemma is used

In both applications below, X inherits a matching missing just one
row from the fixed matching. Thus Y consists of y original matched
pairs. We are seeking an exposed vertex that sees a particular label
p. Suppose there is none. No vertex of D sees p, so every full vertex
of X lies in L or Y.

In our triangle-free graphs a nonsingleton factor-critical component
has at least five vertices. If there is one, then
2y ≤ |X|−2k−5. For an upper bound, count incident edges at L, at
most y² edges in Y, and at most

```text
⌊(|X|−2k−2y)²/4⌋
```

edges in D. The last bound applies Mantel's theorem to the k+1
components of D and concentrates all surplus vertices in one of
them. The successive differences of ⌊n²/4⌋ are nondecreasing.
We may also bound all of X − L together by ⌊(|X|−2k)²/4⌋, merging
Y into one component before concentrating. If all components of D
are singletons, an independent set in Y can be enlarged by all k+1
vertices of D.

## A double of degree one

Return to the outstanding edge mᵢ rⱼ. Put m = mⱼ, r = rⱼ, x = mᵢ.
The sole neighbor of m in F is r. Write p for the label missed by m.
Reserve the edge xr and set

```text
X = F − {m,r,x},     |X| = 13.
```

The original matching leaves just the former mate of x unmatched
in X. If we can expose a vertex seeing p, it and m can take C.
Suppose this fails and use the near-perfect matching lemma.

Write s′ for the singles still in X. The independence number of X
is at most seven since we may add m. Thus all degrees in X are at
most seven. The edges lost from F are exactly those at r or x,
counting xr once. Since x has degree at most seven and r has degree
at most 8−(s−s′),

```text
e(X) ≥ 52−s − (8−(s−s′)+7−1) = 38−s′.                   (3)
```

Choosing one vertex in each component of D and adding both m and p
gives an independent set in G. Hence k ≤ 5.

If L contains a full vertex, it has at most 7−s′ neighbors, as X
has only seven rows and a full vertex cannot see singles. Therefore

```text
e(X) ≤ 7k−s′ + ⌊(13−2k)²/4⌋ ≤ 37−s′
```

for k = 1 through 5, contradicting (3). Otherwise Y contains at
least two full vertices, so y ≥ 2. With a nonsingleton component
of D we have y ≤ 4−k. For these few values

```text
e(X) ≤ 7k + y² + ⌊(13−2k−2y)²/4⌋ ≤ 24.
```

Thus D consists of singletons. Here y = 6−k and k ≤ 4. The
independence number in Y is at most 7−(k+1) = y. Of the seven
rows in X only k+1 are outside Y, so (1) gives

```text
e(X) ≤ 7k + (6−k)² − s′ + k+1 ≤ 37−s′,
```

again impossible. This settles every edge of F.

## Contacts of a double

Fix any double m and its missing label p. This time set X = F − m.
We have |X| = 15 and

```text
e(X) ≥ 45−s ≥ 40.                                        (4)
```

If a near-perfect matching exposes a vertex seeing p, we can use
either contact of m by distributing C. Assume no such exposure is
possible. Apply the lemma with the original matching minus the pair
at m. The originally unmatched row belongs to D. It is blank, since
its only possible contact as a neighbor of m was p. Taking one
vertex from each component of D together with p gives k ≤ 6.

### A nonsingleton component of D

We would have y ≤ 5−k. If y = 0, all three full vertices belong
to L, so 3 ≤ k ≤ 5. Each has degree at most min(7,8−s), giving

```text
e(X) ≤ 8k − 3 max(1,s) + ⌊(15−2k)²/4⌋
     ≤ 46 − 3 max(1,s) < 45−s.
```

If y ≥ 1, use

```text
e(X) ≤ 8k + y² + ⌊(15−2k−2y)²/4⌋.
```

For k = 1,2,3,4 and 1 ≤ y ≤ 5−k the respective maxima are
39,37,37,39. At k = 0 all three full vertices are in Y, so
3 ≤ y ≤ 5 gives at most 31. All contradict (4).

### Singleton components with k positive

Now y = 7−k. Let d count members of M in D. Their original matched
rows are precisely the d rows of L. Indeed each vertex of L is
matched into D, every vertex of D except the originally unmatched
row is matched into L, and every original pair joins M to R.
Every neighbor in F of a member of M in D lies among these d rows,
since the discarded m belongs to M. Thus if d > 0 their indices
form a closed set of doubles all missing the same label p. By
(2) and the distinct-label condition in the two-pair case, d ≤ 1.

Suppose Y contains at least two full vertices. Since Y has
independence number at most 8−(k+1) = y, (1) applies. Write
s_D, s_L, s_Y for the singles in the three sets. Of the k+1−d
rows in D, one is the unmatched blank, so s_D ≤ k−d. Each of
the k−d members of M in L has degree at most seven. Count at
most eight per row of L, subtracting one for each single. Then

```text
e(X) ≤ 7k+d−s_L + (7−k)²−s_Y
     ≤ 8k + (7−k)²−s ≤ 44−s,
```

where 1 ≤ k ≤ 5. This contradicts (4).

Otherwise L contains at least two full vertices, so

```text
e(X) ≤ 7k+d − 2 max(0,s−1) + (7−k)².
```

For k = 2,3,4,5,6 the term 7k+(7−k)² is 39,37,37,39,43.
The only way to reach (4) is k = 6, d = 1, s = 1 with equality
throughout. Equality requires L independent and its sole row blank
of degree eight. The full vertices in L must each have degree seven,
so they see all seven rows outside L. Those rows too must be blank,
contradicting s = 1.

### A single exposed vertex

Finally k = 0 with D a singleton. Its vertex is the unmatched blank
row r, isolated in X. The graph Y = F − {m,r} has fourteen vertices,
independence number at most seven and at least 45−s edges. Every
independent seven there sees every label of C, since adjoining r
and a missing label would give an independent nine in G.

For s ≤ 1 the edge count is at least 44. The shortest odd cycle
bound gives at most 43 in the nonbipartite case. Thus Y has two
parts of seven. Splitting its seven members of M between the parts
would cost at least six of the 49 possible edges, impossible.
The part consisting of rows cannot see all labels with s ≤ 1.

For s ≥ 2 the 7−s blank rows of Y account for at most 7(7−s)
edges. At least 6s−4 edges must go between singles or from singles
to the remaining four doubles. If two or more labels occur on
singles, the upper bound 4(s−1)+⌊s²/4⌋ falls short for each
s = 2,3,4,5. With one label there are at most 4s such edges.
This leaves only s = 2 with equality. Each single sees all four
doubles, each blank has degree seven, and there is no edge between
blanks. A blank seeing a single would miss all four doubles and
have degree at most five. Hence the seven rows are independent,
yet together see only one label. This is the last contradiction.

## Conclusion

The perfect matching settled the full and single contacts, and the
last argument settles the doubles. Thus all contacts, all edges
within C and all edges within F are usable.
This contradicts the prescribed set S. Consequently fifteen triples
are impossible under the stated assumptions. The [finite check](CYCLE15.md)
reaches the same contradiction. The [next case](SIXTEEN-NOTES.md)
needs separate review. Neither proof here handles the absence of an
independent four or a pair of disjoint triples.

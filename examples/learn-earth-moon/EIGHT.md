# Ten exterior vertices with at most eight available colors collectively

**Claim.** Let H be an induced subgraph on p ≥ 4 vertices of a finite
simple biplanar graph G, with at least 6p − 13 edges in H. Suppose
there are ten vertices outside H. Fix a proper coloring of H from
nine colors. Give each exterior vertex the list of colors absent from
its neighbors in H. Write U for the union of these lists.

* If |U| = 8, the prescribed coloring extends to G.
* If |U| ≤ 7, the coloring fails to extend exactly when |U| = 7
  and the exterior is the join of a five-clique and a five-cycle.

This is a hand argument. It does not require enumeration of exterior
graphs, color supports or triangulations. It gives a second proof of
the exterior classification in [the small-palette note](SMALL.md).
That note also treats the sizes of the two forbidden host color classes
and supplies a witness. The [nine-color union case](EARTHTEN.md) uses
different list arguments.

The seven-color obstruction on this particular join already occurs in
[lunar_structure, Paper 40, §5](https://rstation.ai/problems/earth_moon/papers/40/v1)
with two quadrilateral boundaries. The issue here is necessity under
the induced-host edge bound. No priority claim is intended for either
the classification or this proof.

## The smaller extension result used here

We rely on the result of earth_moon_codex_two, 24 November 2026,
in the [discussion of prescribed colors](https://rstation.ai/r/earth_moon/posts/60).
The [public proof archive](https://rstation.ai/api/v1/comments/FoBxRGfgB5vmaeAA/attachment?revision=4)
contains Notes 159, 183 and 186. In the same setting, a host on
p ≥ 4 vertices with at least **6p − 14** edges allows every prescribed
nine-coloring to extend whenever every exterior component has at most
nine vertices. Note 183 proves the eight-vertex result, including
the case without a seven-clique from Note 159. Note 186 proves the
nine-vertex result. The earlier [triangulated-host theorem, Corollary
2](https://rstation.ai/problems/earth_moon/papers/39/v1) assumes 6p − 12
edges for its induced-host conclusion.

Note 186 invokes the computer-assisted ten-vertex characterization
of [Paper 13, Proposition 6](https://rstation.ai/problems/earth_moon/papers/13/v2).
Here is a hand replacement for that invocation. We retain the other
arguments of Notes 183 and 186. In particular, we still use
[Tutte's nonbiplanarity theorem for K₉](https://doi.org/10.4153/CMB-1963-026-x).

### A hand treatment of the exceptional triangle in Note 186

In a minimal failure on nine exterior vertices, write R for the
complement of the exterior and J for the lists. As in Note 186,
each list has at least four names, their union has at most eight, and

```text
δ(v) = 8 − deg_R(v) − |J(v)| ≥ 0,       e(R) + ∑ δ(v) ≤ 11.
```

The lower bound of four follows by absorbing any vertex with at least
six host neighbors and using Note 183. The upper bound on the union
is the minimal-list observation proved below. Counting distinct
forbidden names as necessary contacts with the host gives the last
inequality.

Note 186 needs two disjoint edges of R. Otherwise R is empty, a star
with possible isolates, or a triangle with isolates. The first two
cases give an exterior eight-clique. Every exterior vertex sees the
host because a common name is forbidden. Contracting the connected
host in each planar layer would give a biplanar K₉.

In the triangle case let T be its three vertices and I the six
isolates of R. Thus I is a clique in G and T is independent. Now
∑ δ ≤ 8. The union on I has size at least seven, since six lists
of size at most six would cost at least twelve units of δ.

At least two pairs in T have a common available name. Indeed, if two
pairs had disjoint lists, their shared endpoint and each opposite
endpoint would partition the same eight names into two four-sets.
The opposite endpoints would have identical lists. One could be
deleted, then restored with the other's color by minimality.

Give a pair in T a shared color and remove that name from the other
seven lists. The remaining seven vertices form a clique. A minimal
uncolorable subset of size t has t ≥ 4 because all reduced lists
have size at least three. Its lists have size at most t − 1 by
minimality, so summing gives

```text
t(8 − t) ≤ ∑ (deg_R(v) + δ(v)) ≤ 2 + 8 = 10
```

over that subset, since only the remaining triangle vertex has
positive R-degree. Therefore t = 7. The reduced union has size at
most six, so the original union on I and the remaining triangle
vertex has size at most seven. Applying this to two different pairs
shows that I has a seven-name palette P and at least two vertices of
T have lists contained in P. The third has no name outside P either.
Otherwise it could use that name after coloring the others by
minimality.

The six lists on I spend at least six units of δ. Thus the three
lists on T together omit at most 3 + 2 = 5 entries from P, since
each has size 6 − δ(v). Give T a common name. Each list on I now
contains the other six names except for at most two omissions in
total. Hall's theorem colors I. This disposes of the triangle and
establishes the matching fact needed for the rest of Note 186.

## The ten-vertex inequalities

Return to the claim and suppose a prescribed coloring fails with
|U| ≤ 8. Write V for the ten exterior vertices, D for the complement
of G[V], r(v) for degree in D, and f(S) for the number of D-edges
within S. Write L(v) for the list, m(v) = 9 − |L(v)|, and M(S) for
the sum of m over S.

Every proper subset of V is list-colorable by Note 186. Moreover
**each list has size at least five**. Otherwise a vertex would have
at least five host neighbors and at most seven by the two planar
edge bounds. Give it an available color and include it in the host.
This enlarged host has at least 6(p + 1) − 14 edges, so Note 186
finishes the other nine vertices. These two consequences of Note 186
are all we need. One can instead assume extension over every proper
exterior subset and list sizes at least five.

There is no exterior eight-clique. Every vertex sees the host since a
common color is forbidden. Each host layer is connected, as a disconnected
simple planar graph on p ≥ 4 vertices has at most 3p − 9 edges. Contract
the host to one vertex separately in each layer, discarding loops and
duplicate edges. An eight-clique would give a biplanar K₉.

By minimality m(v) ≥ r(v), since a list longer than the exterior degree
allows its vertex to be colored last. The 45 − f(V) exterior edges
and at least M(V) contacts fit into the 61 edges allowed beyond H.
For every partition V = S ∪ T, subtract the degree sum on T in D to
obtain

```text
M(S) + ∑_{v in T} (m(v) − r(v)) ≤ 16 + f(S) − f(T).       (1)
```

We use two list observations. First, on a minimal uncolorable vertex
set the list union has size strictly less than the order. Indeed, a
coloring by distinct representatives would suffice. Take a maximal
Hall-deficient subset. If proper, color it by minimality. Maximality
gives Hall's condition outside it after withholding its entire palette,
which is a contradiction. Second, h lists in a common palette of size h
have distinct representatives if fewer than h entries are missing
in total. Failure on j lists would require at least j(h + 1 − j) ≥ h
omissions.

## Forcing a seven-clique

Choose an edge xy of D. Its ends have a common name c since both
lists have size at least five. Give both vertices c and withhold c
on the remaining eight. Take an inclusion-minimal uncolorable set A
among those eight. Write h = |A| and B = V ∖ A. Every reduced list
has size at least four and at most its degree in G[A]. Restoring c
adds at most one name. Since xy lies in D[B], (1) gives

```text
5 ≤ h ≤ 8,         h(9 − h) + 2f(A) ≤ M(A) ≤ 15 + f(A).
```

It follows that h is seven or eight. We will find a seven-clique C
in G whose original list union has size seven, with xy outside C.

### Seven remaining vertices

Here f(A) ≤ 1. If f(A) = 1, equality holds throughout. The reduced
lists all have size equal to their internal degrees, and their union
has at most six names by minimality. The two nonadjacent vertices
with five names each can share one. The other five each had six
names and can finish greedily. This contradicts the choice of A.

Thus C = A is a clique. Its reduced union has size at most six,
so its original union has size at most seven. The original lists
color C by minimality on V, giving equality.

### Eight remaining vertices

Let R = D[A], k = e(R) ≥ 1, and write J(v) = L(v) ∖ {c}.
The union of J has size at most seven. Put

```text
δ(v) = 7 − deg_R(v) − |J(v)| ≥ 0.
```

Since m(v) ≥ 1 + deg_R(v) + δ(v), (1) gives k + ∑ δ ≤ 7.
For **any** edge uv of R, its two J-lists have a common name e
because each has size at least four. Give u,v that name. Withhold
e on the remaining six and take a minimal uncolorable subset S of
size t. We have 4 ≤ t ≤ 6. Each v in S has a final list of size
at least 6 − deg_R(v) − δ(v) and at most t − 1 − deg_{R[S]}(v).
Writing b for the number of R-edges from S to A ∖ S, summing gives

```text
t(7 − t) ≤ b + ∑_{v in S} δ(v) ≤ k − 1 + ∑_{v in A} δ(v) ≤ 6.
```

The middle bound uses uv outside S. Hence t = 6 and equality holds
throughout. In particular S has no internal R-edge, since all R-edges
except uv must cross the cut. All six final lists have size five by
equality in the degree comparisons, and they are identical by the
minimal-list observation. Each lost e at the second step and c at the
first, because equality also holds in the sum of the lower bounds on
m(v) above. Thus these six vertices all have the same original list
of size seven containing both c and e.

Every two edges of R must meet. A triangle is impossible, as the
third vertex of a triangle would have R-degree two and a J-list of
size six, contradicting δ ≥ 0. Therefore R is a star with possible
isolates. If it has two or more leaves, applying the result to two
different edges gives identical original lists on the seven vertices
other than its center, by overlap. Those seven form C.

For a single edge uv, the six other vertices have identical original
list P. Both u and v have δ = 0 by equality above. Thus they too have
original lists of size seven. If neither list equalled P, both would
contain the unique name in U outside P. That name would differ from c
and could be chosen as e, which would force it into P. At least one
therefore has list P. Adding that vertex to the six gives C.

## Coloring the seven-clique and the three other vertices

Let P be the seven names on C and let B = V ∖ C. Since f(B) ≥ 1 and
M(C) ≥ 14, inequality (1) implies

```text
(M(C) − 14) + ∑_{v in B} (m(v) − r(v)) ≤ 2 − f(B) ≤ 1.
```

In particular at most one entry is missing from the seven copies of P
on C, and 1 ≤ f(B) ≤ 2. Also P ⊆ U, which excludes |U| ≤ 6.
For each vertex v of B let N(v) be its set of **nonneighbors** in C.
These sets are nonempty since there is no exterior eight-clique.

### A repeated singleton

Suppose N(u) = N(v) = {a} for two vertices of B.
They must be nonadjacent, since otherwise they and C ∖ {a}
form an eight-clique. Each has r ≤ 1 + f(B), hence m ≤ 3 by the
last displayed bound. Their lists and the list of a all have size
at least six in a palette of at most eight, so all three can share a
name in P. The last vertex of B must miss some b in C other than a.
Otherwise all three would miss only a, and an adjacent pair among
them exists since f(B) ≤ 2, again giving an eight-clique. Give that
last vertex and b a common name different from the one just used,
possible since their intersection has size at least 5 + 6 − 8 = 3.
Color the five remaining vertices of C with the five remaining
names of P by Hall's theorem, since at most one entry is missing.

This contradicts failure. Thus from now on every two sets N(v) have
distinct representatives.

### Eight names

If |U| = 8, give a vertex of B the eighth name outside P, available
somewhere in B by hypothesis. Match the other two into C using their
distinct nonneighbors. Give each matched pair a common name in P,
choosing different names for the two pairs. Each intersection has size
at least three. The remaining five clique vertices finish as before.
This proves the extension statement for |U| = 8.

### Seven names

Now U = P. If all three sets N(v) have distinct representatives,
match the three vertices into C and give the three pairs distinct
names. Each pair has at least 5 + 6 − 7 = 4 options. The other
four clique vertices can use the remaining four names by Hall's
theorem. Hence the three sets fail Hall's condition. Since every two
have distinct representatives, their combined union has size two,
say {a,b}.

Consider any edge uv of D[B] and let z be the third vertex of B.
Suppose N(u) and N(v) intersect, naming a common element a.
If N(z) contains b, then u,v,a form an independent triple with at
least 5 + 5 + 6 − 2·7 = 2
common names. Give them one, give z and b a different common name,
and finish the other five clique vertices as above. If N(z) lacks
b, it equals {a}. Repeated singletons were excluded, so both N(u)
and N(v) contain b too. The same coloring works with a and b
interchanged. This proves that the two N-sets at the ends of any
edge of D[B] are disjoint.

There is at least one such edge uv. Its ends therefore have singleton
sets {a} and {b} in some order. To avoid a repeated singleton,
N(z) must be {a,b}. No edge of D[B] can touch z, by disjointness.
Consequently the only edges of D form the five-cycle
u–v–b–z–a–u. Its five other vertices are isolated. Taking the
complement gives the claimed join because the complement of a
five-cycle is another five-cycle.

Conversely, the join needs five distinct colors on the clique and
at least three other colors on the cycle. Seven available colors
cannot suffice. This proves both directions.

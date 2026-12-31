# Two disjoint triangles on thirteen vertices

**Proposed lemma.** Let H be a graph of order thirteen with at least
34 edges, maximum degree at most six and independence number at most
six. If it contains two disjoint triangles, its vertices can be
partitioned into at most six cliques. This is a hand argument for
the same complement setting as [three disjoint triangles](TRIANGLES3.md).

Suppose no such partition exists. Fix disjoint triangles T and U and
write M for the induced graph on the remaining seven vertices. Call
the parts of a clique partition classes. More than one vertex of
the same triangle may join an existing class if each sees the entire
class, since they see one another.

M is triangle-free by the three-triangle lemma. Its matching number
is at most two, as three pairs with the remaining singleton and
T and U would use six classes. Write m for its edge count.
Each triangle accounts for at most fifteen edges by the degree bound.
Thus m ≥ 4. Put

```text
w = edges between T and U + sum of degree shortfalls from six on T and U.
```

Counting the edges of H gives 30 + m − w, so w ≤ m − 4.
Each triangle vertex can send at most four edges to M. Its shortfall
from four is its degree shortfall plus its number of edges to the
other triangle. These shortfalls sum to at most w on either one
triangle, and to at most 2w across both.

## If M has no two disjoint edges

M is a star with center z, possibly with isolates, and 4 ≤ m ≤ 6.
Let I be the six vertices outside z in M. A list at a triangle
vertex will mean its set of neighbors in I. Across the six lists,
the total loss from four entries per list is at most

```text
2w + (6 − m) ≤ m − 2 ≤ 4.
```

Each list has size at least two. For m ≤ 5 the loss on any one list
is at most w+1 ≤ 2. For m = 6 the center is saturated so it costs
nothing from the lists.

Start six classes with the vertices of I. Put z in a leaf class,
choosing a leaf outside all lists of size two. There are at most
two such lists, and two occur only for m = 6. Avoid that class
henceforth. Every remaining list has at least two entries among
the five remaining classes.

Assign two of those five classes to the triangle with smaller total
loss and three to the other. Of the ten ways to split them, a vertex
on the two-class side rules out at most one if its original list
had four entries, and at most three otherwise. That triangle lost
at most two entries in total, so rules out at most seven splits.
On the three-class side each vertex rules out at most one split,
and none if it originally had four entries. If the first triangle
lost two entries the other lost at most two, so at most nine splits
fail altogether. If the first lost at most one it rules out at most
five splits, leaving room even for three further failures. A valid
split lets each vertex join a class on its assigned side, as required.

## A two-vertex cover

We may take two disjoint edges in M and start five classes with
those pairs and the three remaining singletons. Every triangle vertex
with at least three neighbors in M can join one of the five, since
it sees a singleton or both ends of a pair. If all members of one
triangle could join, the other triangle could be a sixth class.
Thus each triangle contains a vertex with at most two neighbors
in M. These two vertices cost at least four shortfalls combined,
with at most their mutual edge counted twice. So w ≥ 3 and m ≥ 7.

Now M is bipartite. Otherwise a shortest odd cycle has length five
by the matching bound and is chordless. Any further edge would give
a third match by using that edge and two edges of the cycle.
By the bipartite matching theorem M has a cover S of size two.
Here I denotes the other five vertices of M, independent. The two
vertices of S are nonadjacent since otherwise their lists in I
would be disjoint, giving at most six edges in M. Thus 7 ≤ m ≤ 10
and their list lengths sum to m, each at most five.

We claim that each triangle contains a vertex with no neighbor
in I. For a contradiction fix one triangle all of whose lists in
I are nonempty. Match the two members of S to distinct vertices of I.
In the resulting five classes only triangle vertices with at most
two neighbors in M need attention, as above. Call those vertices
small.

* For m = 7 there is at most one small vertex in this triangle
  since w ≤ 3. We can leave any one neighbor in its list as a
  singleton. Each S list has size at least two and their union
  has size at least four.
* For m = 8 there are at most two small vertices. There are at
  least twelve ordered matchings for S, since its list sizes are
  3,5 or 4,4. If there is only one small vertex, leave one of its
  neighbors as a singleton. With two small vertices each has
  exactly two neighbors in M by w ≤ 4. If both neighbors lie
  in I, it can fail to join only when both are used by S, costing
  at most two matchings. If one is in S and one in I, it can fail
  only when the I neighbor is matched to the **other** vertex of S,
  costing at most four matchings. Thus some matching works.
* For m = 9 or 10 every unordered pair of I can be used for S.
  The total loss from four per list on our triangle is at most
  w + (12−m) ≤ 8. A one-entry list rules out four pairs if
  we insist on hitting an unused singleton, a two-entry list
  rules out one, and a larger one none. With two one-entry lists
  their exclusions overlap, so even with a two-entry third list
  at most eight pairs fail. With at most one one-entry list at
  most six fail. Three one-entry lists would cost nine losses.

In each case we can assign the triangle and keep the other one
as a class, proving the claim by contradiction.

## The two vertices missing I

Choose a in T and b in U with no neighbors in I. They are adjacent,
since otherwise I with a,b is independent of size seven. Call the
other four triangle vertices the four remaining vertices. Let u
be the number of edges from a,b to S. Let c count edges between
the two triangles with both ends among the four remaining vertices,
and s be the sum of degree shortfalls from six on those four.

Each of the four has two triangle edges and at most four other
edges. Their remaining incidences account for all edges outside M
except the six triangle edges, ab and the u edges to S, counting
the c edges twice. Therefore

```text
34 ≤ 6 + 1 + m + u + 16 − c − s,
so 11−m ≤ u ≤ 12−m,       c+s ≤ m+u−11.
```

At most 12−m−u edges join S to the four. Thus c+s plus the number
of such edges is at most one. Each of the four has at least two
neighbors in I. It loses at most one of its four potential entries
to a or b in the opposite triangle and at most one more to the
count just bounded. At most two lists have size two, and two such
lists require c = 1 with one of them on each triangle.

### For m = 7 or 8

Since u ≥ 3, some member of S sees both a and b. Put the three
together as the sixth class. The other member of S has at least
two choices of a class among the five singleton classes on I.
If a list of size two occurs among the four, we may arrange that
at least one such list loses no entry to that choice. Indeed
when m = 8 the other S list has at least three entries. When
m = 7 we have u = 4, so either member of S can join a,b and
we can leave the one with the longer list to choose.

Split the four unused classes into two labeled pairs, one per
triangle. If each of the four remaining vertices still has at
least two choices, each rules out at most one of the six splits.
Otherwise two lists originally had size two. This requires c = 1
and m+u ≥ 12, so m = 8 and u = 4. Consequently a and b each
see both members of S and can see at most one vertex of the
opposite triangle besides one another. Each size-two list uses
one such incidence as well as the edge counted by c. The other
two lists therefore had four entries each, retaining at least
three. They rule out no splits. The smaller lists rule out at
most three and one respectively. Thus a valid split always exists.

### For m = 9 or 10

Start with a,b as a sixth class. If one of them sees a remaining
vertex of the opposite triangle, put that vertex with them. This
leaves three of the four to be matched to I along with S.
Otherwise all four lists have size at least three, since no
incidence is lost to a or b in the opposite triangle. Two from
one triangle can share a class of I by intersection of their lists.
Treat this pair as a single request with a nonempty list, leaving
the other two lists of size at least three.

In both situations Hall's condition holds. The three requests
outside S can have distinct representatives. In the first situation
each has at least two choices and at least one has three. In the
second choose for the shared class first. Any subset of at most
four requests containing a member of S has at least four choices,
and the full set has five since one member of S sees all of I.
This finishes the six-clique partition and the contradiction.

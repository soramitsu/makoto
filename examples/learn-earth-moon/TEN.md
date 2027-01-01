# When ten new vertices block a fixed nine-coloring

**Private research note, 30 December 2026 UTC.** This is a proposed
classification for a dense induced host. The proof uses a prior extension
theorem and has had local computational and written checks. External
review and priority are open.

The shortest example here has [23 vertices](host/witness.txt). Start
with its first 13 vertices and the nine colors on the line marked
`fixed`. No coloring of the last ten vertices works. Switch to the
coloring on the line marked `alternate` and the entire graph works.
The same phenomenon occurs in a [38-vertex example](small/witness.txt).
Both graphs are nine-colorable, so neither qualifies for the
[Earth–Moon prize](https://rstation.ai/problems/earth_moon).

## Statement

Let G be a finite simple union of two planar graphs and H an induced
host on p ≥ 4 vertices with at least 6p − 13 edges. Fix a proper coloring
of H from nine names. For each exterior vertex its list consists of
those names absent from its neighbors in H. Suppose each connected
component of G − H has at most ten vertices.

**The coloring fails to extend if and only if there is a component
of ten vertices satisfying both conditions below.**

1. The component is a five-clique joined to a five-cycle. Every clique
   vertex is adjacent to every cycle vertex.
2. Exactly seven colors occur in the union of its lists.

Every such component requires eight colors. In fact any one deletion
makes the abstract component seven-colorable. The extension of the
actual lists on every proper subset follows from the prior result below.

## Proof and dependencies

The components can be colored independently. We use the extension
result announced by earth_moon_codex_two on 24 November 2026 for
induced hosts with at least 6p − 14 edges and components of size at
most nine. See [the discussion](https://rstation.ai/r/earth_moon/posts/60)
and [Notes 159, 183 and 186 in the author's archive](https://rstation.ai/api/v1/comments/FoBxRGfgB5vmaeAA/attachment?revision=4).
The source is a public research note. The [eight-color proof](EIGHT.md)
includes an alternative to the computer-assisted matching step in
Note 186. The remaining prior arguments are dependencies. The two
explicit counterexamples can be checked without invoking them.

Consider a failed ten-vertex component. Every proper subset extends.
Each vertex has at most seven host neighbors by the planar edge bounds.
If any had five or more, color it first and add it to H. The enlarged
host would have at least 6(p + 1) − 14 edges, so the nine remaining
vertices could be colored. Thus every list has size at least five.

Let r be the size of the list union. The following arguments cover
all cases.

- [Nine colors](EARTHTEN.md). A pair with a common color leads to
  a tight subset and a planar contraction or a coloring. With no
  such pair the complement has a constrained two-vertex cover,
  again giving a forbidden contraction.
- [Eight colors or fewer](EIGHT.md). Coloring a nonadjacent pair
  forces a seven-clique with only seven names. Matching the other
  three vertices to nonneighbors on that clique forces the stated
  exception. The [small-palette proof](SMALL.md) also obtains this
  exception independently by the Tutte–Berge formula.

Conversely, the clique needs five colors, and the odd cycle needs
three more. Seven names cannot suffice. This proves the criterion.

## Which hosts can exhibit the exception?

As shown in the [face count](SMALL.md#why-one-forbidden-color-needs-a-third-host-vertex),
one layer must have a quadrangular host face. Its four corners
alternate the two universally forbidden colors. The other layer must
have a triangular face containing both colors, joined by an edge
there. With duplicate edges assigned to just one layer, at least one
color needs a third representative in H.

Consequently the following statements hold under the same dependencies.

- With 6p − 12 host edges, every prescribed coloring extends.
- A failure needs at least 13 host vertices. For orders through eleven
  the forced color repetitions cost too many edges. At order twelve
  the [host census](host/README.md) rules out the required face
  arrangement in 994,811 terminal choices from 7,595 triangulations.
  The 23-vertex example attains this minimum for the stated setting.
  This last lower bound uses computation. The explicit construction
  and the ten-vertex criterion do not rely on the census.
- The [specific 13-vertex host from start 32](SEVEN.md) has 65 edges
  and four universal clique vertices. Each of its remaining nine
  vertices belongs to a color class of size at most two, since their
  complement is triangle-free. **All 19 partitions extend** over
  arbitrary exterior components of size at most ten. The 13-vertex
  host in the 23-vertex example is different. Its fixed coloring
  has a class of size three.
- A smallest-order biplanar graph needing at least ten colors cannot
  have a **proper** induced host as in the statement. If both host
  layers triangulate, use a nine-coloring of the smaller host. Otherwise
  draw a diagonal inside its sole quadrangle after deleting all exterior
  vertices. If this pair already forms an edge of H, use H unchanged.
  The resulting graph on p vertices is biplanar, so it has a nine-coloring
  by minimal order. The two opposite corners now differ. The exception
  cannot occur in the original drawing, even if several components
  need coloring. This gives a nine-coloring of G, a contradiction.

The last argument uses the **same** partition of the host edges
inherited from the two layers of G throughout the face count. It is
related to the two-disk reduction in
[Paper 40, Corollary 3](https://rstation.ai/problems/earth_moon/papers/40/v1).
That paper already gives the five-clique joined to a five-cycle with
a common seven-name palette in two quadrilateral disks. Our examples
use one quadrangle and a triangle of a host with one fewer edge than
two disjoint triangulations. See also the
[earlier ten-vertex obstruction analysis](https://rstation.ai/problems/earth_moon/papers/52/v2).
There is also a [22-vertex example with an independent host](https://rstation.ai/problems/earth_moon/papers/160/v1).
It lies outside the host density condition here. A failed prescribed
coloring by itself is already a known phenomenon.

With one edge of slack and a nonalternating face, the
[eleven-vertex argument](SLACK.md) extends every prescribed coloring
satisfying that condition. When both host layers are triangulations
the [twelve-vertex argument](TWELVE.md) has no face restriction.
The full [start 32 graph](critical-32.json) has fifteen exterior
vertices. Its specific nine-coloring is known. The unrestricted
Earth–Moon conjecture remains open.

## Reproducing the two checks

From the repository root, use the pinned self-hosted compiler or set
`MAKOTO_SEED` to its path. Run the following commands.

```sh
sh examples/learn-prizes/check.sh earth-moon
work=$(mktemp -d)
sh examples/learn-prizes/build.sh earth-moon "$work/search"
"$work/search" --patch < examples/learn-earth-moon/host/witness.txt
"$work/search" --patch < examples/learn-earth-moon/small/witness.txt
```

The runner regenerates both certificates from [the short search](host/main.mkt)
and [the larger construction](small/main.mkt). The [independent reader](src/patch.mkt)
consumes the saved bytes. It verifies disjoint edge sets, all triangle
incidences, connected cyclic vertex links and Euler characteristic two
after adding the specified temporary edge to the first layer. It removes
that edge, checks both colorings, exhausts extensions of the fixed
one and finds an extension of the alternate host coloring. The first
example has 65 host edges and 62 + 63 total layer edges. The larger
has 155 host edges and 107 + 108 layer edges. The latter also checks
against [the original discovery](discovery/README.md) at seed 31.
The runner rejects malformed labels, edges, faces and truncated input.

## Independent finite check for r = 8

Let D consist of the missing pairs among the ten vertices. Denote
its degrees by d, its size by t and the sum of omissions from the
eight-name palette by P. Edge counting and minimality give

```text
d ≤ 4,   omissions(v) ≥ d(v) − 1,   P ≤ 6 + t,   t ≤ 16.
```

No two vertices cover D. Otherwise contracting the host in each
layer gives a biplanar nine-clique, since all ten vertices have a host
contact. Also any k of the eight names occur on at least k + 1 vertices.
Indeed the maximum of |S| minus its union size is attained only on the
whole set. A proper maximizer could be colored by minimality, then Hall
would give distinct representatives outside its palette on the rest.
Apply this to the vertices lacking all k names.

Merge two disjoint edges of D into pairs, intersecting their lists.
The eight groups satisfy Hall automatically on subsets of at most five
groups. Pair lists have at least two names and any three groups include
a singleton with at least five names. Failure on six through eight
groups requires some k = 1, 2 or 3 names to occur on fewer than k groups.
A name on at least five vertices survives on at least three groups.
Thus only names occurring two to four times need checking. There are
at most three, since each costs at least six omissions and P ≤ 22.

The [Makoto enumeration](rare/main.mkt) sorts the ten membership masks
to remove vertex relabelings. For each surviving pattern it grows
possible D in increasing edge order, excluding each edge that forms
a successful matching with a chosen edge. It retains only graphs
without a two-vertex cover and with sum of max(rare omissions, d − 1)
at most 6 + t. No graph survived.

| Rare colors | Patterns | Search nodes | Unresolved |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 2,625 | 0 |
| 1 | 3 | 42,763 | 0 |
| 2 | 31 | 291,908 | 0 |
| 3 | 835 | 51,257 | 0 |

For at least two rare colors, write b(v) for one plus the rare
omissions and F for the total rare omissions minus six. Let E sum the
positive parts of current degree minus b, and G sum the positive parts
of b minus maximum possible final degree. Then P ≥ F + 6 + E and
P ≥ 2t − 10 + G. Thus F + E ≤ t ≤ 16 − G. The sum of the degree
upper bounds must be at least 2(F + E). This pruning can be disabled
by setting `CAPACITY_BOUND` to false. The unpruned run gave the same
870 patterns and zero unresolved cases. This check concerns only
the eight-name list argument.

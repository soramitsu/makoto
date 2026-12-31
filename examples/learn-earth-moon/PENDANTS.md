# Two triangulations after a missing pair is selected

**Proposed conditional bound, 31 December 2026.** In the seven
[connected 22-edge patterns](SEVEN-WALKS.md) of the minimum-order
counterexample, A would have at least **19 vertices**. Together with
[the bound on B](RUNS18.md) this gives **38 vertices overall**.
The hand reductions have had internal review only. The result is
conditional on this cut and does not settle the Earth–Moon problem.

## Dependencies

* The [earlier order bounds](ORDERS.md) reduce the question to
  excluding |A| = 18. In that case A has 91 edges, its layers have
  disjoint internal edges and S is an eight-set seeing B. Every
  contact belongs to S or the second prescribed set W. Both layers
  of B are connected.
* Choose a missing pair in S and an induced vertex-minimal
  nine-chromatic J after deleting that pair. [The critical deletion
  argument](EIGHT18.md) and [two further exclusions](TWO-ORDERS.md)
  leave J on eleven vertices. It consists of six universal vertices
  joined to a pentagon and has 50 edges.
* The [seven outside vertices](SEVEN-OUTSIDE.md) include at most
  one with at least seven neighbors in J. Call such a vertex high.
  In the case with none, S consists of the seven outside vertices
  and a single vertex c of J. W = S. The only missing S edge has
  endpoints outside J, both adjacent to c and together covering J.
* In the [case with one high vertex](ONE-HIGH.md), we again have
  W = S and S ∩ J = {c}. All missing edges of S form a nonempty
  star centered at the high vertex p, which sees c. Every leaf of
  that star sees c and all of M = J − N(p). Here M is a set of
  two to four vertices of J, since p lies outside J.

Thus put X = J − {c} = A − S. In the single-edge case call either
endpoint p. All leaves q of the missing star are outside J and
together with p cover X by their two neighborhoods, for each q
separately. Both p and q see c.

## The split in each layer

There is a missing pair p,q with no path from p to q having interior
in X in either layer. Otherwise in each layer contract onto p every
connected component of X touching p, deleting the other components.
In the union these operations complete the clique on S, preserving
its contacts with B. Contract B in each layer to a common terminal.
This gives a biplanar nine-clique, contrary to
[Tutte's theorem](https://doi.org/10.4153/CMB-1963-026-x).

Fix this q and let D be induced on J ∪ {p,q}. It has thirteen vertices
and at least 50+10+2 = 62 edges. In each layer of D − c the two
endpoints are in different components. Partition those twelve vertices
into the component of p and the rest, with sizes s and 12−s. Add c
to both pieces. Their edge counts add to the total of that layer,
since there are no edges across the split away from c.

A piece of size j before adding c allows at most 3j−3 edges for
j ≥ 2, and one edge for j = 1. Thus each layer has at most 31
edges, and at most 30 if neither piece is a singleton before adding
c. Both layers must attain 31. Each has one pendant endpoint with
just its edge to c, and the other twelve vertices induce a simple
plane triangulation with 30 edges. The same endpoint cannot be
pendant twice because the inner edges of A are disjoint.

Name the layers as follows.

| Layer | Triangulation | Pendant | Edge absent from the triangulation |
| --- | --- | --- | --- |
| I | J + p | q on c | pc |
| II | J + q | p on c | qc |

Here J + p and J + q denote the indicated induced layer graphs.
Equality also says that the neighbors of p and q in X partition X.
In particular p has all its X edges in I and q all its X edges in II.

## First contradiction by identifying the two endpoints

Keep just J + p in I and J + q in II and give p and q the same
new name v. These are two planar graphs on the same twelve vertices.
Their union contains J and all edges from v to X. If c is on the
pentagon, X includes the six hubs and an adjacent pair of pentagon
vertices. Adding v gives a nine-clique.

If c is a hub the five remaining hubs form a clique complete to the
pentagon and to both c and v. The two latter vertices each see the
whole pentagon. This is impossible by the [spoke argument](bipyramid/README.md).
In brief, three edges from v to the pentagon lie in one layer. Two
of their rim endpoints are adjacent in the union because the pentagon
has no independent triple. Together with c and the five hubs these
two form an eight-clique. In the chosen layer contract the third
spoke onto its rim endpoint x. Delete v in the other layer. The
common vertex x now sees the two chosen endpoints, and keeps its
edges to c and the five hubs. The resulting union contains a
nine-clique. This proof needs no computation.

## Second contradiction using both sides of the cut

One can also keep the labels p and q distinct. In layer II delete X.
Now c and q lie in different components of the entire remaining
layer. Otherwise a simple path joining them would have all internal
vertices outside the triangulation J + q. Its interior would lie in
a single face of that triangulation, which would contain c and q on
its boundary. Faces are triangles and cq is absent. This is impossible.
As p was attached to c, it lies in a different component from q.
Place their components with p and q on their respective outer faces
and draw pq. Other components can be placed separately.

If pq was the only missing edge, simply delete X in I. Otherwise
we are in the one-high case. In II the neighbors of q in the
triangulation J + q are exactly M by the edge equality, so |M| ≥ 3.
No face of that triangulation contains all of M. For four vertices
this follows from face size. For three, the three triangles at q
fill one side of the triangle on M. The remaining core vertices
lie on its other side, so that triangle does not bound a face.

Every other missing leaf y sees M in the union. It cannot see all
of M in II since y lies in just one face of the triangulation.
Thus y has an edge into X in I. In I the triangulation J + p stays
connected on deleting c. Contract X ∪ {p} onto p there, recovering
every remaining missing edge. In both layers all original S edges
and contacts to B were preserved. Contract B to one vertex in each
layer for the same forbidden nine-clique.

Both arguments use face or connectivity facts only on the twelve-vertex
triangulations. No assertion that deleting X leaves a simple face
boundary is required.

## What remains

The order restriction covers these seven patterns only. A next test
is to examine equal sides of size 19, starting with critical deletions
in A and the three forced runs in B. The nonexistence of these cuts
at smaller orders would still allow graphs with different cuts.
The [nine-color example](best.json) remains the best verified example here.

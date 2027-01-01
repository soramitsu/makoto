# Which 42-vertex graphs can extend to 43?

The [local search](../src/diverse.mkt) reaches 280 classes without
a five-clique or an independent five-set. As an independent input,
[Brendan McKay's graph collection](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)
gives 328 representatives from the McKay–Radziszowski work and describes
their complements. The public file is a benchmark. **Completeness of
the list has not been established.** The audit identifies graphs up to
permutation and interchange of the two colors.

## Findings

Replacing a vertex means deleting one vertex, then choosing any incident
edges for a new vertex on the same 41-vertex subgraph. Keep only results
with zero forbidden sets. This move is reversible.

| Reachable component | Representatives | Extensions with 0 bad sets | With 1 | With 2 |
| --- | ---: | ---: | ---: | ---: |
| First, containing file row 1 | 48 | 0 | 0 | 0 |
| Second, containing rows 42 and 256 | 280 | 0 | 0 | 4 |

These counts use one labeling per class. Both components close under all
single replacements, with no new class outside the file. The four viable
deletions from the original 43-vertex local graph lead to file rows 42
and 256, verified by exact relabeling with optional color reversal.
Thus the original search started inside the larger component. Each of
these two rows has two attachments with two forbidden sets. The four
attachments produce just two classes at order 43. This does not exclude
other 43-vertex graphs with two violations that cannot both be removed
by deleting one vertex.

If a zero-violation 43-vertex graph exists, **every** deletion leaves an
unlisted class on 42 vertices. A single-violation graph would also have
an unlisted deletion at each of the five vertices of its violation.
No Ramsey bound changes. The follow-up below replaces two vertices
on seeds in the 48-class component. A stronger proof would have to
control graphs outside this list.

## Method and controls

[The driver](main.mkt) first checks the format, every graph by direct
five-set counts, and class distinctness. It identifies the four deletions
separately. It expands the first unseen representative until all results
of one replacement are known, then repeats from the next unseen row.
The [class test](../src/diverse.mkt) uses an invariant to skip impossible
matches and verifies all edges of any actual relabeling. The search fails
if a new class appears during this audit.

Two searches agree on counts through one violation. The second also
retains every attachment adding two. Each accounts for 2⁴² assignments
per class, including subtrees pruned by already forced violations.
Every retained two-violation graph passes a direct recount. These are
shared search routines from the main study. The input collection supplies
a separate check on their reach. Tests cover bit order, padding, invalid
characters, truncation, wrong order, relabeling, brute-force small graph
comparisons and the two-color switch. The driver also rejected a
327-record file and a 328-record file with a duplicate record.

## Reproduction

The benchmark is kept separate from the private results. Obtain
[the original graph6 file](https://users.cecs.anu.edu.au/~bdm/data/r55_42some.g6)
as `known.g6` in the current directory. Check the digest before use. The
reader accepts only the 328 LF-terminated lines of order 42. Run from
the repository or extracted bundle root after preparing the seed.

```sh
set -eu
umask 077
test "$(shasum -a 256 < known.g6 | cut -d' ' -f1)" = 067902e853d87b49bcef0d1d4c0e3bbadd238ee18bc65341b079a3ca4780eccb
work=$(mktemp -d)
cp examples/learn-ramsey/catalog/main.mkt "$work/"
for m in real point history pool; do cp "toolchain/learn/$m.mkt" "$work/"; done
for m in circulant direct flip study attach pairs diverse; do
  cp "examples/learn-ramsey/src/$m.mkt" "$work/"
done
sh toolchain/maintainer/reference-input.sh "$work/main.mkt" "$work/src" \
  binary64 bytes fs -- real point history pool circulant direct flip study attach pairs diverse > "$work/input"
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$work/input" > "$work/app.c"
cc -std=c11 -O2 -DMAKOTO_TEST "$work/app.c" -o "$work/tests"
"$work/tests"
cc -std=c11 -O2 "$work/app.c" -o "$work/audit"
"$work/audit" known.g6 > "$work/result.txt"
cmp "$work/result.txt" examples/learn-ramsey/catalog/result.txt
```

The [report](result.txt) uses one-based row numbers in the original
file, zero-based vertex labels and cumulative counts for the distinct
two-violation classes. It contains no graph6 input rows.

## Follow-up on the 48-class component

The [second driver](replace.mkt) starts from row 1, regenerates the
48-class component and deletes each unordered pair of vertices from
each representative. All 48 × 861 = **41,328** deletion choices were
checked. For each 40-vertex remainder, enumerate the ways to attach
one vertex without creating a forbidden five-set. Try every unordered
pair of those attachments with repetition and both colors for their
mutual edge. The remaining obstruction would be a triangle of that
color in their common neighborhood. The original attachment must be
recovered for every deletion.

No new class or crossing into the 280-class component was found.
Of the 48 sources, 32 can reach 20 other classes in one such move
and 16 can reach 26. The relation is symmetric with zero diagonal,
checked directly on the [48 adjacency masks](replace.txt). It has
(32 × 20 + 16 × 26)/2 = 528 unordered adjacent pairs. The report
indexes bits in order of the output lines starting at zero. The
first column instead gives the one-based file row. The full expansion
used an ordinary build. Both ordinary and sanitizer unit tests passed.
A duplicate input and a short input were rejected. At this stage the calculation
left open the two-vertex search from 272 of the 280 other classes.

A subsequent prior-work check found the same 280 and 48 split in
[Zlatko Pangarić's November 2026 preprint](https://www.preprints.org/manuscript/202611.1095).
That paper also reports no common induced graph on 39 vertices
between the two components. In particular the catalog-to-catalog
noncrossing result on 40 vertices follows from the reported 39-vertex
result. Our replacement search can also detect an attachment outside
the specified file. No novelty or completeness claim is made.

To reproduce the follow-up, use the commands above in a new work
directory, with two changes. For the first copy command use

```sh
cp examples/learn-ramsey/catalog/replace.mkt "$work/main.mkt"
```

For the final comparison use

```sh
cmp "$work/result.txt" examples/learn-ramsey/catalog/replace.txt
```

## Replacing up to four vertices

Call a red/blue coloring good if it contains no monochromatic five-set.
The [new search](overlap.mkt) found that **every good 42-vertex coloring
sharing an induced 38-vertex coloring with any of the 328 representatives
is itself on the list**, up to relabeling and exchange of colors.
This includes all changes confined to edges incident to at most four
vertices. It also includes changes to four arbitrary edges, since one
endpoint per changed edge suffices. This is a computational result about
the specified file. It does not settle the completeness of the catalog.

A consequence for 43 vertices follows from the extension audit above.
Suppose a coloring shares one such 38-vertex subgraph and has at most
one bad five-set. If there is one, it contains a vertex outside the
shared subgraph since that subgraph is good. Delete such a vertex,
or any outside vertex if there are no violations. This leaves a good
42-vertex coloring still containing the shared subgraph, so it is listed.
Restoring the deleted vertex would give a zero- or one-violation
extension of a listed coloring. The earlier exhaustive check found none.

| Removed | Choices of removed labels | Valid single attachments | After excluding old rows | Most options on one core | Completed | Unlisted |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 13,776 | 18,500 | 4,724 | 5 | 4,724 | 0 |
| 2 | 282,408 | 1,031,605 | 466,789 | 22 | 27,175 | 0 |
| 3 | 3,765,440 | 29,833,757 | 18,537,437 | 183 | 86,101 | 0 |
| 4 | 36,713,040 | 603,354,199 | 456,502,039 | 721 | 199,504 | 0 |

The [individual counts](overlap.csv) use file order, four depths per
row and a new header every 41 rows. A core here is a deletion choice.
Several choices can yield the same induced coloring. Completed counts
are visits after the exclusions below. Multiple visits can give the
same class. The [totals](overlap.txt) include pruned assignments in
`accounted`. The [summary reader](summary.mkt) checks row order, coverage,
count constraints and absence of unlisted hits. It cannot validate the
graph search by itself.

### Why fewer replacements suffice for some attachments

Fix a representative and use induction on the number k of removed
vertices, starting with the representative itself at k = 0. Align the
shared core by relabeling and, if necessary, exchanging colors. If one
new vertex agrees on the whole core with **any** removed vertex, match
those two vertices. This gives a larger common induced subgraph, so the
result is covered by the previous depth. Edges between the remaining
replacements and this matched vertex are free at that depth.

For a single new vertex, branch over coloring each incident edge red
or blue or omitting its endpoint. A color becomes impossible exactly
when adding the endpoint would complete a four-clique in that color
among the chosen neighbors. If both colors are impossible the endpoint
must be omitted. With m undecided endpoints and j omissions left, every
subtree represents C(m,j) × 2^(m−j) assignments. The program counts
the assignments it prunes and those it visits, checks their sum and
recovers every omitted row on each core. It also checks the changed
list for the last deletion choice at each depth against a separate
list search, for 1,312 comparisons.

For each core, choose k changed attachments in list order **with
repetition**. This sorts the new labels without constraining which
edges they share. Enumerate every color choice between each new vertex
and the earlier replacements. A violation using just one new vertex
was already excluded by the single-attachment test. For a violation
using two or more, take the last new vertex and any earlier new vertex
in the five-set. The remaining three would be a triangle of their edge
color in their common neighborhood of that color. The join tests for
exactly this condition, including triangles using other replacements.
Every complete graph goes through the full relabeling check.

Earlier work comparing the two known components already reports
common cores on 38 vertices and none on 39. The question here is
whether a **new** class can occur from any listed core. The next
untested case is a common core on 37 vertices. The search gives no
bound on colorings with less overlap. No priority claim is made.

### Reproduce the four depths

Use the same digest check, seed and module copies as above, starting
in a fresh directory for compilation. Run these commands from the
bundle or repository root with the original `known.g6` present.

```sh
set -eu
umask 077
test "$(shasum -a 256 < known.g6 | cut -d' ' -f1)" = 067902e853d87b49bcef0d1d4c0e3bbadd238ee18bc65341b079a3ca4780eccb
work=$(mktemp -d)
d=examples/learn-ramsey/catalog
seed=${MAKOTO_SEED:-target/toolchain/makoto-seed}
for m in real point history pool; do cp "toolchain/learn/$m.mkt" "$work/"; done
for m in circulant direct flip study attach pairs diverse; do
  cp "examples/learn-ramsey/src/$m.mkt" "$work/"
done
cp "$d/overlap.mkt" "$work/main.mkt"
cat "$d/overlap.mkt" "$d/controls.mkt" > "$work/combined.mkt"
for key in main combined; do
  sh toolchain/maintainer/reference-input.sh "$work/$key.mkt" "$work/$key.src" \
    binary64 bytes fs -- real point history pool circulant direct flip study attach pairs diverse > "$work/$key.input"
  "$seed" < "$work/$key.input" > "$work/$key.c"
done
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$work/combined.c" -o "$work/tests"
"$work/tests"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$work/main.c" -o "$work/audit"
for part in 0 1 2 3 4 5 6 7; do
  "$work/audit" known.g6 "$part" > "$work/part$part.csv"
done
cat "$work"/part?.csv > "$work/overlap.csv"
cmp "$work/overlap.csv" "$d/overlap.csv"
sh toolchain/maintainer/reference-input.sh "$d/summary.mkt" "$work/summary.src" -- > "$work/summary.input"
"$seed" < "$work/summary.input" > "$work/summary.c"
cc -std=c11 -O2 "$work/summary.c" -o "$work/summary"
"$work/summary" < "$work/overlap.csv" > "$work/overlap.txt"
cmp "$work/overlap.txt" "$d/overlap.txt"
```

The [extra tests](controls.mkt) force a vertex blocked in both colors,
compare every single-attachment mask for every deletion choice on an
eight-vertex example and its complement, and check final-bin joins by
brute force. Small controls passed with and without address and
undefined-behavior sanitizers. The full searches used ordinary builds.
The summary reader refused a missing row, a wrong depth, a changed
coverage count, a missing one-vertex completion and an unlisted hit.
An unlisted hit would require separate investigation of the raw output.

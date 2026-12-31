# Makoto Learn prize studies

**Private research • 31 December 2026 UTC.** Nine studies have executable
searches and checks. No proof prize has been solved, no entry has been
scored by Kaggle and no claim has been sent. Review the [award checklist](AWARDS.md)
before sharing any of the directories below. The checklist also covers
the separate status of the Millennium Prize Problems.

## Priority work

| Goal | Evidence so far | Next experiment or dependency |
| --- | --- | --- |
| [Elf Calculator](../learn-elf-calculator/README.md#joining-several-repeated-differences) • minimize valid program length | Forest used 7,015 instructions versus Span's 7,975 on 24 hidden synthetic puzzles. Forest with Mix used 6,962. On a separate 35, four-probe Learn used 9,117 versus the balanced order's 9,132. Rewriting all eight candidates in a follow-up used 9,066. | Compare selective final rewrites on new inputs. Eligibility and access to all 1,000 scored IDs are unconfirmed. |
| [Rational septuple](../learn-diophantine/README.md#closing-open-paths-and-testing-934-additional-sextuples) • satisfy all 21 pairs | Replayed 1,759 paths, then generated 934 additional sextuples from a published family. Verified all 14,010 pairs. None extended through reduced height 10¹⁰. Learn found 47 fifths versus 85 for source then height. | Try the unused root ratios, deduplicate against the enlarged catalog and [replay](../learn-diophantine/README.md#replaying-integer-witnesses) every candidate. |
| [Earth–Moon](../learn-earth-moon/README.md) • certify at least ten colors | At order 19 on A, a [triangle-free deletion](../learn-earth-moon/RAINBOW19.md) at a prescribed nonedge forces the two sets to agree or [differ by one vertex](../learn-earth-moon/UNEQUAL19.md), with exactly one missing edge in each unequal set. [B](../learn-earth-moon/FOUR-TRIPLES.md) needs four independent triples after deleting any absent required vertex. Best graph still needs nine colors. | Test layer assignments with the new component restrictions. The proposed lower bound of 38 for these seven connected patterns is unchanged. Check prior work and arrange expert review with permission. |

## Other active studies

| Goal | Evidence so far | Next experiment or dependency |
| --- | --- | --- |
| [Squares in Squares](../learn-squares/README.md#removing-selected-boundary-squares) • minimize normalized packing score | [Selective removals](../learn-squares/audit/boundary.csv) improved 38 sizes without a loss. The CSV contains 229,657 squares across 446 sizes. The local estimate is 22.785415 versus 22.808943 previously. | Explore removals on the next diagonal and the extra cost of tracking these choices. Confirm the official metric, rules and account eligibility before entry. |
| [Finite Heesch number](../learn-heesch/README.md) • seven full coronas and finiteness | The [9–12 cell search](../learn-heesch/LARGER.md) found four polyhexes with at least three complete coronas. One reached seven. A checked eight-copy periodic tiling disqualified that shape. All four tile. The [13–16 cell study](../learn-heesch/BEYOND.md) found two more with seven coronas. Both tile. | Screen new families with a larger tiling search early. Compare with [Kaplan’s enumeration](https://cs.uwaterloo.ca/~csk/heesch/unmarked.pdf) and independently verify any finite upper bound. |
| [R(5,5)](../learn-ramsey/README.md) • obtain matching bounds | The [overlap search](../learn-ramsey/catalog/README.md#replacing-up-to-four-vertices) found no new class after replacing up to four vertices of every listed 42-vertex graph. A 43-vertex coloring with at most one bad five-set cannot share a 38-vertex core with any of the 328 listed graphs. | Try 37-vertex cores, starting with one representative and independent coverage checks. Four runs of the [fresh search](../learn-ramsey/README.md#search-away-from-the-known-graphs) returned to known graphs. None recovered a graph from the other 48 classes. Use those 48 as a recovery control. |
| [No three in a line](../learn-no-three/README.md) • exceed 1.8n for an unbounded family | On twelve held-out sizes the first row-pair choice filled to 2,714 points versus 2,893 with exact half-shift matching. Best filled ratio 73/46 ≈ 1.587. | Try a different family with a provable size bound. The finite filling procedure gives no asymptotic result. Resolve compatibility with Epoch's Python interface before entry. |
| [Rule 30](../learn-rule30/README.md) • settle a center-column prize question | [Exact minima](../learn-rule30/actual/README.md) for an alternating center starting with zero require reach 114 for 129 bits and 173 for 193 bits. The respective minimum counts on the left are 18 and 28. | Test whether the 7-cell spatial cycle constrains the density for all lengths. No bound here rules out a tail from the single live cell. |
| [Collatz](../learn-collatz/README.md) • prove convergence or find a counterexample | 791 descent lemmas through step 16 and 2,114 unresolved residues at that depth. At 4,608 shortcut evaluations per pool, two-feature Learn and trailing ones both found 61 of 64 pool maxima. With prefix features Learn found 15. | Repeat the cheaper comparison on fresh pools at smaller budgets. Extend descent rules on surviving classes and keep any overflow or cutoff unresolved. |

## Reproduce and inspect

Run from the repository root. For a fresh seed, follow the
[self-hosted instructions](../../toolchain/README.md). An explicit
`MAKOTO_SEED` may point to an existing self-hosted compiler.

```sh
PATH=/usr/bin:/bin sh toolchain/bootstrap.sh --snapshot
gzip -dc toolchain/seed.c.gz | cmp - target/toolchain/makoto-seed.c
sh toolchain/learn/check.sh "$PWD/target/toolchain/makoto-seed"
sh examples/learn-prizes/check.sh
SANITIZE=1 EXTENDED=0 sh examples/learn-prizes/check.sh
```

The [runner](check.sh) prints the private output directory and launches
up to three independent studies at a time. Pass any subset of study names
to run just those. With `EXTENDED=0` it still builds and runs tests and
default studies. The extended run checks the additional sextuple families,
paired sixths, residue graphs, quartic families, two-point searches,
compositions of two square conditions, three- and four-anchor graphs,
new triples from the fifths and fourths, joins and extensions of five-cliques,
second-hit rankings, three compatible additions, open paths,
the standalone square checks for 934 sextuples and compatible regular fifths,
bounded searches for arbitrary extensions of the regular and quartic families,
reverse candidates, graph audits, seven- and eight-position walks, separate edges,
the order-11 and order-12 coloring tests, the order-19 restrictions on both sides including the palette check,
the pentagonal bipyramid,
six degree patterns, small critical graphs and clique partitions, flips,
lifts, attachments, coupled cores, joint Ramsey reattachments and
extensions across graph classes, fresh symmetry searches, both extension certificates, the
12-vertex census, polyhex searches through sixteen cells,
row-pair and alternating-trace experiments, and equal-work Collatz runs.
It also compares the Elf dictionary, joint search, reuse, indexed,
basis, linked, adaptive, routed, shared-intermediate, register reuse,
rewrite, eight-setting solvers, nested scheduling, products with
varying offsets, repeated steps, the rank bound, multiple steps, probe ordering, final rewrites
and the two-file selector.
It replays the synthetic sets and the Elf example.
It exports and scores rectangular and tilted packings and runs the
angle, wide-patch and boundary searches. It tests rejection of a partial Elf input in
scored mode and of a truncated packing. It never fetches or submits data.
The [independent pair checker](../learn-diophantine/README.md#replaying-integer-witnesses),
[filter comparison](../learn-diophantine/ablation/README.md),
[catalog audit](../learn-ramsey/catalog/README.md),
[nine-vertex matching study](../learn-earth-moon/matching/README.md),
[Rule 30 suffix audit](../learn-rule30/README.md#reproduce),
[strip certificates](../learn-rule30/strip/README.md),
[exact minima](../learn-rule30/actual/README.md) and
[packing comparison](../learn-squares/README.md#combining-rectangular-patches)
have separate reproduction commands. Only the catalog audit needs an
external file. It uses McKay's public graph6 data.

Each run uses a private compiler copy and records the compiler input of
each study. The [build adapter](build.sh) delegates staging to
[reference-input.sh](../../toolchain/maintainer/reference-input.sh), using
the [Learn pool](../../toolchain/learn/pool.mkt) and the selected standard
library modules. Tests and the study must use byte-identical framed
Makoto input. A C11 compiler builds Makoto's own output. No hand-written
C, Rust, Python solver or external optimizer is needed.

Check `status`, `environment`, `STUDY/build.log`, `STUDY/result.txt` and
the extended reports. From the run directory, verify `shasum -a 256 -c SHA256SUMS`.
For Elf `joint.txt`, compare the first five CSV columns across runs.
For `reuse.txt` compare the first four columns before the `repeat` line.
For `portfolio.txt` compare columns one to five of the first 19 lines.
For `basis.txt`, `links.txt`, `bank.txt`, `route.txt`, `fuse.txt`, `weave.txt`, `blend.txt` and `sprint.txt` compare columns one to five before the `trial` line.
For `splice.txt` compare the first six columns before `trial`.
For `relay.txt` compare the first nine columns throughout.
For `scatter.txt` compare the first seven columns throughout.
For `mix.txt` compare the first eight columns throughout.
The other columns measure elapsed milliseconds and the final rows
depend on how much work can finish under a time limit.
Hashes identify the saved bytes. They do not certify conclusions or establish
public priority. Each run directory lives under ignored `target/learn-prizes/`.
Keep a private copy outside build output before cleaning a checkout.

## Provenance and interpretation

The work used Codex and local research agents on the three priority
studies, Squares, independent reviews and the combined checks. Claude
Desktop sessions with Opus 5.6 at extra-high effort worked on Ramsey
(including two-vertex reattachment and the 280-class search),
no-three-in-line, Heesch (including the larger polyhex search),
Rule 30 and Collatz. An additional Claude review
of the three priorities and a follow-up on Collatz were unavailable.
The desktop application appeared in the running app list. Access to
its controls timed out by name and by application identifier. No additional Claude review is
attributed to the new studies. Local agents generated the Elf
comparison batches, developed the latest septuple search, wrote the
order-19 A reduction, reviewed the cut proofs and wrote independent
surface checkers. Codex built Stride, Span, Forest, the order-19 B search,
the two constructions and the combined tests. Local work also
covered the order-19 palette reduction, its review and the
additional contraction and edge-count arguments.
Independent local work covered those reviews and comparisons, the Rule 30
alternation study, the Ramsey reattachment check and the extra grid trials.
The edition 17 Heesch and Ramsey additions were present in the
workspace when work resumed. They were rebuilt here with the pinned
seed. Authorship of those additions was not independently verified.
The individual notes identify public constructions and controls.

The search procedures draw candidates from bounded families. An exhausted
pool is evidence about that family. Large counts can include repeated
graphs or values. Learn chooses proposals, while separate geometry,
arithmetic, coloring and dynamics checks assess the resulting witnesses.
Use the equal-budget comparisons to judge the learner and the best checked
candidate to judge progress toward the prize. Neither a replay nor a local
score certifies novelty, sponsor acceptance or an award.

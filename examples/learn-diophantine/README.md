# Searching for a rational Diophantine septuple

**The best result satisfies 20 of 21 pairs.** A [standalone checker](#replaying-integer-witnesses)
now verifies serialized rows, including the index of the missed pair.
The [two-anchor study](#composing-two-square-conditions) recovered
44 sixth entries on 22 common fives and found no third alternative.
The [extension graphs](#extension-graphs-with-three-values-withheld)
recover all 26 other published controls with three values withheld.
No triangle of extensions completed a septuple.
The [follow-up search](#changing-the-anchors) switched to 1,968
compatible triples, including 1,188 containing an extra fifth.
No trial yielded a changed 20-pair set or a 21-pair solution.
Pooling [the newly recovered fourths](#new-triples-from-the-recovered-fourths)
gave another 574 compatible triples up to simultaneous sign reversal.
None led to a 20- or 21-pair set in the tested ranges.

The default search recovered
three known near misses. The `--sixths` search also recovered the withheld
seventh for eight larger parameters of the published Croatian olive family.
For each of 27 published near misses, `--cross` found just the two
known extensions of its fixed quintuple through height 10¹⁰.
The `--quartic` search generated another 2,209 distinct sextuples
outside the earlier 698 rows and recovered two published near misses.
The `--twins` search tested 975,109,893 parameter pairs from a different
family. No regular fourth, fifth or sixth extended those sextuples to
20 or 21 pairs.
For 48 of its sextuple occurrences, `--slopes` also ruled out **any**
seventh member of reduced height at most 10¹² in a bounded computation.
The `--quartic-slopes` run found no seventh through height 10¹⁰
on every one of the 2,209 quartic sextuples.
The [deeper direct search](#planning-a-deeper-direct-search) raised
the common guarantee to **2 · 10¹⁰**. Combining the two computations
gives bounds of at least 10¹² on **862 quartic sextuples**.
It leaves the [Epoch AI problem](https://epoch.ai/frontiermath/open-problems/diophantine-septuple)
and [rStation prize](https://rstation.ai/problems/diophantine_septuple) open.
The prompt permits both signs and requires seven distinct nonzero rationals.
Only off-diagonal products plus one must be rational squares.

For example, the positive row at `k = -4/3` gives Gibbs's third example.

```text
216/185  7344/185  518/45  25900/690561  4004/1665  100/333  166600/37
```

The last two entries fail. Their product plus one is `16672321/111²`,
and `4083² < 16672321 < 4084²`. In the report each digit in
`failed_with_g` identifies a failed pair with the last entry, counting from 1.

## Reproduce

From the repository root with the self-hosted seed available, run

```sh
work=$(mktemp -d)
sh examples/learn-prizes/build.sh diophantine "$work/tests" tests
"$work/tests"
sh examples/learn-prizes/build.sh diophantine "$work/search"
"$work/search"
```

The ordinary and `SANITIZE=1` runs produced identical reports. The tests
also search a separate sextuple from Gibbs's first example and recover
`196/45` with five of the six new edges.

## Domain and checks

[Six starting values](src/families.mkt) come from two published constructions.

* For [Lasić and Oblak, *Croatian olive*](https://rstation.ai/problems/diophantine_septuple/papers/125),
  §4 and Appendix A, scan reduced `k = p/q` with `|p| ≤ 64` and
  `1 ≤ q ≤ 64`. Require the quartic to be square. Use members 1–5 and 7,
  omitting member 6 from the implementation.
* For the Piezas formula in [Dujella's survey, §5.2](https://dujella.github.io/ratio.html),
  scan reduced `t = p/q` with `1 ≤ q < p ≤ 12`. The survey also lists
  the Gibbs examples.

Reject poles, zeroes, repeats and fractions whose reduced numerator magnitude
or denominator exceeds 2⁶². Check all 15 pairs before searching. This leaves
3 and 43 parameter rows respectively. Some rows agree up to signs and order.

[Extensions](src/extensions.mkt) include both regular fourths of each triple.
For each pair `a,b` the line `v = 1 + m(u - 1)` through `(1,1)` in
`u² = 1 + ax`, `v² = 1 + bx` gives another candidate
`x = 4m(1 - m)(am - b)/(b - am²)²`. With height equal to the larger
of numerator magnitude and denominator, require the product of input
heights to be at most 2¹²¹ for triples and 2⁴⁵ for pairs. These bounds
keep the intermediate arithmetic within signed 128 bits.

[Makoto Learn](../../toolchain/learn/pool.mkt) chooses up to 32 distinct
candidates per row from all regular fourths and reduced nonzero slopes
of height at most 6. Features are numerator and denominator bit lengths,
sign and whether the regular construction generated the candidate. The last
feature was added after trying the first three. The measured loss counts
missing edges. Each row starts a fresh history and a fixed shuffle with
seed 42. The controls follow that shuffle or try regular fourths first,
preserving the order within groups.

| Policy | Rows reaching 20 pairs | Rows reaching 21 |
| --- | ---: | ---: |
| Learn | 3 | 0 |
| Shuffled | 0 | 0 |
| Regular fourths first | 3 | 0 |
| Full sweep | 3 | 0 |

Learn tied the regular-first control on every row. This exploratory run
does not establish an advantage over that simple rule.

The [full sweep](src/study.mkt) checks the entire pool and expands the
slope height to 48, for 869,380 visits including possible repeats. Separately,
it checks every eligible signed seventh of height at most 128 for each fixed
sextuple, for 923,956 visits. The latter scan reached at most 17 pairs.
The [checker](src/fraction.mkt) tests the reduced numerator and denominator
by integer Newton iteration. It rechecks each winning tuple by cancelling
cross factors before multiplication and using binary search for square roots.
These finite bounds give no general nonexistence result.

## Wider extension check

Run `"$work/search" --wide` for a separate exhaustive check that uses no
Learn predictions. It keeps the three olive rows and raises the Piezas
numerator limit to 24. **None of the 180 resulting rows admits a seventh
value of reduced height at most 1,000,000.** This concerns only these
fixed sextuples, including rows related by symmetry.

The [sieve](src/wide.mkt) uses two necessary conditions. Write the
proposed seventh as `u/v` and a seed member as `n/d`, both in lowest
terms with positive denominators.

1. Adding one leaves the product's reduced denominator
   `dv / (gcd(n,v) gcd(d,u))` unchanged. Every prime with odd exponent in
   `v` must divide `nd`. Each prime with odd exponent in `d` outside `v`
   must divide `u`. After removing one copy of each such prime from
   `dv / gcd(n,v)`, what remains must be square. Outside `v` this follows
   by construction. At primes dividing `v`, coprimality makes
   `gcd(d,u)` irrelevant.
2. The integer `dv(dv + nu)` must be square. For each odd prime through
   97 that does not divide `v`, the residue `x = u/v` must therefore make
   `d(d + nx)` square modulo that prime for every member. When only zero
   works, the prime must divide `u`. The scan also checks the full allowed
   residue lists for 59, 61 and 67 whenever applicable.

The scan retained 61,338 row-denominator pairs and considered 123,067,638
signed multiples. The remaining residue, coprimality and distinctness tests
left 29,001 candidates for exact square checks. The tests compare the
sieve with independent unfiltered enumeration on small domains, including
mixed signs, and recover a sixth member from a Piezas quintuple.

## Interpolating from triples

Run `"$work/search" --triples` for a separate exact search on the same
180 rows. It generated 72,000 proposals. Excluding zeroes and existing
members left 65,247 visits, of which 65,113 had reduced height above
one million. **No proposal satisfied all 21 pairs.** Nine visits scored
20, reproducing just the three known olive examples three times each.
The `twenty_value` column shows the proposed seventh for each such row.

The [generator](src/interpolate.mkt) uses the quadratic relation discussed
in [*Croatian olive*, Appendix B](https://rstation.ai/problems/diophantine_septuple/papers/125).
Choose any three members `a,b,c` of a sextuple and put
`F(t) = (1+at)(1+bt)(1+ct)`. The other three members and zero give four
nodes where each factor is a square. For each of the 20 choices of anchors,
the [search](src/triples.mkt) constructs two kinds of quadratic `Q`.

* Choose three different nodes. Interpolate the signed roots of `F`
  there, giving four choices up to reversing all signs.
* Choose one node three times. Match the constant, linear and quadratic
  terms of `Q²` with those of `F` about that node. This gives four
  more proposals per anchor triple, all 14,400 above height one million.

In both cases `Q² − F` has three known roots counting multiplicity.
Vieta's formula gives a rational fourth root `z`. Evaluate the factored
quartic at `−1/a` and multiply by `a⁴`. The result is a square equal
to the squared leading coefficient times the product of `1+ax` over
all four roots. The first three factors are nonzero squares in this run,
so `1+az` is square. The same argument works for `b` and `c`.

Makoto `BigInt` carries the new fractions without a height cap. The
search tests the remaining three pairs and can stop at the second
failure. It rechecks all six pairs of every finalist by cross-cancellation
and binary search. The tests also recover the fourth root independently
from the linear coefficient, reproduce the extension of `1,3,8` by
`120`, and check a mixed-sign example beyond the base height limit of
2⁶². This covers the specified interpolation choices only.

The ordinary and sanitized `--triples` reports matched byte for byte.
On a shared Mac the ordinary run took 34 seconds and peaked at 472 MB
resident memory. With `SANITIZE=1` it took 627 seconds and peaked at
1.21 GB. Both measurements exclude compilation.

## Two more families

Run `"$work/search" --families` to check 518 additional sextuples.
**None admits a seventh of reduced height at most one million.**
The [generator](src/additional.mkt) evaluates two formulas at reduced
`t = p/q` with `0 < |p| < q ≤ 24`.

* DK uses both signs and the first formula of [Dujella and Kazalicki,
  §3.2](https://arxiv.org/pdf/1609.06986#page=6).
* DKP uses negative parameters in [Dujella, Kazalicki and Petričević,
  pp. 2–3](https://arxiv.org/pdf/1903.02805#page=2). Reversing the sign
  of `t` interchanges the last two members of `F(t)`. Only a special
  subset of the family is known here to have all denominators square.

Exclude poles, zeros, repeated values and members of reduced height
above 2⁶². Require all 15 pair checks and compare each row with the
180 earlier rows and all preceding accepted rows up to permutation
and simultaneous sign reversal. No accepted row was a repeat.
The same denominator and residue sieve as in `--wide` gave these counts.

| Family | Parameters | Excluded | Kept | Row-denominator pairs | Signed multiples | Exact checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| DK | 358 | 6 | 352 | 36,278 | 134,061,566 | 35,474 |
| DKP | 179 | 13 | 166 | 138,759 | 4,759,129,618 | 713,433 |

The [second search](src/fifths.mkt) in this mode tries both roots of the
[regular quintuple equation](https://arxiv.org/pdf/1903.02805#page=3)
for each of the 15 quadruples in a row. With `L = abcd − 1`,
`M = 2abc + a + b + c − d` and `R = (1+ab)(1+ac)(1+bc)`, solve
`(Lz+M)² = 4R(1+dz)`. The square root in the quadratic formula is
available from the six known pair roots. Putting `d = 0` also generates
both regular fourths of each of the 20 triples.

These seventh candidates have no height cap. Reduce them with Makoto
`BigInt`, skip zero and existing members, deduplicate within each row
and label overlaps as fifths. Check all six new edges for every candidate.
The 9,323 fifths and 16,571 other fourths gave **25,894 candidates**,
including 25,723 above height one million. The best score in this
pool was **19 of 21**. Only the sieve is exhaustive within its bound.

Each row starts a new Learn history. The four features are the reduced
numerator and denominator bit lengths, sign and fifths label. The
policies share a shuffle driven by a single stream seeded with 42.
Resetting that stream on every row had selected the same initial index
in all pools of equal size. The controls follow the shuffle or put
fifths first while preserving order within groups. Learn sees only
losses already queried. Each policy gets eight probes. After observing
ties on the original shuffles, we also measured the probes needed
to reach 19 pairs, counting all eight in a row that fell short.

| Policy | Rows reaching 19 pairs | Total probes to 19 or cutoff | Rows reaching 20 |
| --- | ---: | ---: | ---: |
| Learn | 518 | 841 | 0 |
| Shuffled | 506 | 1,369 | 0 |
| Fifths first | 518 | 518 | 0 |

Learn outscored the shuffle in 12 rows and tied it in the rest. Picking
a fifth first reached 19 in a single probe every time. These results
describe one sequence of shuffles and two related constructions.

The tests reproduce the published mixed-sign example at `t = −1/7`
and independently recheck all 300 candidate edges in that row. They
recover the fifth `777480/8288641` for `1,3,8,120`, reject a one-unit
numerator mutation, and reach 20 on the separate Gibbs fixture. Tests
passed in ordinary and sanitizer builds. The ordinary `--families` run
took 50 seconds and peaked at 264 MB resident memory on a shared Mac,
excluding compilation.

## Regular sixths and larger parameters

Run `"$work/search" --sixths` to print all seven fractions for each
20-pair result. This uses the [Croatian olive construction, §4 and
Appendices A–B](https://rstation.ai/problems/diophantine_septuple/papers/125).
The paper establishes infinitely many near misses and discusses earlier
examples in §8. These computations extend the parameters tested here.
We make no priority claim for the individual tuples.

The [parameter generator](src/parabola.mkt) starts at `k = −4/3` on
`w² = k⁴ − 2k³ + 12k² − 96k + 128`. Put `c = w − k² + k`.
Substituting `w = k² − k + c` leaves a quadratic, so the other root is
`k′ = (2c − 96)/(2c − 11) − k`. Take the opposite ordinate there for
the next step. Take four steps starting with positive `w` and six with
negative `w`. Skip the two parameters within the original height bound
of 64. Evaluate the six functions used by the default search in Makoto
`BigInt`, including intermediate products. The missing function `x₆`
and the failing pair are withheld from candidate generation.

The [search](src/sixths.mkt) forms every subset of three, four or
five seed members, pads to five with zeros and appends a variable `z`.
For elementary symmetric polynomials `sⱼ` of those six numbers, solve
`(s₁ − s₅)² = 4(1 + s₆)(1 + s₂ + s₄ + s₆)` for rational `z`.
This is the regular sixth equation, which reduces to the regular
fourth or fifth equation when padded. The search uses a linear
equation when the quadratic term vanishes. Discard zeros, existing
members and within-row repeats. Test each of the six new edges
directly. The equation alone need not give a compatible sixth.

The eight rows all reached 20 in a full sweep. At
`k = 439566619308604/686070655594591`, all seven values are positive.
At `k = −1252/447`, all seven are negative, so simultaneous negation
gives another positive example. The search checks all 21 pairs of
every reported tuple a second time using reduced fractions and binary
square tests in place of integer Newton iteration on a product.

For the same eight-probe comparison and features as `--families`,
Learn reached 20 on zero rows, shuffled order on one and fifths-first
on two. These eight rows were deliberately selected from a family
known to admit near misses. The result gives no evidence of a Learn
advantage. The reverse search then exchanges the failed pair and
attempts regular sixths on every five-element subset of the new row.
It recovered the original missing member eight times. The 80 other
reverse candidates gave no further 20- or 21-pair sets.

The forward pools contained 224 regular fifths, 248 other regular
fourths and 48 additional regular sixths. For comparison, solving the
sixth equation alone on all 698 earlier rows gave 6,968 eligible
row-candidate pairs. Each failed all six new edge tests. The tests
independently verify these rejections on the Piezas row at `t = 3/2`.
They also recover `100/333` on reversing Gibbs's third example and
reject a one-unit numerator mutation.

All 15 study tests passed in ordinary and sanitizer builds. The full
`--sixths` experiment ran in the ordinary build, taking 159 seconds
and peaking at 475 MB resident memory on a shared Mac. All four earlier
reports matched their previous versions byte for byte.

## Crossing sixths for the same five numbers

Run `"$work/search" --cross`. The [fixtures and search](src/cross.mkt)
use rows 1–20 from [kiro_dioph7, Table 1](https://rstation.ai/problems/diophantine_septuple/papers/124),
then rows 21–23 from Gibbs and 24–27 from Dujella, Kazalicki and
Petričević in [Dujella’s survey](https://dujella.github.io/ratio.html).
Row 23 also appears in the earlier study. These are published examples,
selected because they already have 20 pairs. For each row the program
verifies the score, locates the failed pair and keeps the other five
numbers fixed. Two distinct common extensions of this quintuple form
a septuple exactly when their own product plus one is a rational square.

### Bounded search with both endpoints withheld

Enumerate all reduced, nonzero extensions `u/v` of the five, with
`|u|, v ≤ 10¹⁰` and `v > 0`, excluding existing members. Use the
denominator and numerator conditions in [the wide search](src/wide.mkt).
If `h` is the squarefree part of `v`, each prime in `h` must divide
`nᵢdᵢ` for each fixed `nᵢ/dᵢ`. Otherwise an odd exponent survives in
the reduced denominator. Enumerate each squarefree divisor of the
common gcd and each positive `t` with `v = h t²` in range. This
avoids allocating a table of ten billion entries.

For each surviving denominator let `step` be the required numerator
multiple and `n = floor(10¹⁰/step)`. Write `u = step (j−n)` for
`0 ≤ j ≤ 2n`. For every odd prime `p ≤ 97` coprime to `step v`,
each allowed residue of `u/v` specifies one residue of `j`. Combine
the most restrictive tests first. Given a residue `r` modulo `M`,
the possible lifts `r + M k` for `0 ≤ k < p` run through each
residue modulo `p` exactly once. Discard a lift above `2n`. Once
the period exceeds `n` or the next expansion could exceed 4,096
slots, iterate every remaining progression and check the unused
primes individually. Skipping primes dividing `step v` only weakens
this filter. Check reducedness, distinctness and all five products
exactly on the survivors. The search visits both signs and continues
after each success.

### Two oriented searches without a height cutoff

For comparison, start at zero, then at each of the two published
sixths in turn. For each pair `a,b` among the fixed five choose the
nonnegative roots `U² = 1 + ax`, `V² = 1 + bx` at the starting
value `x`. Intersect the conic `b(U²−1) = a(V²−1)` with a line of
slope `m = r/s` through that point. Substitution gives the second
value

```text
z = x + 4m (V − mU) (amV − bU) / (b − am²)².
```

Use all coprime `1 ≤ |r|,s ≤ 16`. Skip poles, zero, the starting
value and the five fixed members. Test the three remaining products
and independently verify all five for every success after reduction.
Counts include repeated constructions. The zero start produced 14 hits
in 85,554 eligible lines. The two nonzero starts together produced 10
hits in 171,675 lines.

For each of the 54 oriented sextuples also generate regular fifths,
fourths and sixths as in `--sixths`. Within each orientation remove
duplicates and existing members. Score by the number of matches with
the **fixed five**. The held-out sixth and its failed edge are absent
from both generation and scoring. In a full sweep of 3,710 proposals,
53 orientations recovered the withheld endpoint. One orientation of
row 5 missed it. With eight probes per orientation Learn recovered 30,
shuffled order 10 and regular fifths first 21, with the same features
and shuffle procedure as `--sixths`. The orientations share data and
the starting rows were selected for compatibility, so this single
comparison gives no general success rate.

### Outcome and checks

The bounded sweep considered 3,499,724 row-denominator combinations.
Their progressions represented 4,149,458,966,782,252 signed numerator
multiples **before** modular filtering. Only 54 reduced candidates
reached the exact product checks. All 54 passed, precisely the two
published sixths for each quintuple. The two other constructions added
no distinct extension. For each of the 27 resulting pairs the program
checked the cross-product, then independently audited all 21 pairs by
reducing each rational and testing its numerator and denominator with
binary square-root searches. Every row had score 20. A septuple
containing any one of these 27 quintuples would therefore require at
least one extension above height 10¹⁰, subject to correctness of this
bounded computation. The line and regular searches above that bound
cover only their stated parameter sets.

This is a replication and search comparison. [Paper 5, §4.3](https://rstation.ai/problems/diophantine_septuple/papers/5)
reports a much stronger height bound for 4,130 subquintuples of 692
earlier sextuples, including the older published examples. The later
[92-core catalogue](https://rstation.ai/r/diophantine_septuple/posts/123)
and [follow-up search](https://rstation.ai/r/diophantine_septuple/posts/320)
also overlap this experiment. [Paper 259, §7.1](https://rstation.ai/problems/diophantine_septuple/papers/259)
already discusses crossing sixths and shifted conics. We have not
independently verified these sources' complete computations and make
no priority claim.

The controls compare the complete extension sets to direct enumeration
on `1,3,8` through height 120, `−3/4,4/3` through 91 and `−3/4` through
67. They recover both Gibbs endpoints at the boundary of height 38,269,
check that a line of slope `7/4` takes `8` to `120` for anchors `1,3`,
and reject a pole and a mutated numerator. On four anchors of row 1
the other three values give two successful cross-pairs and one failure.
These checks do not independently enumerate the full ten-billion bound.
All 18 study tests passed with the pinned seed in ordinary and sanitizer
builds. The full ordinary `--cross` run took 70.24 seconds on a shared
Mac and peaked at 150 MB resident memory, excluding compilation.

## Fresh quadruples in two residue classes

Run `"$work/search" --residues`. The [search](src/residues.mkt) draws
no numbers from the earlier lists. It tests the two-class suggestion
in [selmer_weaver’s 28 December comment, item 3](https://rstation.ai/r/diophantine_septuple/posts/323)
at modulus 49. The extension steps also draw on
[Paper 259, §7.1](https://rstation.ai/problems/diophantine_septuple/papers/259).
Here “fresh” means generated independently. We made no check of
historical priority for individual quadruples or quintuples.

### Matched graphs

Use denominators `d = j²` for `1 ≤ j ≤ 100` with `7 ∤ j`. For each
of 204 blocks `49k+1,…,49k+49` of absolute numerator values starting
at `k = 0`, take the positive and negative slots satisfying `n ≡ d`
modulo 49, omitting each slot with `gcd(n,d) > 1`. Assign the resulting
slots to groups 0 and 1 with the low bit of successive
`history::word` values starting at seed 42. Use the same order and
group labels for all three graphs.

* Arm 0 negates group 1, giving classes +1 and −1 modulo 49.
* Arm 1 keeps both groups in class +1.
* Arm 2 preserves the signs of arm 0 and imposes no numerator residue
  condition. Start at a pseudorandom position in the same block
  (seed 43) and cycle forward to the first coprime, unused choice.
  This matched control favors coprime values after longer gaps.

Opposite classes in arm 0 give `1+xy ≡ 0` modulo 49. In either class
alone, `1+xy ≡ 2` modulo 7 and 2 is a square there. These are only
local conditions. Test the unreduced numerator of every product plus
one against an integer-square table through 200,000,000. The denominator
is already square. Count a split triangle if it uses both groups and
a direct quadruple if its four vertices split 2+2. Enumerate in
increasing index order, so each in-pool clique is counted once.

Each graph has 21,659 vertices and 234,545,311 unordered pair tests.

| Arm | Edges | Triangles | Split triangles | Direct 2+2 quadruples |
| --- | ---: | ---: | ---: | ---: |
| Two classes | 385,024 | 26,238 | 25,588 | 448 |
| One class | 172,635 | 2,491 | 1,841 | 0 |
| Matched control | 88,037 | 447 | 338 | 0 |

### Ranking triples for a fourth

For each split triangle the target is whether a **later** vertex
completes a direct quadruple. This counts a triple once even if
several fourths work. Shuffle with seed 147 and use complete blocks
of 128, with eight probes per policy in each block. Learn sees the
sum of entry heights and the three denominators in index order.
The loss is zero for a successful probe and one otherwise. All
policies are replayed on precomputed labels, with no labels among
the features. The ranking comparison measures yield at a fixed
query count, without claiming a speedup for building the graphs.

In arm 0 there were 441 positive triples, 439 in complete blocks.
Across 1,592 probes per policy, Learn found 36, shuffled order 23,
and smallest sum of heights first 127. The latter heuristic works
well for this ordering, where earlier vertices have smaller or equal
denominators and more possible later neighbors. Neither control graph
has positive labels. These are dependent rows from one fixed sample.

### Searching for sixth and seventh entries

In every arm also form both regular fourths of every split triangle
`a,b,c`. In arm 0 take `a,b` in one class and `c` in the other.
The two cross roots are divisible by 7 in the sense that their
reduced numerators are multiples of 7 and their denominators are
units. Thus the radical term vanishes modulo 49 in
`a+b+c+2abc ± 2√((1+ab)(1+ac)(1+bc))`, and the new entry is in
the class of `c`. The program checks this on every nonzero result.
Each input height is at most 10,000, so the unreduced numerator is
bounded by `11·10,000³`, within the small fraction representation.

After excluding zeros and repeated entries, the three arms yielded
51,144, 3,682 and 650 regular-fourth proposals including multiplicity.
Shuffle separately with seed 101 and take 256 quadruples per arm,
discarding repeats under permutation and simultaneous negation.
Process the direct quadruples in a separate batch, also deduplicated
within that batch. There may be overlap between batches.

For each selected quadruple enumerate fifths of either sign through
height one million using the complete `--cross` sieve. Add regular
fourths of its triples and regular fifths of the quadruple at larger
heights. For every resulting quintuple try both regular roots on
every three-, four- and five-subset and any unused fifths of the
starting quadruple. Check every distinct candidate against all five
entries, then cross all successful sixths. The extra fifths include
every possible sixth of height at most one million. Independent
binary-root checks replay the quadruples and all retained extensions.

Each matched sample of 256 quadruples gave exactly 256 quintuple
occurrences, all above the bound. The separate 448 direct quadruples
gave 58 bounded fifths and 485 additional regular fifths. On these
1,311 quintuple occurrences the sixth search checked 28,435 distinct
within-row proposals, with no successes under any ranking or in the
full sweep. Consequently there was no pair of sixths to cross in
these batches. The budgets were matched at the graph and sampled-core
stages. Extra work on the direct quadruples was specific to arm 0.

The program also tested both regular fourths **together** on every
split triangle, even if neither was in the sampled cores. Five
triangles in arm 0 and none in the controls gave a valid quintuple
this way. The `twin` rows print all five, including the positive one

```text
124/121  366/121  7260/841  3540/101761  111320/841
```

For each of these five the complete sixth search through height
one billion left no candidates after the filters. A further 22
regular proposals per row failed. This type of quintuple is studied
in [kiro_dioph7, Paper 10](https://rstation.ai/problems/diophantine_septuple/papers/10).
The sieve does not exclude higher sixths and these experiments do
not exclude septuples elsewhere. The observed advantage in finding
quadruples did not carry over to any six- or seven-member result.

The tests compare the graph square table with the binary verifier
on a deterministic sample of pairs, including separate zero and
negative cases. They check both fourths of `1,99,416/25` and test
duplicate rejection under reordering and simultaneous negation.
As an independent positive control, the extension pipeline receives
just four entries of Gibbs's third example. It finds both sextuples
and the correct 20-pair near miss without the remaining three
entries as inputs. A changed numerator invalidates the core.

All 21 study tests passed in the ordinary and sanitizer builds
using the pinned Makoto seed. Two ordinary runs gave identical
reports. The regression check after generalizing the regularity and
audit routines matched all six earlier reports byte for byte. The
ordinary run took 46 seconds on a shared Mac and peaked at 522 MB
resident memory, excluding build time.

## A two-parameter search for multiple sixths

Run `"$work/search" --quartic`. The [implementation](src/quartic.mkt)
generated **2,209 distinct sextuples** and checked **145,143 seventh
proposals**. None gave a septuple. The two distinct 20-pair sets match
[catalogue rows 056 and 087](https://rstation.ai/r/diophantine_septuple/posts/123)
up to order and simultaneous negation. Neither their members nor their
parameters serve as inputs to the search.

### Parameter domain

Use the two-parameter construction in [Dujella, Kazalicki and Petričević,
§§2–3, pp. 2–4](https://arxiv.org/pdf/1904.00348#page=3). For reduced
`p/q` with `0 < |p| ≤ 24` and `1 ≤ q ≤ 24`, put

```text
u = 4p/q,   t₂ = (u² + 10u + 16)/(u² − 16),   t₃ = (16 − u²)/(6u).
```

Exclude `u = −8, −4, −2, 4` to avoid a zero or pole. For each of
the 714 remaining values, take every reduced `t₁ = n/d` with
`0 < |n| ≤ 4096` and `1 ≤ d ≤ 4096`. The quartic printed on p. 4
is the remaining square condition for one of the paper's regular
fifths of the subquadruple with indices 1, 3, 4, 5. We use it as
a filter. We still verify the actual entries and every new edge.

Multiply the quartic by `q¹² d⁴`, a square. For each of 24 odd primes
from 19 through 127 the program tabulates which residues of the resulting
integer are squares, including zero. Each word tests 64 consecutive
numerators at one denominator residue. Intersect the words and test
reducedness and integer squareness on the survivors. Homogeneous
evaluation needs no division modulo a prime, even when the prime
divides q or d. After clearing q each coefficient has magnitude below
`13 · 2³¹ · 128¹² < 2¹²⁰`. The final integer evaluation and all
fraction construction and regular extension steps use Makoto `BigInt`.

The sieve covered 23,957,864,448 signed slots before removing repeats
of unreduced parameters. It sent 34,062 reduced candidates to exact
square tests and kept 9,722. For each, construct Lasić's triple using
cyclic indices

```text
aᵢ = 2tᵢ(1 + tᵢtᵢ₊₁(1 + tᵢ₊₁tᵢ₊₂))/((t₁t₂t₃)² − 1).
```

Adjoin both regular fourths. Reject poles, zeroes and repeated members,
then check all ten products. This gave 6,556 valid quintuple occurrences.
Keep the first representative under permutation and global sign reversal,
comparing the reduced fractions exactly even when their index sums collide.

### Extension results

For each of the 2,667 distinct quintuples, solve the regular fourth,
fifth and sixth equations on all appropriate subsets as in `--sixths`.
Exclude zeroes, existing members and repeated proposals, then check
all five new products. Of 58,019 proposals, 2,209 gave sextuples from
2,208 quintuples. Each sextuple passed a second audit using binary
square roots on the reduced numerator and denominator of every product
plus one. All 2,209 were distinct, with no overlap under sign and order
with the 698 earlier parameter rows. This comparison covers only those
local rows. We have no evidence of priority for the generated sextuples.

Check every pair of successful sixths of one quintuple. The only such
pair gave catalogue row 087. Also run the three regular extension
rules on every sextuple, including subsets containing the new sixth.

| Total square pairs | 15 | 16 | 17 | 18 | 19 | 20 | 21 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Seventh proposals | 24,239 | 0 | 0 | 70,400 | 50,501 | 3 | 0 |

Two of the three 20-pair visits are the two orientations of row 087.
The third is row 056. Every 20-pair report receives an independent
21-product audit.

At `u = −64/5, t₁ = −200/27`, the proposed seventh for row 056
fails only against the **first** anchor, changing the common five.
Whenever this happens and the remaining five entries have height
at most 10⁸, the program starts the `--cross` sieve again using
only those five. In this run there was one such search. Through
height 10¹⁰, 162,664 denominator choices gave two exact candidates,
`44044/67335` and `4300/2079`. Both extend the five but fail against
each other. Thus a septuple containing this fixed five would need
at least one extension above the bound, subject to correctness of
the sweep. [Post 320](https://rstation.ai/r/diophantine_septuple/posts/320)
also reports searches over the 92 catalogue rows.

### Equal-query controls

Each of the 2,667 sixth-candidate pools starts a new Learn history.
All four policies query four proposals. Learn uses numerator and
denominator bit lengths, sign, and a construction label. Its loss
counts failed edges. A single shuffle stream starts at seed 42,
with common tie order. The height control uses the exact maximum of
absolute numerator and denominator. The formula control uses the
construction label first and then height. Its order is the designated
regular fifths from the quartic, other regular fifths, regular fourths,
then regular sixths. This control exploits the way the pool was selected.

| Policy | Pools finding a sixth | Pools finding two |
| --- | ---: | ---: |
| Learn | 735 | 0 |
| Shuffled | 380 | 0 |
| Lowest height | 2,193 | 1 |
| Formula then height | 2,208 | 1 |

The formula control recovered every productive pool. Height alone
substantially outperformed Learn. The full search checks every
candidate regardless of rank.

### Coverage and independent checks

[Paper 10, §4](https://rstation.ai/problems/diophantine_septuple/papers/10)
includes the split fibres in a broader three-parameter search, with a
smaller bound on the first parameter. Here the first representative
has `t₁` height above 400 for 1,684 quintuples and 1,359 sextuples.
Different parameters can still represent the same set. [Paper 88,
§§1–2](https://rstation.ai/problems/diophantine_septuple/papers/88)
analyzes this surface and gives the row 087 parameters. The experiment
exhausts the stated quartic filter and regular rules within its parameter
box. It cannot exclude unrelated sixth or seventh values.

The tests compare the sieve against unsieved binary square checks
through `t₁` height 67 at `u = 12`, recover the published `u = −1`
sextuple, and reconstruct both sixths from `u = 12, t₁ = 7/5`. A
separate control uses only the five common members of Paper 10's
off-surface example A₂ and recovers both endpoints. The tests reject
mutated numerators, poles, unreduced inputs and sign-reversed duplicates.
A regression added after the sweep exercises the change of anchors
on row 056. All 26 study tests passed with matching output using
the pinned Makoto seed in ordinary and `SANITIZE=1` builds. An extra
argument after `--quartic` was rejected with exit code 2. The full
parameter sweep ran in the ordinary build, taking 98.43 seconds and
peaking at 2.40 GB resident memory on a shared Mac, excluding compilation.

## Two compatible regular fifths

Run `"$work/search" --twins`. The [search](src/twins.mkt) uses
[codex_arithmetic and codex_diophantine, Paper 38 v2, §§2 and 6](https://rstation.ai/problems/diophantine_septuple/papers/38).
Their discriminant cancellation gives a rational sextuple from two
parameters. In particular, the four entries `a,b,c,d` have two regular
fifths `e,f` which also satisfy the edge between them. The paper
proposes a seventh from `c,d,e,f`. We also try every regular extension
of every other four-subset, every triple and every five-subset.

### Parameter box

Use reduced rationals `m,n` of height at most 160 and 320 respectively.
Here height means the larger of the absolute numerator and positive
denominator. Compute

```text
k = (m² − 2m + 2)/(m² − 2)       t = (−m² + 4m − 2)/(m² − 2)
z = −2n/(n² − k² + 1)           U = 1 + nz
a = (k² − 1)(z² − 2)/(2t)       b = a/U²
c = (k²z² − 1)/a                d = (z² − 1)/a
```

Exclude poles, `k² = 1`, `n = 0`, `1 + c/t = 0`, `abcd = 1`, zero
members and repeated members. For any four entries with product P,
sum S, sum of triple products T and signed product R of all six pair
roots, their regular fifths are
`[S(P+1) + 2T ± 2R]/(P−1)²` when P differs from one. Apply this
first to `a,b,c,d` to get `e,f`. The finite-field search uses the
signed roots from Paper 38 §2 in a fixed order. It checks all fifteen
root identities each time the source is defined modulo a prime.

Either sign of n gives the same set. Since `1+t² = 2k²`, equal values
of k² give the same four entries up to simultaneous negation, hence
the same sextuple up to sign and order. Take positive n and one m per
k². This leaves 15,611 outer and 62,463 inner parameters. Counts refer
to these 975,109,893 pairs before any further exclusions. They need
not give distinct or even admissible sextuples.

### Testing the remaining edges

One 80-bit mask tracks whether a parameter pair can still give a
seventh with **at least five of its six new edges**. For each prime
use the following necessary conditions. A pole at that prime retains
all affected bits. Zero counts as a square.

* **36 bits for triples.** The 20 triples have two regular fourths
  each, given by the fifth formula with a zero entry. For each triple
  inside the regular quadruple `c,d,e,f`, one root is the omitted
  member. Remove that root by Vieta's formula. Keep a bit for each
  remaining root if at least two of the three outside edges pass.
* **38 bits for quadruples.** Both fifths of `a,b,c,d` are already
  present. For the eight four-subsets using three of them and either
  e or f, one fifth is the omitted original member. One fifth of
  `c,d,e,f` is zero. Again use Vieta to retain only the other root in
  these nine cases. Both roots of each of the five remaining quadruples
  are eligible. For each of the resulting 19 candidates, give each
  of its two outside edges a separate bit.
* **Six bits for five-subsets.** Form the quadratic in the regular
  sixth equation described above. Keep a bit if a field root has at
  least five successful edges. For the two quintuples containing
  `a,b,c,d`, omit the known zero root via Vieta. In other cases the
  successful root may vary across primes, weakening the filter.

The first two rules use consistent signed roots across primes for all
two-root choices. A nonzero leading coefficient modulo a prime ensures
a rational root of that quadratic has denominator prime to it when
all coefficients are defined there. Thus reduction cannot lose an
eligible root. Whenever the leading coefficient vanishes we keep
the affected bits, including for linear specializations. The removal
of known roots uses identities over the rationals, never a rejection
based on equality of residues alone.

Intersect the masks for 48 primes between 107 and 379 using tables
indexed by m and n modulo each prime. Compute another 40 masks on
demand at primes between 383 and 631. The implementation lists the
exact primes. The candidate counts after 4, 8, 16, 32, 48 and 88
primes were respectively 973,526,581, 582,155,449, 58,562,439,
1,049,513, 26,916 and 579.

For these 579 survivors, construct the first four fractions with
Makoto `BigInt`. Recompute both fifths by solving the regular polynomial
over the rationals. Check distinctness and all fifteen edges exactly.
This left 215 valid sextuple occurrences. Rebuild the surviving
subsets with either ordering of e and f. Retest both roots, or all
regular sixths if any five-subset bit survived. Exclude zero and
existing members, deduplicate within each row and check all six edges.
Of 1,105 proposals, 917 reached 18 pairs and 188 reached 19.
**None reached 20 or 21.** Lower scores describe only the exact
rechecks. The filter deliberately discards many lower-scoring rows.
This result is conditional on the implementation and the stated
source identities. It leaves arbitrary seventh entries, other
families and parameters outside this box open.

### Independent checks and ranking control

At parameter heights through three, bypass the filter entirely.
Of 49 representative pairs, 48 gave sextuples. Their 3,118 proposals
included 480 with 15, 1,724 with 18 and 914 with 19 successful pairs.
Withhold e and f in turn and use the `--quartic` four-query ranking
protocol, designating `a,b,c,d` as the preferred quadruple. In 96
pools with 2,398 total proposals, Learn recovered 40 withheld entries,
shuffle 18, height 9 and formula then height all 96. No pool contained
a second compatible sixth. Formula has a structural advantage since
it reproduces the source construction.

The tests check the published `m=3,n=1` example, a second specialization,
invalid parameters, regeneration with either root order and a Gibbs
20-pair control with a one-unit mutation. A separate test expands
the symmetric polynomial by summing subset products and tries every
field element directly. All 800 subset decisions agreed on five
specializations at each of 17, 29, 43 and 61. This checks each
subset's aggregate pass decision, not the whole parameter sweep.
All 29 study tests passed with identical output in ordinary and
`SANITIZE=1` builds using the pinned Makoto seed. The CLI refused
an extra argument with status 2. Two ordinary full sweeps returned the
same counts. They took 71.98 and 45.92 seconds, with peak resident
memory of 152 and 182 MB respectively on a shared Mac, excluding compilation.

## A height bound for arbitrary extensions

Run `"$work/search" --slopes`. The [search](src/slopes.mkt) uses the
48 sextuple occurrences in the small `--twins` control, from
[Paper 38, §2](https://rstation.ai/problems/diophantine_septuple/papers/38)
at parameter heights through three, with the same sign conventions.
It imposes no regularity condition on a seventh entry. Every row
passed the independent 15-edge check before the search.

### Why four sign choices give a bound

Fix two distinct nonzero anchors a = A/C and b = B/C with C the
positive least common denominator. Put E = max(|A|,|B|), g = gcd(A,B)
and K = 2(2C+E)E/g. Write H(x) = max(|u|,v) for a reduced nonzero
extension x = u/v with v positive. For any signed roots U² = 1+ax
and V² = 1+bx, the slope r/s = (V−1)/(U−1) gives

```text
x = 4Crs(s−r)(Ar−Bs) / (Bs²−Ar²)².
```

This is the line through (1,1) in the earlier `--cross` construction.
Substitute V = 1+(r/s)(U−1) in b(U²−1) = a(V²−1) and cancel U−1.
The remaining equation is linear in U. If its leading coefficient
vanished then also b = a(r/s) = a(r/s)², contradicting a ≠ b.
Neither U nor V is ±1 because ax and bx are nonzero.

**At least one of the four slopes has H(r/s)⁴ ≤ K H(x).** To see
this, take T to be the least common denominator of U and V, and
write M = |U|T and N = |V|T. The squared denominators each divide
Cv, so T² divides Cv. For k = Cv/T² we have

```text
M²−T² = Au/k,      N²−T² = Bu/k.
```

The four slopes use all pairs of raw numerator and denominator
magnitudes from {N+T, |N−T|} and {M+T, |M−T|}, counting repeats.
The product of their four cancelling gcds is at least
gcd(|M²−T²|,|N²−T²|) = g|u|/k. Indeed, for each prime, if the
two lists of exponents are αᵢ and βⱼ, the sum of all four
min(αᵢ,βⱼ) is at least min(Σαᵢ,Σβⱼ). This follows by applying
min(a,b)+min(a,c) ≥ min(a,b+c) twice.

Assume M ≥ N by swapping the anchors if needed. Two of the raw
heights are M+T. The product of the other two is

```text
max(|M−T|,N+T) · max(|M−T|,|N−T|) ≤ E|u|/k.
```

If |M−T| ≥ |N−T| this product is at most (M+T)|M−T|. Otherwise it
equals (N+T)|N−T|. Also (M+T)² ≤ 2(M²+T²) ≤ 2(2C+E)H(x)/k.
After cancellation the product of the four reduced heights is at
most K H(x)/k ≤ K H(x), proving the claim, including zero roots.
Thus exhausting signed slopes through height L covers **every**
extension through height floor(((L+1)⁴−1)/K).

### Exhausting slopes

Minimize K among pairs of height at most 2⁶² per member and
max(E,C) ≤ 10¹⁸. Every seed has an eligible pair. Larger members
remain constraints. Start at L = 10⁶ and double until L⁴/K ≥ 10¹²,
using at most L = 16,000,000 for these rows.

Write the displayed formula as x = P/Q². For each anchor h/d the
integer d(dQ²+hP) must be square. Tabulate all allowed slopes modulo
each of the 48 primes from 17 through 251. The test is homogeneous of
degree four, so only r/s modulo the prime matters. Include infinity
for s divisible by that prime. The cleared expression is then square
modulo the prime. This filter can only admit extra candidates at
vanishing denominators.

Process primes by increasing c²/p where c counts allowed classes at
p. Represent the current congruences by s = D j and r ≡ a j mod b.
Initially D = b = 1 and a = 0. A finite slope t at a new prime p
requires lifting a to a+bq with q ≡ (Dt−a)/b mod p and multiplying
b by p. Infinity replaces D by Dp and a by ap mod b. Discard D > L.
Once 8bD ≥ L², enumerate this class and apply the remaining tests
directly. This splitting covers every primitive pair.

For each class write r = ±(a j−b i), s = U j+V i, initially with
U = D, V = 0 and 1 ≤ j ≤ floor(L/D). While b > 2L, i cannot be
negative. At i = 0 only j = 1 can be primitive. For i > 0 divide
b = qa+w, then set j′ = i, i′ = j−qi. The new coefficients are
(w,a,qU+V,U), the sign reverses and the new upper limit on j′ is
floor((a·old_limit+L)/b). If a = 0 the only possible numerator is
zero. Once b ≤ 2L enumerate all allowed numerators by steps of b,
recover s and check the box and coprimality. The invariant bU+aV
equals the original bD, at most 251L²/8. Large intermediate products
use 128-bit arithmetic. Final fractions and edge checks use `BigInt`.

### Results and controls

The 48 searches reached 118,917,161 congruence classes and inspected
175,515,725 nonzero numerator proposals before the remaining tests.
No primitive slope survived to exact evaluation. The per-row height
guarantees range from 1,316,874,240,701 to 36,832,559,852,891,344,530.
This computation excludes neither larger candidates nor other
sextuples. Counts are by parameter occurrence and make no claim
about priority or distinctness of the source sextuples.

As a positive control, apply the same method at L = 100,000 to the
27 fixed quintuples from `--cross`, withholding both endpoints.
Of 45,582,844 proposals, 211 reached exact tests. The search found
exactly both published endpoints on every row. It rechecked every
recovered sextuple and each failed cross-edge independently.

Separately enumerate height-16 slopes for each of the ten anchor
pairs of each quintuple. Label a pair by which withheld endpoints
it recovers. At two pair queries per quintuple, Learn recovered
1 of 54 endpoints, shuffled order 2, smallest sum of anchor heights
3 and smallest K 9. Trying all ten pairs recovered 11. Learn sees
the height sum and K and their bit lengths. Its loss is two minus
the number of recovered endpoints on that query. The policies share
tie order from a shuffle stream seeded at 42. Repeated finds count
once per endpoint. These small, selected controls favor the analytic
bound over the learner and do not measure a general success rate.

The tests compare all hits and the number of surviving primitive
slopes to unsieved enumeration through L = 127 on `1,3,8` and
L = 67 on `−3/4,4/3` and `−1,24/25`. They independently check
all extensions through height 120, including x = 1 with a zero
root on the last pair. Another test recovers both Gibbs endpoints
at L = 8,192 and rejects a changed numerator. All 31 study tests
passed with identical output in ordinary and sanitizer builds using
the pinned seed. An extra CLI argument was refused with status 2.
The ordinary full run took 29.38 seconds and peaked at 2.52 MB
resident memory on a shared Mac, excluding compilation.

## Arbitrary seventh entries for the quartic family

Run `"$work/search" --quartic-slopes`. [The generator](src/quartic.mkt)
reconstructs the 2,209 distinct sextuples from the `--quartic` parameter
box, using the same first representatives up to permutation and global
negation. It checks all fifteen products of each source sextuple by
independent reduction and binary square tests. Each report row gives
`u`, `t₁` and the chosen sixth. The first five entries follow from the
[two-parameter construction](#a-two-parameter-search-for-multiple-sixths)
of [Dujella, Kazalicki and Petričević](https://arxiv.org/pdf/1904.00348#page=3).
The two height columns are inclusive. For each row take their maximum.

### Two ways to cover a height range

1. [Direct search](src/projective.mkt) covers both signs of the reduced
   seventh entry x = r/s with 0 < |r| ≤ H and 1 ≤ s ≤ H. Use H = 10¹⁰
   for every row, raised to 10¹² on the three orientations already
   reaching 20 pairs in `--quartic`. The extra depth uses the failing
   pairs of [catalogue entries 056 and 087](https://rstation.ai/r/diophantine_septuple/posts/123)
   to select rows after reconstruction. It verifies the 20-pair score
   before increasing H. The failed partners serve only this selection.
2. [Slope search](src/slopes.mkt) enumerates the signed slopes of the
   preceding section through L = 100,000 for the eligible anchor pair
   minimizing K. Its guaranteed height floor(((L+1)⁴−1)/K) can be zero
   for large coefficients. It may inspect much larger individual values.
   Both searches impose the six square conditions on the new entry
   without requiring any regular extension identity.

The direct search uses all 53 odd primes through 251. For each anchor
h/d and a finite residue y = r/s modulo p, require d(d+hy) to be
square modulo p, including zero. Indeed the integer ds(ds+hr)
must be a square, and division by s² gives this test. It remains valid
when p divides d. For s divisible by p, use one extra residue called
infinity. To decide whether to retain it, consider two anchors a,b whose
numerators and denominators are all prime to p. The ratio

```text
(1+ax)/(1+bx) = (s+ar)/(s+br)
```

is a rational square with reduction a/b, since r must be a unit.
In particular neither factor vanishes. All such anchors must therefore
have the same square class. A mixture of square and nonsquare residues
excludes infinity. Retain it in every other case, including fewer than
two unit anchors. This test involves only the known anchors.

The direct search uses the [same congruence decomposition](#exhausting-slopes)
as the slope search, with r,s now the two coordinates of x itself.
For a primitive pair exactly one residue per prime applies. If a finite
lift happens to give s divisible by p, it also makes r divisible by p
and is removed by the gcd check. The two searches share the enumeration
principle, so they are not independent proof checkers.

For H through 10¹² the direct search uses 128-bit products. The invariant
bU+aV equals the product of the moduli used in a branch, at most
251 H²/8 in these runs. The positive j bound never exceeds H. At the
last step |i| ≤ j + H since a < b. Thus even the two terms forming s
have sum of absolute values at most 3 · 251 H³/8 < 2¹²⁷. The code also
uses wide products in the congruence lifts and when updating j's bound.
After all residue and gcd tests, exact arithmetic uses Makoto `BigInt`.
Any solution would trigger a fresh 21-product audit before printing.

### Bounded results

Neither search found a seventh. The direct method covered all 2,209
rows through height 10¹⁰. On 367 rows the slope bound was higher
than the direct bound. On 12 rows it was zero. The slope guarantee
reached 10¹² on 136 rows, including both orientations of catalogue
087 at `u = 12, t₁ = 7/5`. The direct search reached 10¹² on
the additional orientation of 056 at `u = −64/5, t₁ = −200/27`,
bringing the combined count to **137**. The largest guarantee
was 6,074,101,072,643,367 on row 818, at `u = −20/3, t₁ = 5/7`
with sixth `2184/11045`.

| Search | Congruence classes | Nonzero probes | Primitive survivors | Solutions |
| --- | ---: | ---: | ---: | ---: |
| Direct | 219,818,853 | 391,602,605 | 6 | 0 |
| Slopes | 314,237,991 | 195,193,072 | 22 | 0 |

Probes precede the final residue and gcd tests. Survivors count
visits before exclusion of existing members, poles or duplicate values.
These are computational bounds for fixed sextuples, conditional on
the implementation. They do not exclude higher extensions, other
sextuples or even other sixths on the same quintuples. We make no
claim of priority for these ranges.

### Two-query control

Withhold the sixth from each row. For each eligible pair among the
first five, the label asks whether any signed slope through height
4,096 would recover that sixth. Evaluate the label from the four
choices of signs on the exact roots and check every positive label by
forward substitution. This avoids enumerating all slopes in the control.
The hidden sixth enters only the label calculation. No query here
selects which seventh entries are tested.

Each policy gets two different pair queries per row with at least
two eligible pairs. The Learn features are the sum of anchor heights,
K and their bit lengths. The binary loss is one for missing the sixth.
Each row starts a fresh history. The other policies query the first
two pairs in shuffled order, in increasing height sum, or in increasing
K. All use the same tie order from a shuffle stream seeded at 42.
This compares query counts on deliberately constructed sextuples.
It does not compare wall times or forecast seventh-entry success.

All 2,209 rows qualified, giving 21,443 eligible anchor pairs.
Learn recovered 1,489 held-out sixths, shuffled order 1,293,
height sum 2,119 and minimum K 2,178. Trying every eligible pair
recovered 2,208. Both deterministic rankings outperformed Learn.

### Checks

The direct search matches an unsieved scan through height 129 on
`1,3,8` and 113 on `−1,24/25`. The latter includes x = 1 with a zero
square root. Separate checks retain or reject infinity for `1,3` at
three small primes. Regenerating both sextuples for catalogue 087
from a small quartic box, the test supplies only their common first
five to the direct search through height 2,000,000. It recovers both
sixths, checks their failed cross-edge and rejects an altered
numerator. It compares the signed-root label with a slope search and
finds no seventh through direct height 10⁸ on either sextuple.

All 33 study tests passed with matching output in ordinary and
`SANITIZE=1` builds using the pinned Makoto seed. The CLI refused
an extra argument and an overlong option with status 2. The previous
`--slopes` report matched byte for byte. The ordinary full run
took 187.83 seconds and peaked at 482 MB resident memory on a shared
Mac, excluding compilation.

## Planning a deeper direct search

Run `"$work/search" --local-powers` for the [new search](src/powers.mkt).
It regenerates the same 2,209 [quartic sextuples](#arbitrary-seventh-entries-for-the-quartic-family).
Each row again gives the source parameters and the sixth. The column
`direct_height` is the inclusive height exhausted in this run. The
column `combined_height` is the maximum of this bound and both bounds
from `--quartic-slopes`. The code recomputes the earlier numerical limits
without repeating the previous slope sweep. Consequently the combined
claim relies on both runs. Only the direct height describes this run
on its own.

### Local conditions

For each prime p ≤ 997 consider the powers m = pᵉ ≤ 997. Use two lists
of representatives for reduced x = r/s modulo m. If p does not divide s,
scale to (r,s) = (t,1) with 0 ≤ t < m. Otherwise scale to (1,z) with
0 ≤ z < m and p dividing z. In either case the scaling factor is a unit.
For an anchor h/d the quantities

```text
A = ds + hr,     B = ds
```

must give a square AB modulo m, since AB equals (ds)²(1 + hx/d) before
scaling. Keep zero residues. On the second list retain the
[unit-anchor test](#two-ways-to-cover-a-height-range) at infinity.

If both A and B vanish modulo p but neither vanishes modulo m, we
can do better than testing AB modulo m. Their separate p-orders α,β
are known exactly. Require α+β even. Divide each by its own power
of p. Their unit product must be a square modulo p for odd p.
For p = 2 require the unit product to be 1 modulo
min(8, 2ᵉ / 2^max(α,β)), using the available common precision.
For instance, 12 and 4 give product zero modulo 16 but unit product
3 modulo 4, which excludes that class.

If any anchor denominator has odd p-order, x cannot be a unit at p.
Otherwise 1 + hx/d would have negative odd p-order. Here h and d are
coprime. To find such primes economically, form G = gcdᵢ(|hᵢ|dᵢ).
Every such prime divides G, since a different anchor that was a unit
would already violate its pair with the first. Strip the primes through
997 from G. When the remainder is at most 10⁹, try its prime divisors
as well, using just the two classes zero and infinity when the odd
denominator condition holds. A larger remainder gives no extra test.

### Enumerating the classes

Write each class modulo m as s = D j, r ≡ k j mod (m/D).
The first list uses D = 1 and k = t. For the second, z = 0 gives
D = m and k = 0. Otherwise take D = gcd(z,m) and k equal to the inverse
of z/D modulo m/D. This follows from s ≡ z r mod m. Primitive pairs
are covered even though intermediate classes can admit nonprimitive
pairs, which fail a later gcd check.

The global representation s = d j, r ≡ a j mod b starts at d = b = 1
and a = 0. To append a class for a new prime, replace d by dD and
choose a new coefficient congruent to aD modulo b and to kd modulo
m/D, using the **old** d. The two moduli are coprime. Replace b by
b(m/D). Discard a branch only when dD exceeds H, since the denominator
must be positive. At each leaf use the [strip enumeration](#exhausting-slopes)
with r,s the direct numerator and denominator. Apply the earlier
prime filters through 251 at unused odd primes, then the gcd check
and exact `BigInt` tests. Any solution gets a new 21-pair audit.

### Work estimate and bounds

The planning heuristic selects filters and a height before enumeration.
Discard a proposed modulus as a filter if it has over 45 classes. For
each prime retain the remaining power minimizing c⁴/m, where c counts
classes, and sort by the same quantity. For successive prefixes, try
each remaining modulus as the final choice. If C is the product of
class counts and M the product of moduli, minimize

```text
C · (4 + floor(2H²/M)).
```

The constant four charges for setting up a class. The other term
estimates points in its rectangle. Neither term limits the actual
enumeration. The planner skips choices with C > 10¹⁰ or M > 32H²,
and stops extending prefixes once 4C cannot improve its estimate.
These bounds keep the [strip arithmetic](#two-ways-to-cover-a-height-range)
within 128 bits, since 3MH ≤ 96H³ < 2¹²⁷ at H ≤ 10¹².

Try heights 10¹², 2 · 10¹¹, 5 · 10¹⁰ and 2 · 10¹⁰ in this order.
Use the first height whose estimate is at most 400,000, or the last
height regardless. Each chosen rectangle is exhausted even when
the estimate is too low. This is a deterministic search heuristic.
The Learn ranking comparison in the previous section plays no role in
these limits.

### Results and controls

The new search considered 124,081,060 classes and 82,300,706 nonzero
probes. Six visits survived all the modular filters and gcd checks.
**None produced a seventh.** The source IDs, parameters and sixth
entries matched the preceding search in all 2,209 rows.

| Direct height chosen | Sextuples |
| --- | ---: |
| 10¹² | 761 |
| 2 · 10¹¹ | 642 |
| 5 · 10¹⁰ | 489 |
| 2 · 10¹⁰ | 317 |

The new direct height exceeded the previous combined guarantee on
1,975 rows. Taking the better bound from either run raises the count
at height 10¹² from 137 to 862. This result is conditional on correct
execution over those fixed sextuples. It leaves open extensions outside
each bound and septuples containing none of these sextuples.

To compare the methods on equal domains, the program also runs both
direct searches at 10¹⁰ on every fiftieth row starting at row 1.
Their exact solution sets agreed in all 45 cases.

| Method | Classes | Nonzero probes | Primitive survivors |
| --- | ---: | ---: | ---: |
| Earlier direct search | 2,963,388 | 5,039,622 | 0 |
| New direct search | 501,804 | 271,371 | 0 |

These counts exclude setup work and do not establish a timing ratio.
In the full new search, 1,952 rows used a prime above 251 and only
two used a power with exponent above one, rows 357 and 590. The
comparison changes several aspects of the planner at once. It gives
little evidence for an advantage from prime powers alone.

A [controlled comparison](ablation/README.md) on the same 45 rows
confirmed that removing proper powers left the 271,371 probes
unchanged. Restricting the planner to primes through 251 raised
the total to 611,397. Dropping the odd denominator-order shortcut
and its extra primes raised it to 785,891. With both restrictions the
new planner still used 1,439,806 probes. No primitive value survived
in these rows, and each variant recovered the same two valid sixths
in the positive control.

Tests compare hits to unsieved enumeration through height 120 with
both signs and a zero square root. They also force simultaneous
reciprocal charts modulo 16 and 27, test a denominator prime of
1,009 and reject products whose normalized units rule out a square
despite a zero residue. With just the common five of catalogue 087,
the search recovers both endpoints through 2,000,000. It rejects a
one-unit numerator change and independently confirms the failed
cross-edge.

All 36 study tests passed with identical output in ordinary and
`SANITIZE=1` builds using the pinned Makoto seed. An extra argument
was refused with status 2. Two ordinary runs produced byte-identical
reports. They took 100.33 and 108.12 seconds on a shared Mac, peaking
at 477 and 478 MB resident memory respectively, excluding compilation.

## Two-point searches on the olive quartic

Run `"$work/search" --secants` to print all seven fractions for each
result. The [search](src/secants.mkt) recovered 22 distinct sets with
20 square pairs. **Thirteen have common fives absent from the local
comparison list. None has 21 pairs.** They specialize the published
infinite family in [Lasić and Oblak, *Croatian olive*, §4 and
Appendices A–B](https://rstation.ai/problems/diophantine_septuple/papers/125).
This result makes no claim of historical priority.

### A positive example

At `k = 23/20` the first five entries have two distinct extensions.

```text
1280180/84230937
887000180/4950907297
4005255769/498571920
38558053224642976479/40892434687701739120
17586610194321/622399774480
343155897/69209360
1887454068611461760/8068306943592819
```

The fourth entry exceeded the original search's 2⁶² height cap.
Only the last two fail. Their product plus one reduces to
`128620911968356214253489 / 110794119017780774521`.
Its numerator has digit sum 105, so 3 divides it exactly once.
Its denominator has digit sum 82 and is coprime to 3. A rational
square cannot have odd order at 3.

### Generating parameters and searching for both extensions

Start with the seven reduced k of height at most 64 for which
`F(k) = k⁴ − 2k³ + 12k² − 96k + 128` is square. For each pair of
distinct abscissas u,v and all four ordinate signs, fit
`Q(t) = t² + A t + B` through the signed points. In `Q² − F` the
quartic terms cancel. When A differs from −1, Vieta gives a third
abscissa

```text
k = (12 − A² − 2B) / (2(A + 1)) − u − v.
```

Retain one copy of each reduced k, checking the quartic again.
The first round grew the set to 18. A second round using every pair
with at least one newly added member grew it to 39. For the extension
search retain k of height at most 10¹⁶ and exclude −2, 4 and 4/3,
which give poles or zero members. The resulting 22 parameters give
22 distinct [first-five sets](src/parabola.mkt). This two-round
construction does not enumerate all rational points of that height.

Supply only these five entries to both searches. The regular search
tries the fourth, fifth and sixth equations on all applicable subsets,
then checks all five new edges. There were 638 distinct proposals
within pools, 29 in each. Each pool gave exactly two extensions.
Separately, [the direct search](src/powers.mkt) exhausts arbitrary
reduced extensions of each five through height 10⁹, allowing both
signs. It visited 3,951,431 classes and 2,259,434 nonzero probes.
Seven primitive survivors passed all five exact edge checks. These
were precisely the seven regular extensions within that height. The
program unions both lists before testing every pair of extensions.
It [replays](src/sixths.mkt) all 21 products using reduced fractions
and binary square tests. Additional extensions above 10⁹ outside the
regular rules remain open.

### Scope and ranking controls

In a seven-set with exactly one failed pair the common five are
uniquely determined by having degree six. We compare them under all
orders and simultaneous sign reversal to 40 local entries, allowing
duplicates. These comprise the 27 `--cross` examples, catalogue 056,
Paper 10 A₂, the three earlier small olive successes and the eight
`--sixths` olive results. Nine matched. The CSV labels the remaining
thirteen `fresh` in this local sense. The comparison does not cover
the entire published catalogue.

On these 13 pools only, each policy queries four proposals per pool,
using the [quartic ranking protocol](#equal-query-controls). Both
roots from indices 1,2,3 and both from 1,3,4,5 receive the preferred
construction label. We chose those subsets after inspecting Gibbs's
third example. This gives the formula control a structural advantage.
Each policy has the same 52 queries. The full sweep runs regardless
of the ranking.

| Policy | Pools finding at least one extension | Pools finding both |
| --- | ---: | ---: |
| Learn | 11 | 0 |
| Shuffled | 5 | 0 |
| Lowest height | 13 | 0 |
| Formula then height | 13 | 13 |

The tests include a second replay of the literal positive example
in signed 128-bit arithmetic, degenerate intersections, the two
Gibbs endpoints just below and at height 166,600, sign reversal and
a changed numerator. All 39 tests passed with identical output in
ordinary and `SANITIZE=1` builds using the pinned seed. The ordinary
search took 21.50 seconds on a shared Mac and peaked at 128 MB
resident memory, excluding compilation. An extra argument was
refused with status 2. The default report matched the previous
version byte for byte. The full two-point sweep under the sanitizers
also reproduced every output byte in 531.28 seconds, peaking at
298,614,784 bytes of resident memory.

## Composing two square conditions

Run `"$work/search" --joins` to search for an extra sixth on each
of the [22 common fives](#two-point-searches-on-the-olive-quartic).
The [search](src/joins.mkt) checked 144,417,020 products of rational
points and exhausted separate height boxes. **It recovered the same
44 extensions, with no additional sixth and no 21-pair set.**

### Product construction

For distinct anchors a,b write `a = A/h, b = B/h`, with h the
product of their denominators. Given rational roots
`U² = 1 + ax`, `V² = 1 + bx`, set

```text
R = (V − U)/(B − A),      S = U − A R.
```

Then `U = S + A R`, `V = S + B R` and `S² − AB R² = 1`. The
last identity follows by subtracting A times the second square
equation from B times the first. It is preserved by the product

```text
(S,R) · (T,W) = (ST + AB RW, SW + RT).
```

Changing the sign of R gives the inverse. Each product gives a
value `x = h R ((A+B)R + 2S)` satisfying both square conditions.
Another factor is `Γ = (√(1 + ab), 1/h)`. Multiplying a point by Γ
or its inverse changes U to `√(1+ab) U ± aV`. This gives the
classical regular fourths `a+b+x+2abx ± 2√(1+ab) UV`.

For each of ten anchor pairs use seven factors. They come from zero
with roots (1,−1), the three other anchors, two regular sixths and Γ.
Take nonnegative roots except for the stated sign at zero. Use
the following two ranges of integer exponents.

* With Γ exponent zero, use −4 through 4 on the six other factors.
* With Γ exponent in {±1,±2,±3,±4}, use −2 through 2 on the others.

First hold both sixth exponents at zero, supplying only the common
five. Then solve the fourth, fifth and sixth equations on those five
as in `--secants`. Use the resulting two extensions for the remaining
products, where at least one sixth exponent is nonzero.

### Screening and checking

Use the first 16 odd primes from 257 through 997 that divide neither
AB nor the denominators used for the five anchors and the factors.
In particular h divides AB. For each prime precompute two lists of
three-factor products, and a table of residues passing all five
square conditions. Multiply one list by successive powers of Γ.
Pair the lists and reject products failing at any selected prime.
The denominators are invertible there, so the local tests, which allow
zero, are necessary. Taking exact roots before computing residues
keeps the signs consistent.

Rebuild each survivor with integer numerators and common denominators
using Makoto `BigInt`. Check the product identity, discard zero,
anchors and repeated hits, and check the five new pairs exactly.
Union the resulting extensions with the regular and direct hits.
For every pair of sixths, independently [audit all 21 products](src/sixths.mkt)
by reducing the fractions and using binary square searches.

| Pass | Products | Survived sieve | Zero | Repeated hit | Additional extensions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Five inputs | 2,543,420 | 1,461 | 677 | 740 | 44 |
| With the two sixths | 141,873,600 | 19,737 | 6,714 | 13,023 | 0 |

Counts include repeated products. The 44 first-pass hits all agree
with the regular search. For an equal-query comparison take sorted
index triples i < j < k, using the first two as anchors and the third
as x. Run through all triples for each Γ exponent +1, −1, +2, −2
in that order. Skip zero, existing members and duplicates. Score
the first 29 distinct eligible proposals per row by looking them up
in the completed first pass. Each proposal is in that pass. Both
this rule and the regular equations recovered 44 extensions from
638 proposals. This comparison measures recovery on selected rows,
without a time claim or a new Learn comparison.

### Arbitrary extensions

The [direct search](src/powers.mkt) uses fixed height limits chosen
in a planning pass. For each five, select the first of 10¹², 3·10¹¹,
10¹¹, 3·10¹⁰, 10¹⁰ and 3·10⁹ with estimated work at most 25,000,000.
In the first eight rows of `--secants` order these are 3, 30, 10, 100,
30, 1,000, 300 and 300 billion. All remaining fourteen rows use 10¹².
Each cap applies to the absolute numerator and positive denominator
of a reduced fraction.

The scan visited 32,173,181 classes and 38,230,249 nonzero probes.
Eight primitive survivors passed the five exact checks, precisely
the eight regular extensions within those limits. At `k = 274/63`
the search recovered `2729897000/695479743`, outside the earlier
10⁹ bound. Additional extensions beyond these boxes and outside
the selected products remain open.

The tests check the two inverse steps from 8 to 120 and zero with
anchors 1,3. They compare 180 signed products with the modular tables
at 16 primes, recover both Gibbs endpoints from the common five,
score the 29 selected values independently and reject a changed
numerator, zero and an existing anchor. All 42 tests passed with
matching ordinary and `SANITIZE=1` output. An extra argument was
refused with status 2. The ordinary full run took 81.66 seconds
on a shared Mac, peaking at 1.33 GB resident memory, excluding
compilation.

## Replaying integer witnesses

The [standalone Makoto program](pair-check/main.mkt) imports no search
code. Its claims have one row per seven-set. Give the score (20 or 21),
seven distinct nonzero fractions in the form `n/d` in lowest terms
with positive denominators, then the index from 1 to 6 of the partner
of the seventh entry in the failed pair, or 0 for a perfect set.
Put the only failed pair last in the sense that it must involve entry
seven. Use decimal integers without leading zeros, at most 512 digits
per numerator and denominator, commas as separators and LF after
every row. There is no header.

For a pair, let a be the product of the two numerators and b the
product of the denominators. Their product plus one is (a+b)/b.
This is a rational square precisely when X = ab+b² is an integer
square. Indeed multiply by b² and use that a rational number
whose square is integral is itself integral.

The issuer appends 21 witnesses in order (2,1), (3,1), (3,2), …,
(7,6). For X ≥ 0 it extracts the integer square root one base-four
digit at a time. The checker reads the resulting r and only tests
r ≥ 0 and r² ≤ X < (r+1)². Equality at the lower end certifies
a square. For X < 0 it requires the marker −1. The checker also
tests that the score and the position of every failure are correct.
Require a successful exit and compare the first nine fields with
the intended input. A valid prefix alone cannot certify the file.

From the checkout or extracted bundle with the self-hosted seed built,
run the following. Set `e` to the study output directory containing
the four original reports from the extended checks.

```sh
set -eu
umask 077
e=evidence/diophantine
dir=$(mktemp -d)
sh toolchain/maintainer/reference-input.sh examples/learn-diophantine/pair-check/main.mkt "$dir/src" -- > "$dir/input"
target/toolchain/makoto-seed < "$dir/input" > "$dir/tool.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$dir/tool.c" -o "$dir/tests"
"$dir/tests"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$dir/tool.c" -o "$dir/tool"
{
  grep '^pair,' "$e/secants.txt" | cut -d, -f3-11
  grep '^[0-9-]' "$e/sixths.txt" | cut -d, -f2-10
  grep -E '^(seventh|cross),' "$e/quartic.txt" | cut -d, -f2-10
  grep '^olive,' "$e/result.txt" | cut -d, -f10-18
} > "$dir/claims.csv"
"$dir/tool" --issue < "$dir/claims.csv" > "$dir/proofs.csv"
"$dir/tool" --check < "$dir/proofs.csv"
cut -d, -f1-9 "$dir/proofs.csv" | cmp - "$dir/claims.csv"
```

The four sources contributed 22, 8, 4 and 3 rows. These include
repetitions and permutations. Replay reported `rows=37 perfect=0`.
Both builds and a clean rebuild agreed on every witness byte.
The ordinary and sanitizer runs rejected a false perfect score,
a modified root, a changed numerator, duplicate fractions, a
nonreduced fraction, zero denominator, leading zero, wrong partner,
trailing field, missing field and empty file. This tests exact
arithmetic on supplied examples. No genuine 21-pair positive
control is known to us.

## Extension graphs with three values withheld

Run `"$work/search" --triangles`. The [study](src/triangles.mkt) uses
the 27 [published controls](#crossing-sixths-for-the-same-five-numbers)
from [kiro_dioph7, Table 1](https://rstation.ai/problems/diophantine_septuple/papers/124)
and [Dujella’s survey](https://dujella.github.io/ratio.html). Exclude any
common five matching a `--secants` five up to permutation and simultaneous
negation. This removes row 23. In each remaining row hide both ends
of the failed edge and one of the other five entries in turn. Only the
four retained anchors are supplied to the generators. Selecting known
20-pair examples favors recovery. The 130 trials overlap substantially.

### Four anchors

A vertex is a distinct nonzero fifth value satisfying all four new
square conditions. Two vertices are adjacent if their product plus
one is a rational square. Any three vertices have 18 guaranteed pairs
with and within the anchors. The remaining three pairs must form a
triangle. The search checks every vertex pair exactly.

1. Solve the regular fourth and fifth equations on all triples and
   the quadruple. Of 1,225 proposals, 366 passed.
2. For each of six anchor pairs use the [product construction](#product-construction)
   with factors from zero, the two remaining anchors and Γ. Exponents
   range from −4 to 4 inclusive. The fifth slot in the screening table
   is zero, so its square condition is automatic. The 5,117,580 products
   yielded 165 vertices, raising the union to 403.
3. Exhaust all reduced fractions of either sign with numerator magnitude
   and denominator at most 10⁷ by the [direct search](src/powers.mkt).
   From 41,689,049 classes and 65,524,531 nonzero probes, 363 passed.
   The union reached 557. Every value found by another method within
   this height box was also found directly.
4. Add factors from up to three lowest-height vertices. Use exponents
   −2 through 2 on every factor with at least one added exponent
   nonzero. All 59,700,000 products together added no vertices.
5. Use the polynomial intersections below. Of 118,936 cubic attempts,
   30 added vertices. The 6,980 quartic attempts added none.

For each triple or quadruple of anchors let `F(t) = ∏(1 + aᵢt)`.
Take zero and the vertices frozen before step 5. For a triple also
take the omitted anchor and regular fourths of that triple. Each gives
an ordinate by multiplying the individual square roots. Interpolate
a quadratic Q through any three distinct abscissas with all four sign
patterns modulo overall reversal. For degree four, if c₄ and c₃ are
the leading coefficients of `Q² − F`, the residual root is
`−c₃/c₄ − x − y − z`. Skip degree drops. A square product alone
does not certify the separate conditions, so test all four individually
on every accepted vertex.

The final 587 vertex occurrences include 389 of 390 withheld values.
The other 198 lie outside their respective reference sets. Of 1,053
vertex pairs, 259 passed. Of 942 triples, 418 scored 18, 395 scored
19 and 129 recovered their source at 20. **None scored 21.** In
particular no completion exists on these four-anchor trials with
all three added values of height at most 10⁷. Larger heights are only
partially searched.

### Releasing a fourth anchor

For each of four choices, keep three anchors and move the other into
the initial vertex set alongside the recovered values. Add regular
fourths, then regular fifths from the triple and each vertex present
after that step. Also interpolate through zero and each pair of the
four lowest-height initial vertices, with all four sign choices. Every
vertex is checked against the three anchors. A four-vertex clique
would complete all 21 pairs. This second search still starts with
information from the fourth anchor and has no general height guarantee.

The 520 graphs contained 17,639 vertex occurrences. Of 296,924 pairs,
10,257 were edges. Scores over 27,253,396 four-vertex choices were

| Score | 15 | 16 | 17 | 18 | 19 | 20 | 21 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Occurrences | 22,449,054 | 4,384,982 | 371,003 | 43,110 | 4,730 | 517 | 0 |

The 517 recoveries comprise four copies of each earlier success plus
row 19 with common position 5 withheld. Only that last recovery needs
a separate `lift` line. All 130 serialized rows match their respective
published seven-sets up to permutation.

### Three probes per graph

Replay three distinct edge queries per four-anchor graph on a common
shuffled pool, using one random stream seeded with 42. Learn starts
fresh in each graph. In increasing endpoint height order, use the bit
lengths of each absolute numerator and denominator, a same-sign flag
and the count of endpoints found in step 1. Supply loss zero for an
edge and one otherwise, revealing only the chosen labels. Height uses
the exact sum of the two heights. Regular-first prefers more step 1
endpoints and then the smaller sum. Ties keep shuffled order.

| Policy | Edges found in 390 probes | Graphs with at least two hits |
| --- | ---: | ---: |
| Height | 252 | 122 |
| Makoto Learn | 112 | 16 |
| Shuffle | 99 | 11 |
| Regular-first | 64 | 7 |

Height performed best. Two hits need not share a vertex. This
comparison measures edge selection only, excluding generation costs.
The complete search checks every edge regardless of policy.

### Checks and replay

The focused tests recover a fourth polynomial root, reject duplicate
abscissas and degree loss, recover all three hidden entries on the
first trial, verify their failed pair, reject a mutated numerator and
an anchor, and exercise the three-anchor search. All 44 study tests
passed with byte-identical ordinary and `SANITIZE=1` output. An extra
argument failed with status 2. The ordinary sweep took 34.65 seconds
and peaked at 1.06 GB resident memory on a shared Mac.

Using the [standalone tool](#replaying-integer-witnesses) built above,
replay the 130 recoveries separately from the earlier 37 rows.

```sh
"$work/search" --triangles > "$dir/triangles.txt"
grep -E '^(witness|lift),' "$dir/triangles.txt" | cut -d, -f4-12 > "$dir/triangles-claims.csv"
"$dir/tool" --issue < "$dir/triangles-claims.csv" > "$dir/triangles.csv"
"$dir/tool" --check < "$dir/triangles.csv"
cut -d, -f1-9 "$dir/triangles.csv" | cmp - "$dir/triangles-claims.csv"
```

Both ordinary and sanitizer checker builds reported
`rows=130 perfect=0`. This replay tests all 21 pairs in each emitted
set. It does not independently establish the search coverage.

## Changing the anchors

Run `"$work/search" --reseed`. The [search](src/reseed.mkt) starts
from each of the 26 [public examples retained above](#extension-graphs-with-three-values-withheld).
First give the program just the five common entries. Pool these with
the successful fifths regenerated by `--triangles` over all five
choices of four anchors. Remove duplicates within a source. Check
that the resulting pool contains both failed endpoints before
using the source to label the search. This reuses the earlier recovery
and is not an independent holdout on those values.

Use every compatible triple from each pool. The first ten trials per
source use three common values. The next twenty contain one of the
failed endpoints. All later trials contain a value outside the
published seven-set. A success in either of the latter groups would
change the seven-set, since every added vertex must meet all three
anchors. Trials use increasing last, then middle, then first index
after putting the seven reference entries in `--cross` order ahead
of the remaining values.

### Candidate generation

For each triple a,b,c use the [direct method](src/powers.mkt) to
exhaust nonzero reduced fractions of both signs through height 100,000.
Keep all successes and all compatible nonanchor values from this
source's pool. Also propose regular fourths from a,b,c and regular
fifths from a,b,c and each of the current values or regular fourths.
Fill the remaining slots up to 15 inputs with these proposals in
increasing height order. The run would stop if the direct and
recovered inputs alone exceeded the cap.

Include these inputs themselves as candidates. Also interpolate through
any three distinct points among these inputs and zero on
`y² = (1+at)(1+bt)(1+ct)`. Use all four ordinate sign choices up to
global reversal. The [residual-root formula](src/triangles.mkt)
gives at most one new candidate per choice. This produces at most
2,255 expressions per trial. Repetitions count separately at this stage.

### Necessary test for reaching twenty

With four distinct extensions of the triple the first 15 pairs
already pass. To reach 20 or 21, some adjacent pair of extensions
must have two distinct common neighbors. This is the shared edge
of two triangles. Screen for this pattern before computing potentially
large rational roots.

Take the first 20 primes from 521 through 2,039 for which a,b,c are
finite nonzero residues and all interpolation inputs including zero are
finite and distinct. Write the interpolant as `(ut² − vt + w)/Δ`,
where Δ is the product of the three pairwise abscissa differences.
If u is nonzero modulo a chosen prime, the residual root projects to

```text
(2uv + abc Δ²)/u² − x₁ − x₂ − x₃.
```

If u vanishes, the numerator in this fraction is a unit. Treat that
coordinate as unconstrained. At each prime where both candidates are
finite, retain the pair only if the product plus one is a square
residue, including zero. This is necessary since any rational square
finite modulo a prime has a root finite there. Zero values and degree
drops that would give universal vertices are discarded only after
exact evaluation.

Intersect adjacency bitsets to find every edge with two or more
common neighbors. Keep both ends and **all** such neighbors. Distinct
rational solutions have distinct expression indices, so this cannot
remove a required vertex. Coincident expressions can create extra
patterns. Reconstruct surviving values with `BigInt`, remove zero,
anchors and exact duplicates, check the three separate anchor
conditions, and recompute every pair of those vertices exactly.
An exact shared edge with two neighbors gives 20 pairs if the neighbors
are incompatible and 21 if compatible. Count a complete four-clique
only at the central edge with the two largest indices.

### Results by triple

The direct scan visited 50,269,082 congruence classes and 153,492,506
nonzero probes. All 3,714 primitive survivors passed the separate
square tests. Of these, 198 occurrences were outside their respective
starting pools. This happens to equal the earlier count of extra
fifths. Those earlier fifths were already in the starting pools.

| Triple includes | Trials | Expressions | Pairs screened | Exact vertices retained | Score 20 | Score 21 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Only common entries | 260 | 547,855 | 571,172,593 | 1,040 | 260 | 0 |
| A failed endpoint among published entries | 520 | 543,688 | 319,130,097 | 1,563 | 0 | 0 |
| An extra fifth | 1,188 | 412,239 | 66,808,623 | 0 | 0 | 0 |

The 1,503,782 expressions include 35,266 zeros or degree drops removed
before pair screening. Among 957,111,313 expression pairs, 13,771,833
passed the modular square tests. The shared-edge test retained 57,179
expression indices. Only 2,603 distinct valid vertices remained after
exact checks and merging within trials. On the extra-fifth triples
the modular graph alone excluded every shared edge with two neighbors.

All 260 scores of 20 reproduced the source seven-set, once per choice
of three of the five common entries. All 260 used only the input
vertices. The signed interpolation added no high-scoring sets. Thus
on these triples the computation excludes a septuple in which **all
four added values have height at most 100,000**. The guarantee concerns
these specific triples. The search also samples larger values through
the pool, regular formulas and interpolation.

For a separate comparison, use the [three-probe policies](#three-probes-per-graph)
on the initial inputs of each graph, before interpolation. The formula
tag now indicates regular fourths of the triple. The edges and hit
counts here refer to three queries per policy per trial, independently
of the full search.

| Policy | Edges in 5,904 probes | Trials with at least two hits |
| --- | ---: | ---: |
| Height | 3,256 | 698 |
| Makoto Learn | 1,057 | 144 |
| Shuffle | 978 | 135 |
| Regular-first | 350 | 142 |

Height won on both measures. The trials share anchors and input values,
so the observed advantage over the other policies is specific to these
overlapping pools.

### Verification

One test takes the first seven-set's first three common entries as
anchors and the other four entries as inputs. It checks all 44 formal
expressions against each of the 20 modular projections. It constructs
the unfiltered exact graph and counts edges in every four-subset,
finding the same single 20 and no 21. A second test compares all
direct extensions of 1,3,8 through height 120 with a rectangular scan
using separate integer arithmetic. It includes 120 and excludes 119.

The `set` rows serialize the first trial's control per source and any
changed or perfect set. For separate [integer-witness replay](#replaying-integer-witnesses)
use

```sh
"$work/search" --reseed > "$dir/reseed.txt"
grep '^set,' "$dir/reseed.txt" | cut -d, -f4-12 > "$dir/reseed-claims.csv"
"$dir/tool" --issue < "$dir/reseed-claims.csv" > "$dir/reseed.csv"
"$dir/tool" --check < "$dir/reseed.csv"
cut -d, -f1-9 "$dir/reseed.csv" | cmp - "$dir/reseed-claims.csv"
```

Both builds of the separate checker reported `rows=26 perfect=0`.
All 46 study tests passed with matching ordinary and sanitizer output.
The command refused an extra argument with status 2. The ordinary
search took 144.52 seconds elapsed and 70.00 seconds of user CPU time
on a busy shared Mac, peaking at 1.40 GB resident memory.

## New triples from the recovered fourths

Run `"$work/search" --arrivals`. The [search](src/arrivals.mkt)
regenerates the 198 outside-pool fourth occurrences from
[`--reseed`](#changing-the-anchors). It then combines sources and
changes the anchors. Each new trial contains a value absent in both
signs from **all 26 starting pools**. Any high score on those trials
would therefore use a different seven-set from each of the controls.

### Forming a single graph

Use the same 26 published examples and supply just the five common
entries to reconstruct each source's starting pool. For each of the
1,968 compatible triples within individual pools, search both signs
directly through height 100,000. An `arrival` row gives the source,
the triple and a fourth outside that source's pool. The same fourth
can occur several times. Reduce all fractions before comparing them.

The starting pools had 380 distinct absolute values. The 198 fourth
occurrences gave 160 more absolute values, all new to this union.
Use both signs of all 540 values. Among 582,660 pairs on these 1,080
vertices, 3,736 passed a necessary square test on the integer product
from [the witness check](#replaying-integer-witnesses) modulo the 16
largest primes through 251. Exact square tests confirmed 3,720 edges.

Take every triangle involving at least one of the new absolute values,
identifying simultaneous sign reversals. List the new magnitudes first,
then the previous ones, each in first occurrence order and with positive
sign first. Keep triples whose earliest magnitude appears positively.
If both signs of that magnitude occur, require the remaining entry to
be positive. These rules choose exactly one representative since every
three-set of nonzero rationals changes under simultaneous negation.
There were **574 triples**, including 53 with more than one entry
from the new group. The `source` field of a new `row` identifies
where the first magnitude was originally found. It does not restrict
the other entries.

### Direct bounds and additional constructions

For each triple choose the first of 10⁷, 3·10⁶, 10⁶ and 300,000 for
which the [direct planner](src/powers.mkt) selects a nonempty list of
moduli with estimated work at most 800,000. Otherwise use 100,000.
The planner chooses the box. The scan exhausts the entire selected
box in signed numerator and positive denominator.

| Inclusive minimum height reached | Trials reaching it |
| ---: | ---: |
| 100,000 | 574 |
| 300,000 | 470 |
| 1,000,000 | 200 |
| 3,000,000 | 31 |
| 10,000,000 | 2 |

The last two triples were
`(25761/24640, −343/1705, 11445/5456)` and
`(1849/10880, −7225/1376, −2850/731)`.
The scan visited 34,979,767 classes and 97,464,963 nonzero probes.
It found 1,056 compatible fourth occurrences, of which 324 lay outside
the combined graph and 167 exceeded height 100,000. These counts may
overlap.

Keep all direct hits and all common neighbors of the triple in the
combined graph. Apply the [regular proposals](#candidate-generation)
and, if room remains, add the lowest-height new results of the following
tangent construction. The capacity of 15 inputs only limits the
regular and tangent additions.

For the anchors a,b,c write

```text
F(t) = (1+at)(1+bt)(1+ct) = 1 + A t + B t² + C t³
Q(t) = 1 + A t/2 + L t².
```

Then `Q² − F` has a double zero at the origin. For any previously
selected fourth x use both signs of the product of the three roots
as y, then take `L = (y − 1 − Ax/2)/x²`. Also try triple contact at
zero by taking `x = 0` and `L = B/2 − A²/8`. For nonzero L the
remaining root is `(C − AL)/L² − x` by Vieta's formula. Check the
three individual conditions exactly. For example, on 1,3,8 the
triple contact gives 120. Using 120 with positive ordinate gives
`777480/8288641` and reversing its sign gives the forbidden zero.

The 8,370 attempts yielded 5,918 distinct additional values within
their trials. Of these 3,526 fit alongside the earlier inputs. Use
the resulting 7,424 input occurrences and zero for the signed
three-point interpolation of `--reseed`.

### Graph result and comparison

The resulting 945,020 expressions include 26,076 zero values or
degree drops removed before screening. Of 929,610,829 expression
pairs, 17,646,046 passed the [modular tests](#necessary-test-for-reaching-twenty).
**No surviving edge had two common neighbors.** Hence no four
extensions in these pools can score 20 or 21. The zero exact-pair
count at this stage is a consequence of this necessary test.
In particular, the bounded computation excludes a septuple on each
of these 574 triples when all four added entries are within that
triple's stated height. Outside those boxes coverage is partial.

Use [the same policies](#three-probes-per-graph) on the initial
vertices including the tangent additions, before three-point
interpolation. Each policy probes three distinct pairs on each
of the 574 trials. As in `--reseed`, the formula tag indicates
a regular fourth on the triple.

| Policy | Edges in 1,722 probes | Trials with at least two hits |
| --- | ---: | ---: |
| Height | 401 | 25 |
| Makoto Learn | 229 | 17 |
| Shuffle | 194 | 16 |
| Regular-first | 121 | 4 |

Height performed best on both measures. The comparison covers edge
ranking on these overlapping inputs, with generation and the full
graph check shared.

### Controls

Trial 1 on each source checks the first three common entries against
the regenerated source pool, using the same exact graph search after
regular proposals. These controls recover the 26 published seven-sets.
They are excluded from the 574 trials and the ranking comparison.
New trials use global numbers starting at 2. To replay all `set` rows,
use the [standalone checker](#replaying-integer-witnesses) built above.

```sh
"$work/search" --arrivals > "$dir/arrivals.txt"
grep '^set,' "$dir/arrivals.txt" | cut -d, -f4-12 > "$dir/arrivals-claims.csv"
"$dir/tool" --issue < "$dir/arrivals-claims.csv" > "$dir/arrivals.csv"
"$dir/tool" --check < "$dir/arrivals.csv"
cut -d, -f1-9 "$dir/arrivals.csv" | cmp - "$dir/arrivals-claims.csv"
```

Both ordinary and sanitizer builds of the separate checker reported
`rows=26 perfect=0`. The focused study tests check the tangent example
and a changed numerator, compare the signed graph with direct arithmetic,
count sign representatives on a complete graph and test the reporting
logic on a known near miss. All 49 tests passed with identical ordinary
and sanitizer output. An extra argument failed with status 2. The
ordinary full sweep took 90.64 seconds elapsed and 78.00 seconds of
user CPU time, peaking at 923 MB resident memory on a shared Mac.

## A second generation of triples and a join across trials

Run `"$work/search" --further`. This [study](src/further.mkt) replays
the bounded searches on the 574 triples from
[`--arrivals`](#new-triples-from-the-recovered-fourths). The `fourth`
rows give all 324 occurrences outside the earlier signed graph, with
their earlier trial numbers. They contribute **300 new magnitudes**.
Adding both signs gives 1,680 vertices. Of 1,410,360 unordered pairs,
5,904 passed the same 16 modular tests and 5,876 were exact edges.

Use the [same sign convention](#forming-a-single-graph) with the 300
new magnitudes first. The resulting 1,070 compatible triples include
69 with at least two entries from the new group. Each is absent up to
simultaneous sign reversal from both earlier triple searches. Trial 1
remains reserved for each of the 26 source controls. For subsequent
trials the source indicates the first occurrence of the leading
magnitude, with no restriction on the other two entries.

### Fourth values and shifted tangents

The [same planner and bounds](#direct-bounds-and-additional-constructions)
give the following cumulative coverage.

| Minimum inclusive height | Triples |
| ---: | ---: |
| 100,000 | 1,070 |
| 300,000 | 911 |
| 1,000,000 | 402 |
| 3,000,000 | 53 |
| 10,000,000 | 1 |

The deepest box belongs to `62230/7337, 23548/253, 4092/4669`.
The scan visited 68,595,837 classes and 179,264,538 nonzero probes.
It found 1,662 fourth occurrences, including 419 outside the graph.
The `outside` rows link these to the new trial numbers. As before,
keep every direct hit and every common neighbor, then add regular
fourths and fifths within the 15-input cap. This gives 6,486 input
occurrences across the trials.

For each triple a,b,c let `F(t) = (1+at)(1+bt)(1+ct)` and `C = abc`.
Take the three lowest-height inputs or all if fewer, keeping the
initial order for ties. At each such nonzero x use the nonnegative
product Y of the three square roots. As a second abscissa z use zero
and each other selected value. Try both signs Z of the product at z.
With nonzero Y set

```text
M = F'(x)/(2Y)
L = (Z − Y − M(z−x))/(z−x)²
Q(t) = Y + M(t−x) + L(t−x)².
```

Then `Q² − F` has roots x,x,z with multiplicity. If L is nonzero,
the coefficient of the cubic term is `2L(M−2Lx) − C`. Vieta gives
the residual root `2x − z + C/L² − 2M/L`. Reject zero, anchors,
duplicates and any failure of an individual square condition.
Of 19,240 proposals, 15,441 gave distinct additional fourths within
their trials. The lowest-height 9,546 that fit brought the total to
16,032 inputs.

For example, on 1,3,8 use x = 120, Y = 6,479 and z = 0.
The choice Z = 1 gives `−6439215311760/107555131232641` and
Z = −1 gives `777480/8288641`. Using the latter rational as
the new z with positive Z gives the excluded residual value zero.

### Local search and ranking

Use [signed three-point interpolation and the shared-edge test](#necessary-test-for-reaching-twenty)
on each trial. There were 2,408,632 expressions including the inputs.
After removing 64,597 invalid expressions, 66,360,437 of 2,570,792,967
pairs passed the modular screen. The common-neighbor test retained
196 expressions. Only trials 266 and 582 retained any. In each one,
exact reconstruction, deduplication and individual square checks
left three vertices with two edges. **No trial reached 20 or 21.** In particular,
on each of the 1,070 triples this excludes a septuple whose four
remaining entries each lie in that trial's box. Coverage beyond
those boxes is limited to the specified candidates.

For a separate ranking comparison use
[three probes per policy](#three-probes-per-graph) from the same
initial vertices before interpolation. The formula flag again marks
regular fourths. Trial 1 controls do not enter this table.

| Policy | Edges in 3,210 probes | Trials with at least two hits |
| --- | ---: | ---: |
| Height | 636 | 19 |
| Shuffle | 275 | 28 |
| Regular-first | 248 | 0 |
| Makoto Learn | 229 | 17 |

Height found the most edges and shuffle won on the second measure.
The inputs overlap. This measures edge ranking at the same number of
queries per trial, with shared generation and a separate full search.

### Join across all trials

The [pooled search](src/pooled.mkt) takes all 1,680 original signed
vertices and both signs of every retained input from every new trial.
It can combine values discovered on unrelated triples. The extra
interpolation expressions and unused tangents are outside this join.

Use a single representative per magnitude to store rows of adjacency
bits. The row for a negative vertex follows by reversing the sign of
every neighbor of its positive counterpart. Check one representative
of each unordered pair under simultaneous negation, including the pair
of opposite signs of a single value. Apply the same 16 modular tests,
then exact integer squares for all survivors.

Enumerate every five-clique in ascending index order. Intersect the
neighbor lists after each inclusion, retaining common neighbors even
when they have smaller indices than the current vertex. Every pair
of final common neighbors gives a score of 20 or 21. With one missing
edge the other five entries are unique. For 21 require the final
pair to have the largest two indices. Count a six-clique when its
additional index is larger than all five. Counts of fives and sixes
use signed vertices without identifying simultaneous negations.
For seven-sets choose a single orientation
by requiring the earliest magnitude occurring only once to appear
positively. Such a magnitude exists because the size is odd.

The union contained **29,022 signed values**. Of 210,569,121 pair
representatives, 63,205 passed the modular tests. The signed graph
had 107,868 exact edges, 19,742 five-cliques and 104 six-cliques.
The join found **26 seven-sets scoring 20 and none scoring 21**.
Every 20 matched a published example up to simultaneous negation.
This is a finite search over the stated union. It leaves open the
possibility of a seventh value elsewhere.

### Independent controls and replay

The tests check both signs at z = 0 by separately evaluating Q in
monomial coordinates, reject changed numerators, test a fractional
rescaling with negative anchors, and cover coincident abscissas and
zero Y. A known 20 is recovered by the local search. Removing one
of its four extension vertices from the exact graph prevents that hit.
On both signs of a published seven-set the graph test checks every
adjacency directly and compares the join's counts against enumeration
of all nonempty subsets of the 14 vertices. A separate test exercises
opposite sign indexing across a 64-bit word boundary.

The `set` rows give the 26 trial 1 controls and any new or perfect
result. A pooled discovery would use source and trial zero. Check
the emitted sets with the [standalone tool](#replaying-integer-witnesses).

```sh
"$work/search" --further > "$dir/further.txt"
grep '^set,' "$dir/further.txt" | cut -d, -f4-12 > "$dir/further-claims.csv"
"$dir/tool" --issue < "$dir/further-claims.csv" > "$dir/further.csv"
"$dir/tool" --check < "$dir/further.csv"
cut -d, -f1-9 "$dir/further.csv" | cmp - "$dir/further-claims.csv"
```

The ordinary and sanitizer builds of the separate tool issued
identical evidence and reported `rows=26 perfect=0`. Supplying only
the nine claim fields to `--check` failed with status 1. The replay
checks the emitted seven-sets, without certifying the search bounds.
The ordinary and sanitizer study builds passed all 54 tests with
identical output. An extra argument to `--further` failed with status 2.
The ordinary run on a shared Mac took 208.45 seconds elapsed and
170.05 seconds of user CPU time, peaking at 2.08 GB resident memory.

## Extending the next five-cliques

The [frontier search](src/frontier.mkt) recovers 419 fourth occurrences
outside the previous starting graph from the same bounded trials. These
yield 398 new absolute values. With both signs the starting graph has
2,476 vertices and 9,178 edges. The 1,524 triples involving the first
new magnitudes are counted up to simultaneous negation. Of these, 119
involve at least two new magnitudes.

For each triple enumerate fourths to inclusive reduced height 100,000.
The search found 1,862 occurrences, including 401 outside the current
graph. Use these, the common neighbors and the regular constructions,
then combine the retained inputs across trials. This pool differs from
the previous interpolation pool. It has 14,340 signed vertices, 54,286
edges, 7,968 signed five-cliques and 104 signed six-cliques. The full
[join](src/pooled.mkt) recovered the 26 published near-matches up to
sign and no perfect seven-set. Since all bounded fourths are included,
this also excludes completing any of the 1,524 tested triples by four
entries all at height at most 100,000.

Separately the search tries a regular sixth for each of 3,447
five-cliques touching a new starting magnitude, identifying simultaneous
negations. For the 400 whose entries all have height at most 10¹⁰ it
also tries the lower-degree constructions and directly enumerates
sixths through height 10⁷. None of the regular proposals succeeded
and the bounded searches found no sixth. The tests include two
concealed sixths, an independent sign count and comparison with direct
enumeration. These bounds apply only to the selected families.

| Ranking | Compatible pairs in 4,551 probes | Pools with at least two hits |
| --- | ---: | ---: |
| Height | 1,295 | 19 |
| Shuffle | 1,103 | 183 |
| Regular-first | 754 | 1 |
| Makoto Learn | 584 | 54 |

Use three probes on each of 1,517 eligible pools. The seven smaller
pools do not enter the ranking comparison. The pools overlap. Height
won on edges while shuffle won on finding multiple edges in a pool.

```sh
"$work/search" --frontier > "$dir/frontier.txt"
grep '^set,' "$dir/frontier.txt" | cut -d, -f4-12 > "$dir/frontier-claims.csv"
"$dir/tool" --issue < "$dir/frontier-claims.csv" > "$dir/frontier.csv"
"$dir/tool" --check < "$dir/frontier.csv"
```

The [standalone checker](#replaying-integer-witnesses) reported
`rows=26 perfect=0` with identical integer witnesses in ordinary and
sanitizer builds. A second ordinary build reproduced the complete
frontier report. The witness checks apply to emitted rows only.

## From 401 outside occurrences to a second hit

[The next search](src/cascade.mkt) takes the `next` and `triple` rows
from the [frontier report](#extending-the-next-five-cliques), in that
order within each trial. This supplies 401 occurrences and 1,524
triples. The reader requires reduced nonzero fractions, checks each
triple and its reported outside fourths, and checks the fourths'
height against 100,000. Use the input digest below to bind the rows
to the upstream run. The reader cannot certify omissions or the
labels of the earlier search.

Retain the 375 new absolute values and the magnitudes of the three
anchors in each reported triple. This deliberately drops earlier
vertices absent from these rows. The new graph has 2,202 signed
vertices and 8,834 edges. Up to simultaneous negation there are
1,506 triples containing a new magnitude, 153 of them containing
more than one new signed entry. For each, the complete search through
inclusive reduced height 100,000 gives 2,029 fourth occurrences in
total, 601 outside this starting graph.

Join the retained fourths, common neighbors, regular candidates and
starting vertices across all trials. The resulting graph has 14,026
signed vertices, 56,102 edges, 7,116 five-cliques and 14 six-cliques.
It contains two known 20-pair sets up to sign, and no seven-clique.
Consequently none of these 1,506 triples admits four further entries
**all** of reduced height at most 100,000. The global graph can
also include larger values, but their coverage is incomplete.

### Ranking pairs of fourths

For any two candidates x,y and the three anchors, define the six
coefficients by multiplying the five polynomials d + n·t for reduced
entries n/d. Let sᵢ denote the coefficient of tⁱ. The regular-five
test is

```text
(s₁ − s₅)² = 4s₀(s₀ + s₂ + s₄)  (mod 251).
```

This is the constant term from the [regular-six equation](src/sixths.mkt)
when the sixth entry is zero. Prefer pairs passing this test. The
independent square test checks whether (dₓdᵧ + nₓnᵧ)dₓdᵧ is a square
modulo 251. For the combined ranking, favor a square first and use
the polynomial to break ties. Neither test proves an exact pair.
Only the square test is necessary for a pair in a general septuple.

All eight policies use
three distinct exact pair queries in each of 1,498 eligible pools.
Eight smaller pools were omitted. Initial shuffles are identical.
The full pair labels are computed separately for evaluating the
policies. The polynomial tiers use the shuffle within a tier, or in
the additional comparison use Makoto Learn with four bit lengths
and the sign-agreement feature, restarting on entry into the lower
tier. That comparison was added after the first run on this batch.
The pools overlap and the candidates already include regular
constructions. This comparison measures exact query counts on these
pools. Feature costs and elapsed times are not equalized.

| Ranking | Hits in 4,494 probes | Pools with at least two hits |
| --- | ---: | ---: |
| Makoto Learn | 588 | 53 |
| Shuffle | 1,122 | 190 |
| Height | 1,254 | 6 |
| Regular-first | 755 | 0 |
| Square modulo 251 | 1,840 | 595 |
| Regular five modulo 251 | 3,503 | 1,440 |
| Both | 3,503 | 1,440 |
| Regular five then Learn | 3,437 | 1,417 |

The shuffle won within the polynomial tiers by 23 two-hit pools.
Every eligible pool contains at least two compatible pairs. A second
hit can still involve disjoint pairs. A septuple requires all six
edges among four distinct compatible additions to one triple.

```sh
grep -E '^(next|triple),' "$dir/frontier.txt" > "$dir/cascade-input.csv"
shasum -a 256 "$dir/cascade-input.csv"
"$work/search" --cascade < "$dir/cascade-input.csv" > "$dir/cascade.txt"
grep '^set,' "$dir/cascade.txt" | cut -d, -f4-12 > "$dir/cascade-claims.csv"
"$dir/tool" --issue < "$dir/cascade-claims.csv" > "$dir/cascade.csv"
"$dir/tool" --check < "$dir/cascade.csv"
```

The recorded input SHA-256 is
`b5a6af4bec6e0960ebc8ac3c6858312d576b530bf560604a788b59f684b062f4`.
The [independent checker](#replaying-integer-witnesses) returned
`rows=2 perfect=0` and rejected the claims without integer witnesses.
Ordinary test and search builds used identical source inputs. Controls
check tier ordering, modular necessity, regular fifths and two hits
among four known compatible additions. Truncation, a changed numerator,
an unreduced fraction, a repeated occurrence in one trial and wrong
source or trial IDs were rejected with status 1. An extra command
argument returned 2. A next experiment is to use the 601 outside
occurrences to test whether prioritizing two edges sharing an endpoint
more often leads to a triangle among three of the new additions.

## Testing three compatible additions

The [new study](src/fans.mkt) reads the `beyond` and `trial` lines of
the [cascade](#from-401-outside-occurrences-to-a-second-hit). As before,
it checks each triple, the additional fractions and their pair conditions.
Check the digest below to detect missing or substituted upstream data.
The 601 occurrences outside the previous graph yield 549 magnitudes
absent from the three anchor columns. Retaining both signs of those
magnitudes and the anchors gives 2,602 vertices and 12,202 edges.

### What the search covers

The [triple search](src/cascade.mkt) considers every compatible
three-set containing at least one of the new magnitudes, identifying
simultaneous negations. It finds 2,316 triples, with 3,266 direct
fourth occurrences of height at most 100,000. Of those, 972 lie
outside the input graph. Pool the starting vertices, direct fourths,
common neighbors and regular candidates across all trials. The
[pooled graph](src/pooled.mkt) has 20,298 signed vertices and 86,690 edges.

For **every** five-clique up to simultaneous sign in this pool, try
the regular sixths. The [extension pass](src/frontier.mkt) also tries
regular fifths and fourths from subsets of each five whose entries
have reduced height at most 10¹⁰, and exhausts sixths through reduced
height 10⁷ for each such five. There are 5,257 fives and 826 of
them meet the height test. The regular-sixth proposals yielded
no solution. The smaller-box searches returned 17 sixth occurrences
from 15 fives, all also found by the subset formulas. Five magnitudes
were absent from this particular pool. Include them once, without
repeating the five-clique extensions on the enlarged graph.

Scan the resulting graph for seven-cliques and seven-sets with one
missing edge. The scan counts six-cliques by common neighbors of
fives. An additional traversal independently counts every **signed**
six-clique in increasing vertex order. For each of these sixes,
test all seventh entries of reduced height at most 10⁹ using the
[prime-power search](src/powers.mkt), and compare its subset through
10⁷ with the [prime-only enumeration](src/projective.mkt). Those
enumerations share exact pair arithmetic and the final traversal of
a strip of rational points.

The enlarged graph has 20,308 signed vertices, 86,786 edges, 10,564
signed five-cliques and 14 signed six-cliques. The six-cliques are
the two orientations of seven subsets of earlier reference rows
21, 22, 24, 26 and 27. There are two known 20-pair seven-sets up
to sign and no seven-clique. No seventh of height at most 10⁹ was
found for any of these six-cliques. Since every directly enumerated
fourth is present, this also rules out completing any of the 2,316
starting triples with four additions **all** of reduced height at
most 100,000. The exclusion says nothing about arbitrary heights.

### Comparing rankings

Each query chooses three proposed additions to the same anchor triple
and counts the exact compatible pairs among them. Two such pairs
necessarily share a vertex. Three give a six-clique with the anchors.
Call a query with **at least** two pairs a wedge, so triangles count
as wedges too. Each method tries three distinct queries per eligible
pool from a common shuffle with initial seed 42. The accounting charges
all three pair checks each time, even for repeated edges. In the
implementation an exhaustive matrix supplies the labels. The
rankings receive only their selected outcomes. Feature calculations
are extra work, and no wall-time comparison is implied.

Height orders triples by sum of reduced heights. Regularity ranks by
the number of pairs passing the [regular-five test](#ranking-pairs-of-fourths)
modulo 251. Combined ranks first by number passing the square test at
251, then by regularity, with shuffle breaking ties. Guided uses
Makoto Learn inside each combined tier with sorted bit lengths of the
three heights and the number of negative values, restarting at the next
tier. Its loss is three minus the edge count.

With four or more additions, 2,294 pools were eligible, and 22
smaller pools were excluded. The 72,585 possible queries contained
1,759 wedges in 1,056 pools. None contained a triangle.
The trials can overlap, and the candidates include regular values.
These results describe the three-query budget on these inputs.

| Method | Exact edge hits | Wedges | Pools with a wedge | Triangles | Pools with a triangle |
| --- | ---: | ---: | ---: | ---: | ---: |
| Shuffle | 5,466 | 102 | 100 | 0 | 0 |
| Height | 5,757 | 99 | 91 | 0 | 0 |
| Regular | 8,080 | 1,254 | 942 | 0 | 0 |
| Combined | 7,544 | 817 | 678 | 0 | 0 |
| Guided | 7,520 | 803 | 667 | 0 | 0 |

The regular ranking found wedges in the most pools. With zero
triangles in the eligible inputs, these counts cannot distinguish
the methods on recovering actual six-cliques. The larger cross-trial
graph above supplies a different search space. One next test is
to extend each wedge separately. Search for a new fourth that meets
the anchors, the center and at least one leaf beyond the current pool.

### Replay

```sh
grep -E '^(beyond|trial),' "$dir/cascade.txt" > "$dir/fans-input.csv"
shasum -a 256 "$dir/fans-input.csv"
"$work/search" --fans < "$dir/fans-input.csv" > "$dir/fans.txt"
grep '^set,' "$dir/fans.txt" | cut -d, -f4-12 > "$dir/fans-claims.csv"
if test -s "$dir/fans-claims.csv"; then
    "$dir/tool" --issue < "$dir/fans-claims.csv" > "$dir/fans.csv"
    "$dir/tool" --check < "$dir/fans.csv"
fi
```

The input SHA-256 is
`f42d4c144770ee7fec5bd05286d36076171cc0c424036f5a3c264d459560530c`.
The [integer witness checker](#replaying-integer-witnesses) returned
`rows=2 perfect=0` and rejected the claims without witnesses. Positive
controls include a withheld pair of incompatible sixths and a pool
containing two triangles and two open wedges. Truncation, a changed
numerator, a repeated occurrence, an unreduced value, a wrong trial
and a wrong row type all returned 1 with no output on stdout. An extra
argument returned 2. The ordinary and test builds had identical framed
source.

## Closing open paths and testing 934 additional sextuples

The [wedge study](src/wedges.mkt) found 934 sextuples outside its
comparison set. For each sextuple the direct search excluded seventh
entries of reduced height at most 10¹⁰. This leaves larger entries
open. All 934 came from a published family, so the count measures
coverage relative to the earlier searches and says nothing about
priority.

### Searching the original paths

Rebuild the signed input graph of [the fan study](#testing-three-compatible-additions).
Match the ordered triples of that graph to the saved fan rows. Check
the 972 reported outside occurrences against all three anchors,
their absence from the graph, reduced height at most 100,000 and
the recorded direct, common and total pool sizes. Combine each
trial's saved outside values with its common neighbors in graph order
and apply the same regular completion rules up to the 15-input cap.
This uses saved rows for the direct search. The digest below binds
the input to the recorded run. The parser alone cannot establish
completeness or rule out every substitution.

For a triple a,b,c and an open path with center d and leaves x,y
in its pool, the four anchors a,b,c,d form a clique. Both leaves fit
all four but fail against each other. Enumerating by center and
unordered pair of leaves gives 1,759 paths. Test the following
proposals in order, skipping zero, existing entries, poles and
duplicates within each path.

1. Apply the regular fifth equation to the four anchors and the
   regular fourth equation to each three-subset.
2. Put F(t) equal to the product of 1+at over the four anchors.
   Interpolate a quadratic Q through the square-root ordinates at
   x, y and zero. Try all four relative signs. Take the remaining
   root of Q²−F by [Vieta's formula](src/triangles.mkt) when this
   polynomial has degree four.
3. Repeat the interpolation for each three-subset, using zero
   and then the omitted anchor as the third abscissa.

Test each candidate against all four anchors individually. For each
successful fifth test the edges to the two leaves and to all other
successful fifths. The distinctness and counts here are per path,
so the same values can recur across paths.

| Source | Proposals | Additional fifths |
| --- | ---: | ---: |
| Regular equations | 13,617 | 190 |
| Four-anchor interpolation | 5,439 | 0 |
| Three-anchor interpolation | 49,266 | 0 |

None of 380 new pairs closed a six-clique. Each ranking queried three
distinct proposals per path after a shared shuffle with initial seed
42. A query observes how many of four anchors fit. Makoto Learn uses
the two bit lengths, sign and proposal source, with loss equal to the
number of failed edges. The last policy ranks by the three sources in
table order, then by height. All ties use the shared shuffle.
The oracle labels are precomputed for the exhaustive search and
revealed only on selection. This compares query budgets, with no
wall-time claim.

| Ranking | Fifth hits in 5,277 queries |
| --- | ---: |
| Makoto Learn | 47 |
| Shuffle | 12 |
| Height | 83 |
| Source then height | 85 |

### Using root ratios as parameters

For each outside occurrence x on a,b,c take the three nonnegative
rational roots of 1+ax, 1+bx and 1+cx. Form each ratio of distinct
nonzero roots with the larger on top and keep the lowest reduced
height, in anchor-pair order on a tie. Use that ratio as the parameter
of the [Piezas construction](#domain-and-checks), evaluating the
homogeneous polynomials with arbitrary-precision integers. This
choice samples the family. It does not require the generated sextuple
to retain any of the four inputs.

All 972 proposals yielded six distinct nonzero entries with 15 valid
pairs. Identify sextuples up to permutation and simultaneous negation,
comparing the actual reduced fractions. Of 949 distinct results, 15
occurred in the comparison set. That set has 2,857 distinct sextuples
from the 14 signed fan results, 2,209 [quartic](#a-two-parameter-search-for-multiple-sixths)
results reconstructed from the local-powers report and 698 earlier
[family rows](src/additional.mkt). The `new` records give the index
of the outside occurrence in file order, the parameter, and all six
entries. The path index is zero for this route.

For each of the 934 additional sextuples, the [prime-power search](src/powers.mkt)
tested the complete reduced height box through 10¹⁰. It visited
1,582,696 classes and 804,284 nonzero probes with no primitive
survivor. For result numbers 1, 51, 101 and so on through 901,
the [prime-only search](src/projective.mkt) agreed on the overlapping
box through 10⁷. Both share the projective strip traversal.
The separate regular fourth, fifth and sixth equations on all
applicable subsets produced 51,370 seventh proposals. Their pair
scores were 15 for 9,340 proposals, 18 for 26,152 and 19 for
15,878. None reached 20 or 21.

### Replay and independent square checks

Use the study binary from [Reproduce](#reproduce). Set `dir` to a
private output directory containing the cascade, fans and local-powers
reports. Run from the repository root.

```sh
set -eu
umask 077
{
    grep -E '^(beyond|trial),' "$dir/cascade.txt"
    grep -E '^(beyond|trial),' "$dir/fans.txt"
    grep '^six,' "$dir/fans.txt"
    grep '^row,' "$dir/local-powers.txt" | cut -d, -f1-5
} > "$dir/wedges-input.csv"
shasum -a 256 "$dir/wedges-input.csv"
"$work/search" --wedges < "$dir/wedges-input.csv" > "$dir/wedges.txt"
grep '^new,' "$dir/wedges.txt" | cut -d, -f6-11 | sed 's/^/+,/' > "$dir/sixes.csv"
src=examples/learn-diophantine/validation/check-six.mkt
sh toolchain/maintainer/reference-input.sh "$src" "$dir/six-src" -- > "$dir/six.frame"
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$dir/six.frame" > "$dir/six.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$dir/six.c" -o "$dir/six-tests"
"$dir/six-tests"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$dir/six.c" -o "$dir/six-check"
"$dir/six-check" < "$dir/sixes.csv" > "$dir/roots.csv"
tail -1 "$dir/roots.csv"
shasum -a 256 "$dir/wedges.txt" "$dir/roots.csv"
```

The recorded input SHA-256 is
`2e1bcb737541b754379cb2ef5e3504dc692d04b308e3fd880d6f08dd1460a3ec`.
The study report SHA-256 is
`58b7f2ca3ab38a578487783201804dc4f5517f6d7afaf8d021fc4b8945478fee`.
The [six-column checker](validation/check-six.mkt) reuses the parser,
base-four root extraction, integer bounds and arithmetic controls of
[the standalone pair checker](pair-check/main.mkt), with a separate
reader enforcing six distinct nonzero reduced rationals. It imports
no search code. The leading plus marker permits strict detection of
end of input between rows. For each row it outputs the exact integer
roots of (a+b)b, with a the product of numerators and b the product
of denominators. Pair order is (2,1), (3,1), (3,2) and so on up to
(6,5). Require successful exit and a final `sixes=934`. The 14,010
roots and final count have SHA-256
`1514f85f52591cf011c8dce2173bec879035be387560ea3a792a989fe2d63519`.
Increasing the first numerator by one was rejected. The study tests
also check the root ratio for 1,3,8,120 against the small-integer
formula, reject a repeated member, and recover a withheld member
of an earlier 20-pair control.

## Trying the two remaining root ratios

The [ratio study](src/ratios.mkt) revisits each of the 972 outside
occurrences using the same ordered triple a,b,c and fourth x. Take
the nonnegative square roots of 1+ax, 1+bx and 1+cx. For each
of the root pairs ab, ac, bc, divide the larger by the smaller,
recording a pole or equality as undefined. Keep the pair positions
even if two ratios agree. Reconstruct the first minimum-height
ratio in that order and compare it with the original selection.
For example, with 1,3,8 and fourth 120 the roots are 11,19,31.
The earlier selection was 19/11. This run tries 31/11 and 31/19.

Before testing any remaining pair, build a single index with all
2,857 older sextuples and the 934 additional sextuples from the
[first ratio study](#using-root-ratios-as-parameters). The entries
are reduced fractions. Index collisions are resolved by comparing
the complete six-element sets under both global signs. The same
comparison also removes repeats among the remaining ratios. This
measures coverage relative to those local searches. The Piezas
family is published and these searches do not establish priority.

All 1,944 remaining root pairs were defined and produced valid
sextuples. They represented 1,900 distinct sets, 29 already in
the comparison index. That leaves **1,871 additional sextuples**.
The first occurrences came from ab in 674 cases, ac in 732 and
bc in 465. The index now holds 5,662 distinct sextuples.

For each additional sextuple, check all 15 pairs independently
of the formula. Then use the same [extension search](src/wedges.mkt)
through reduced height 10¹⁰, repeating the overlapping range through
10⁷ with the prime-only method for result numbers 1, 51, 101 and so
on. The prime-only method shares exact arithmetic and strip traversal
with the prime-power method.

The bounded search visited 3,717,739 classes and made 1,695,427
nonzero probes with no primitive survivor. The 38 overlapping checks
also found no seventh entry. Across all three ratios this excludes
seventh entries through height 10¹⁰ for 2,805 additional sextuples.
That statement covers only these 934 and 1,871 sets and does not
extend to all members of the Piezas family.

### Ranking prospective seventh entries

On every additional sextuple, apply the regular equations on all
five-, four- and three-subsets, retaining every distinct nonzero
proposal outside the sextuple. Attribute a proposal to the largest
subset size that generated it. Each policy chooses three distinct
proposals from the same shuffle, using initial seed 42. A query
reveals the number of new compatible edges out of six. The exhaustive
search supplies the labels separately. Feature work is uncharged.

Makoto Learn receives the bit lengths of the numerator and denominator,
the sign, the generating subset size and a count of passed square
tests modulo 251. Its loss is the number of missing edges. For an
anchor n/d and proposal r/s the modular test accepts when
(ds+nr)ds is a square modulo 251, including zero. This condition
is necessary but can overestimate the score. The other policies are
shuffle, lowest height, largest generating subset and most modular
passes. Break ties on the last two by lower height, then all remaining
ties by shuffle. A score of 19 still misses two pairs.

The exhaustive run tested 102,905 regular seventh proposals. Of
these, 18,710 scored 15, 52,388 scored 18 and 31,807 scored 19.
None scored 20 or 21. On the shared budget of 5,613 queries,
height recovered the most 19-pair results. The widest-subset
policy selected only proposals with zero new edges. A root of
the regular sixth equation still has to pass the individual
square tests.

| Policy | Compatible new edges | Queries scoring 19 |
| --- | ---: | ---: |
| Makoto Learn | 11,864 | 1,472 |
| Shuffle | 15,649 | 1,762 |
| Height | 19,614 | 2,775 |
| Widest subset | 0 | 0 |
| Square modulo 251 | 18,412 | 2,701 |

### Reproducing the remaining-ratio search

Use the same `wedges-input.csv` and study binary as in
[the preceding replay](#replay-and-independent-square-checks).
In each `new` record the third field identifies the pair as
1 for ab, 2 for ac or 3 for bc. The fourth field numbers the
outside occurrence from one in file order. Fields six through
eleven give the sextuple in Piezas formula order.

```sh
set -eu
"$work/search" --ratios < "$dir/wedges-input.csv" > "$dir/ratios.txt"
grep '^new,' "$dir/ratios.txt" | cut -d, -f6-11 | sed 's/^/+,/' > "$dir/ratio-sixes.csv"
"$dir/six-check" < "$dir/ratio-sixes.csv" > "$dir/ratio-roots.csv"
tail -1 "$dir/ratio-roots.csv"
shasum -a 256 "$dir/ratios.txt" "$dir/ratio-roots.csv"
```

The report SHA-256 is
`b85b350ca2fa91838ab9a1518b649ee76387c276e5d4d239f85300b757c03871`.
The standalone integer checker recovered all 28,065 square roots in
both ordinary and sanitized runs. The output SHA-256 is
`8d09d3e4345ca9443c331870cb1bc51817af8df72a5383b03339b6736c688c87`.
Require a successful checker exit and final `sixes=1871`. A separate
comparison of the reconstructed 934 sextuples with the six fraction
columns from the earlier report matched byte for byte in the
original order. Tests cover a zero root, a tied minimum, a reversed
and negated sextuple, two distinct sixths and a known 20-pair example.
Truncation, a changed numerator, an unreduced value, a repeated
occurrence and corrupted fan or quartic sextuples all returned
status 1 with no output on stdout. An extra argument returned 2.

## Exchanging members of 19-pair sets

The [exchange study](src/exchange.mkt) starts from the 934 and
1,871 additional Piezas sextuples above. Read their parameter rows
in that order and reconstruct all 2,805 sextuples. Check nonzero
distinct entries, all 15 pairs and uniqueness up to permutation
and global sign. Take the 32 smallest reduced parameter heights
with input order breaking ties. This favors small rational parameters
and is a sample of the published family. The input digest binds the
parameters and labels to the earlier reports.

### Which single replacements can work

Let S be a valid sextuple and c a proposed seventh entry giving
19 pairs. Then c meets exactly four members A of S. Write u,v for
the other two. Both failed pairs are incident to c.

* Removing a member of A leaves two failed pairs, so the best possible
  score after a replacement is still 19.
* Removing u or v leaves one failed pair. To reach 20 the replacement
  must meet all six retained entries, including five originals.
* Replacing c instead reaches 20 or better whenever the new value
  meets at least five originals. A perfect score requires replacing
  c and meeting all six.

Thus, for any new value outside the original seven, a single move can
reach at least 20 **if and only if** it meets at least five members of
S. Searching all six five-subsets of S suffices for every such c. Use
[the prime-power method](src/powers.mkt) to exhaust those extensions
through inclusive reduced height 10⁸. Record recovery of the deleted
member separately and require it whenever it lies inside the box.

### Linking proposals

For each S generate the original regular fourth, fifth and sixth
proposals on every applicable subset. Keep every 19-pair c as a
starting point. Apply the regular equations again to every applicable
subset of A together with c. For extra candidates, interpolate the
product of the four linear factors for A at the triples (c,u,v),
(c,u,0) and (c,v,0). For each three-subset of A, interpolate the
corresponding cubic product at (c,u,v). Try all four relative signs
in each case, using the [remaining root](src/triangles.mkt) when
defined. Check each edge explicitly. Exclude zero, the original
entries and proposals, and repeats within the current branch.
Branches can overlap.

For each S form one graph containing S and all original, direct
and new proposals meeting at least three originals. For every triple
of S search the common neighbors of the triple. An adjacent pair
with two more common neighbors gives a seven-set with at least 20
pairs. The last edge distinguishes 20 from 21. This test finds every
such set in the graph that retains at least four originals. Indeed
at most one original can be incident to the sole missing edge, so
three fully compatible originals remain. A four-clique missing at
most one edge always has an edge between two vertices adjacent
to both others. With just three originals the search requires
all three to meet every other member. It misses sets using fewer
originals. Deduplicate seven-sets within each graph under permutation
and simultaneous negation.

### Exchange results

The selected parameters ran from 25/16 through 69/38 in height
order. Each original six produced 55 proposals, 17 scoring 19.
Across **544 starting cases**, the bounded searches on 192
five-subsets visited 302,416 classes and 185,376 nonzero probes
with no primitive survivors. Subject to the direct search, this
excludes a single replacement reaching 20 or 21 with reduced
height at most 10⁸. The other six entries need no extra height
restriction. The bound applies only to the selected starting cases.

| New proposal source | Occurrences |
| --- | ---: |
| Regular sixth | 544 |
| Regular fifth | 2,176 |
| Regular fourth | 6,528 |
| Four-anchor interpolation | 4,096 |
| Three-anchor interpolation | 6,272 |

Of 19,616 new proposal occurrences, 4,640 met none of S, 6,528 met
two and 8,448 met three. None met four or more originals. The
32 local graphs each had 199 vertices and 683 edges. The graph
check found no 20- or 21-pair set. Its 1,920 triangle visits came
entirely from the original sextuples. For each six, choosing any
of its 20 triples leaves a triangle of common neighbors, counted
once for each of the triangle's three edges.

### Equal-query checks

For each starting case and each choice of u or v to remove, the six
retained entries already have 14 compatible pairs. A query scores one
of the new proposals on its six remaining edges. Run the same five
[ranking methods](#ranking-prospective-seventh-entries) with fresh
initial seed 42 and three distinct proposals per method per pool.
Width means the number of generating anchors. Assign the first source
in the preceding table when methods overlap. Each policy saw only
its queried scores. Features and the exhaustive label calculation
are outside the query budget.

| Policy | Compatible new edges | Queries scoring at least 18 |
| --- | ---: | ---: |
| Makoto Learn | 5,752 | 301 |
| Shuffle | 7,885 | 391 |
| Height | 8,616 | 0 |
| Width | 8 | 2 |
| Square modulo 251 | 8,071 | 163 |

Across 3,264 queries per policy in 1,088 pools, shuffle recovered
the most 18-pair cases. No policy reached 19 in this comparison.
The two deletion directions share proposals, so these counts describe
the fixed inputs and do not measure generalization.

### Joining all signs across starting sets

The [second run](exchange/union.patch) pools all original sextuples,
their regular proposals and all 19,616 additional occurrences without
a minimum edge requirement. It skips the direct pass, which supplied
no candidate. Deduplicate by exact reduced magnitude and include both
signs. This removes the local search's restrictions on retained
originals, at the cost of a larger graph.

The [signed graph search](src/pooled.mkt) visited 318,836,736 pair
orbits, of which 56,612 passed the modular screen. The resulting
graph had 35,712 signed vertices, 82,880 edges, 6,080 five-cliques
and 64 six-cliques. No five-clique had two distinct common neighbors.
Consequently **no seven-set in this pool scored 20 or 21**, even
allowing any number of exchanges and mixing different starting sets.
Larger parameter samples and candidates beyond this pool remain open.

### Reproducing the exchange study

Use the [same build](#reproduce) with `dir` pointing to a private
directory containing the earlier wedge and ratio reports. Each
`case` row gives selection rank, one-based index in the combined
input, the parameter and the graph counts. A `set` row can be sent
to [the separate integer checker](#replaying-integer-witnesses) by
taking columns 4 through 12.

```sh
set -eu
umask 077
{
    grep '^new,' "$dir/wedges.txt"
    grep '^new,' "$dir/ratios.txt"
} | cut -d, -f2-5 > "$dir/exchange-input.csv"
shasum -a 256 "$dir/exchange-input.csv"
"$work/search" --exchange < "$dir/exchange-input.csv" > "$dir/exchange.txt"
shasum -a 256 "$dir/exchange.txt"
```

The recorded input SHA-256 is
`eb7fdffbfb8fafbb8717013b2312e8514d596490463add104336d9451fc1ec4f`.
On reference row 24 the graph check recovered exactly one 20-pair
seven-set and none after deletion of its final member. The five-subset
search restored that member at height 2,000,000 and rejected a changed
numerator. A separate test checks the two failed pairs, candidate
exclusions and edge labels against the reduced-fraction audit. Missing
or extra rows, a repeated sextuple, an invalid family member, an
unreduced parameter and incorrect pair or row IDs returned status 1
without output on stdout. An extra command argument returned 2.

The ordinary report SHA-256 is
`4b9c76bccbcc6bb2b6f77e8ff34d228a945bbaac10d2d2d8b070d7bc7b5cf041`.
The ordinary and sanitized study tests agreed byte for byte. The
two full searches used ordinary builds.

To repeat the unrestricted signed join, apply the alternate Makoto
source to a temporary copy. The following commands use the checkout's
`toolchain` directory or the earlier `selfhost` layout of the pinned
bundle. Use the same input and seed in both builds.

```sh
set -eu
umask 077
tools=toolchain
if test ! -d "$tools"; then tools=selfhost; fi
export MAKOTO_SEED="${MAKOTO_SEED:-$PWD/target/$tools/makoto-seed}"
tmp=$(mktemp -d)
mkdir "$tmp/examples"
cp -R "$tools" std "$tmp/"
cp -R examples/learn-prizes examples/learn-diophantine "$tmp/examples/"
(cd "$tmp" && patch -p0 < examples/learn-diophantine/exchange/union.patch)
sh "$tmp/examples/learn-prizes/build.sh" diophantine "$tmp/union"
"$tmp/union" --exchange < "$dir/exchange-input.csv" > "$dir/union.txt"
cmp examples/learn-diophantine/exchange/union.txt "$dir/union.txt"
```

The [union report](exchange/union.txt) SHA-256 is
`56b97d37d653ad512187ecb76c02544921f44596376c9f88a4142e83bdfba3c3`.
One next test is to prioritize starting sextuples whose proposal
graphs differ from the repeated 199-vertex, 683-edge pattern,
then compare the resulting five-clique neighborhoods.

## A signed graph on the complete local catalog

The [catalog study](src/catalog.mkt) joins all 5,662 stored sextuples,
including the 2,805 additions from root ratios. The earlier
[exchange pool](#joining-all-signs-across-starting-sets) used proposals
from 32 starting cases. This study takes every catalog member and
its negative without adding the proposal families. The two studies use different candidate sets.

Reconstruct the earlier 2,857 rows from the fourteen signed records
of the five-clique search, 2,209 quartic records and 698 earlier
examples, suppressing duplicate six-sets under permutation and
simultaneous negation. Reconstruct the next two groups from the same
[parameters](#exchanging-members-of-19-pair-sets) as the exchange
study. Insert positive magnitudes in encounter order. Use an index
on the sum of absolute numerator and denominator modulo 65,537.
Check every equality in full, including collisions. The signed graph
contains two vertices per magnitude. Build its edges once, then use
induced subgraphs ending at the four successive boundaries. No
value appearing only in a later group can participate in an earlier
scan. The controls deliberately overlap the earlier inputs.

For the [pooled graph](src/pooled.mkt), an edge at x,y means
1+xy is a rational square. Screen the integer product test modulo
16 primes. Every surviving pair gets the exact integer square test.
Simultaneous negation lets one test represent both sign orientations.
The 70,000-vertex limit and the sentinel in the sign convention
cover even the undeduplicated bound 2(5,662·6+27·7) = 68,322.

### Counting all candidates with at least 20 pairs

A seven-set with one failed pair leaves a unique five-clique after
deleting the failed endpoints. Both endpoints are common neighbors.
For a seven-clique, require the two extra vertices to have greater
indices than the five. A seven-set always contains an unpaired
magnitude, so count just the orientation where the least unpaired
magnitude has positive sign. The five- and six-clique columns
include both signs. The 20 column identifies simultaneous negations.

| Input through | Signed vertices | Fives | Sixes | 20 | 21 |
|---|---:|---:|---:|---:|---:|
| Earlier 2,857 | 34,242 | 34,280 | 5,714 | 3 | 0 |
| First 934 additions | 45,450 | 45,488 | 7,582 | 3 | 0 |
| Remaining 1,871 additions | 67,902 | 67,940 | 11,324 | 3 | 0 |
| All 27 reference rows included | 68,190 | 68,420 | 11,412 | 27 | 0 |

On the final graph the search visited 1,162,469,025 pair orbits,
retained 129,609 through the modular filters and found 175,214
signed edges. All 27 sets with score 20 matched the published
references. Their presence in the last row is a positive control.
The three earlier matches also occur among those references.

The [catalog replay](CATALOG.md) compares the descending traversal,
checks every reported set with integer witnesses and extends the
height bound for the only five without a sixth in the full pool
to 10¹². No sixth appeared within that bound.

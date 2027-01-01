# Makoto Learn for the Elf Calculator

This private, offline experiment searches for short arithmetic programs for
[Kaggle Santa 2026](https://www.kaggle.com/competitions/santa-2026).
The [puzzle description and worked example](https://www.kaggle.com/competitions/santa-2026/data)
and [evaluation format](https://www.kaggle.com/competitions/santa-2026/overview/evaluation)
supply the rules implemented here. The [fixtures](src/trials.mkt) use
deterministic formulas and fixed seeds. No scored or practice data was
used. These local counts establish no leaderboard position or prize eligibility.
On ten fresh synthetic puzzles with 44–80 large targets each, the optional
[basis solver](#shared-bases-and-target-order) used **5,230 instructions**
against **6,180** for indexed. Two structured grids accounted for 787 of
the 950 saved instructions. The five independent rows saved 88.
The [target tree search](#linking-independent-targets) further cut
the five independent rows from 3,338 to 3,288. On eight new independent
rows it used **5,789 instructions** against **5,880** for basis, with
a longer search.
The [adaptive register bank](#adaptive-register-bank) reduced the same
eight rows to **5,550** and improved all ten additional held-out rows
from **4,945** to **4,737** at equal setting counts.
On 14 further synthetic puzzles, [routing by target structure](#routing-by-target-structure)
reduced the bank total from **4,769** to **4,205**. One repeated-product
row accounted for 317 of the 564 saved instructions. All three independent
rows tied.
On eight new independent rows, [sharing intermediate values](#sharing-intermediate-values)
cut the route total from 3,995 to 3,963. Including four noisy and mixed
rows, the new total was **6,048** against **6,111** for route.
On ten further puzzles with 941 targets, [releasing factors after their
last use](#releasing-factors-after-their-last-use) reduced the fuse total
from **8,231** to **7,263**. Both independent rows tied. All savings
came from puzzles with deliberately planted structure.
The [blend solver](#checking-register-pressure-after-each-rewrite)
recovered the two older losses and reduced the weave total to **7,216**.
On twelve new synthetic puzzles it saved nine instructions, five on
independent draws. Timing varied and one short-budget comparison regressed.
On twelve more synthetic puzzles, [starting with the final eight
settings](#starting-with-the-final-eight-settings) matched all twelve
Blend scores in about half the search time. Sprint saved another five
instructions overall and was slower than the eight-setting control.
The [Splice study](#choosing-which-intermediate-to-share) saved another
27 instructions on Sprint's twelve puzzles and 23 on twelve fresh ones.
These are small gains on final length. The comparison below also
charges the extra search time.
[Relay](#scheduling-nested-calculations) saved another 31 instructions
on twelve fresh puzzles against the shorter verified Sprint or Splice
answer per row. Its initial run took about 16% longer than that baseline.
[Scatter](#sharing-products-with-different-offsets) cut a further twelve
synthetic puzzles from **7,919** instructions with Relay to **7,286**.
The noisy product grid accounted for 411 of the 633 saved instructions.

[Stride](#reusing-a-repeated-step) saved 367 instructions relative to Mix on a
held-out set of twenty synthetic puzzles enriched for additive sequences.
On 56 new synthetic puzzles, [Scout](#choosing-a-graph-before-generating-programs)
matched the shorter of Orbit and Finish on every puzzle. All 14 instructions
saved over Orbit came from one puzzle.

## Reproduce

From the repository root with a [bootstrapped seed](../../toolchain/README.md),
run the following commands.

```sh
umask 077
work=$(mktemp -d)
# Set this if using the separately built prize-study seed.
# export MAKOTO_SEED="$PWD/target/learn-prizes/makoto-seed"
sh examples/learn-prizes/build.sh elf-calculator "$work/elf"
sh examples/learn-prizes/build.sh elf-calculator "$work/tests" tests
"$work/tests"
"$work/elf"
"$work/elf" --compare
"$work/elf" --windows
"$work/elf" --joint
"$work/elf" --reuse
"$work/elf" --portfolio
"$work/elf" --basis
"$work/elf" --links
"$work/elf" --bank
"$work/elf" --route
"$work/elf" --fuse
"$work/elf" --weave
"$work/elf" --blend
"$work/elf" --sprint
"$work/elf" --splice
"$work/elf" --relay
"$work/elf" --scatter
```

## Equal-budget study

Running the program without arguments uses the original four cases and
seed 20261230.
The study counts instructions after independent replay. Lower is better.
The first probe is a binary construction with direct arithmetic shortcuts
and pruning. Both searches start with that probe, stop at the number of
initially missing targets, and otherwise try 16 of 60 settings. The control
shuffles the remaining settings without replacement using the fixed seed.

| Puzzle | Lower bound | Binary | Shuffled | Learn |
| --- | ---: | ---: | ---: | ---: |
| Worked example | 4 | 4 | 4 | 4 |
| Independent values | 24 | 1,500 | 297 | 297 |
| Shared offset | 24 | 181 | 51 | 52 |
| Common factor | 24 | 1,554 | 48 | 53 |
| Total | 76 | 3,239 | 400 | 406 |

The shuffled control beat Learn by six instructions on these four cases.
Only the worked example reaches its lower bound. Tests exercise register
eviction, overflow, a generated 1,000-row batch and two synthetic 200-row
practice batches. They cover reordered answers, incorrect metadata, duplicate
or missing IDs, malformed headers and corrupted programs. Set `SANITIZE=1`
before either build to enable the address and undefined behavior sanitizers.

## Previous file solver comparison

`--compare` measures the previous 60 settings and the extended search on
the same targets. The first four rows reuse the study inputs. Six additional
synthetic cases each have 18 targets, different starting values, and a
limit equal to their largest target. They were fixed before the new search
was run. The arithmetic column adds cached corrections and squaring. The
extended column also tries shared factors and offsets. Each column retains
the shortest program verified so far.

| Puzzle | Original 60 | Arithmetic | Extended | Extended probes |
| --- | ---: | ---: | ---: | ---: |
| Worked example | 4 | 4 | 4 | 1 |
| Independent values | 296 | 288 | 288 | 80 |
| Shared offset | 51 | 51 | 51 | 80 |
| Common factor | 48 | 47 | 47 | 100 |
| Wide random values | 309 | 297 | 297 | 80 |
| Sparse multiples | 71 | 64 | 61 | 100 |
| Constant stride | 53 | 52 | 52 | 120 |
| Alternating gaps | 54 | 52 | 51 | 120 |
| Squares | 230 | 130 | 130 | 80 |
| Mixed groups | 116 | 109 | 104 | 120 |
| Total | 1,232 | 1,094 | 1,085 | 881 |

The extended solver used 147 fewer instructions. The squares row supplied
100 of those savings. Shared constants saved nine more instructions than
the arithmetic pass alone, across three rows. This comparison spends
additional probes and measures final program length. It provides no
evidence of faster search or better ranking by Learn.

## Dictionary search on irregular targets

`--windows` evaluates the previous dictionary solver and an equal-probe control
against the previous portfolio from `--compare`. Both start with that
portfolio's best program. Unless the lower bound was already reached, each
arm tries eight new programs with digit counts 17, 21, 25 and 29 in both
target orders. The control applies the existing cached corrections and
squaring policy at those new radices. The other arm uses the dictionary
and bounded search below. Every completed program is replayed. Equal probe
counts do not imply equal execution times.

On the original ten rows the totals were **1,085** for the previous solver,
**1,082** for the control and **998** for the dictionary. The two changes
were the independent row (288 to 248) and the wide row (297 to 250).
The other eight scores were unchanged.

The [held-out inputs](src/irregular.mkt) were fixed before developing the
dictionary. Each row starts with 2, 3, 5, 7, 11 and 13. Targets are sorted
individual draws from Learn's seeded generator, reduced modulo the bound
and increased by one. The largest draw after this conversion is the
register limit. The first four rows have 13 targets and the last four
have 27.

| Seed | Draw bound | Previous | Control | Dictionary |
| ---: | ---: | ---: | ---: | ---: |
| 940019 | 10⁹ | 102 | 99 | 101 |
| 291701 | 10¹² | 145 | 145 | 137 |
| 5310191 | 10¹⁵ | 181 | 180 | 158 |
| 942877 | 10¹⁸ | 217 | 217 | 188 |
| 836311 | 10⁹ | 197 | 197 | 187 |
| 718033 | 10¹² | 272 | 272 | 242 |
| 462013 | 10¹⁵ | 352 | 352 | 296 |
| 910109 | 10¹⁸ | 434 | 434 | 352 |
| **Total** | | **1,900** | **1,896** | **1,661** |

The dictionary saved 239 instructions on those eight cases. The control
won the first row by two instructions. This small sample measures the
combined dictionary and search change on synthetic inputs.

## Joint arithmetic and dictionary search

`--joint` measures two extensions of the same dictionary incumbent. Both
try eight programs per unsolved row, with bases 18, 22, 26 and 30 in both
target orders. The worked example already meets its lower bound. The
control uses the original dictionary at those bases. The joint search
combines the following changes in [chain.mkt](src/chain.mkt).

- Construct a bank of odd multipliers just below the squared base by
  subtracting small digits from a shared anchor. If the square exceeds
  the limit, fall back to the original products.
- Keep up to two common factors or offsets in registers. Compare each
  target's direct expansion with a nearby square plus or minus a known
  digit and, when the gap is at most one eighth of the target, a difference
  from the previous target. Reserve that operand until its last read.
- Reconstruct the register bank backwards through dictionary setup.
  Replace a required write when a single operation using already live
  values or starting inputs gives the same result. Prune unused writes.

Every completed program passes independent arithmetic replay. Each extra
arm's winner also survives CSV and JSON serialization, byte comparison
after decoding and another replay. The first two groups informed development.
The eight [fresh fixtures](src/combinations.mkt) were set aside before
tuning and evaluated after freezing the search. They vary the initial bank
from one to 48 registers and the target count from nine to 35.

| Group or fresh case | Dictionary | Control | Joint |
| --- | ---: | ---: | ---: |
| Original ten | 998 | 992 | 962 |
| Earlier eight irregular rows | 1,661 | 1,653 | 1,593 |
| Fresh 0, nine independent draws | 71 | 71 | 71 |
| Fresh 1, 21 independent draws | 198 | 198 | 195 |
| Fresh 2, 35 independent draws | 390 | 390 | 374 |
| Fresh 3, full starting bank | 340 | 340 | 336 |
| Fresh 4, six clusters | 174 | 174 | 166 |
| Fresh 5, noisy multiples | 130 | 130 | 130 |
| Fresh 6, interleaved exact and near squares | 187 | 187 | 176 |
| Fresh 7, eighteen orders of magnitude | 148 | 146 | 146 |
| **Fresh eight** | **1,638** | **1,636** | **1,594** |
| **All 26** | **4,297** | **4,281** | **4,149** |

The joint search beat the control on five fresh rows and tied on three.
It took longer. The table below gives median elapsed time across three
consecutive `--joint` runs on a shared macOS ARM64 host. Makoto's
`os_steady_ms` measures the common incumbent and each extra search
separately, alternating arm order by row. For each run, add the common
time to each arm's extra time before taking the median. The measured
search includes candidate replay and excludes file I/O, serialization and
the final check. The one-millisecond clock can report zero for small rows.

| Solver | All 26 rows | Mean per row at the median run |
| --- | ---: | ---: |
| Dictionary | 879 ms | 33.8 ms |
| Dictionary plus control | 1,105 ms | 42.5 ms |
| Dictionary plus joint | 1,212 ms | 46.6 ms |

The instruction savings reflect the combined changes. A single probe can
explore several decompositions. The equal probe counts establish neither
equal compute nor an improvement in Learn's ranking policy.

## Reusing earlier program values

`--reuse` compares the joint solver with the current file solver. Both
run the same Learn search and dictionary stages, then the same eight joint
settings unless the lower bound was reached. The new solver tries to
shorten the dictionary winner and each joint program within
`floor(best/8) + 4` instructions of its current best. This costs extra
computation within a probe. The study measures both instruction count
and elapsed time.

The [rewriter](src/rewrite.mkt) gives every register write its own node.
It protects the first occurrence of each target and works backwards.
Temporarily removing a node's two operands reveals which earlier values
are already needed elsewhere. If dropping the old calculation saves
enough instructions, the rewriter can reuse an existing value, combine
two earlier values, or introduce one new intermediate and combine that
with a third value. It tries both orders for subtraction and exact
division. For example, if 84, 7, 3 and 2 are available, it can replace
the two operations (7 + 3) + 2 with 84 / 7 even when the original first
write overwrote 84.

The intermediate table keeps one recipe per value among operations on
the first 72 nodes valued at most 10⁸. The allocator reuses registers at
their last read and can delay a calculation until the first target that
needs it. If neither schedule fits 48 registers or the graph exceeds
1,024 nodes including inputs, the original program remains available.
Replacements must be strictly shorter and pass [replay](src/replay.mkt).
The greedy substitutions and bounded table can miss shorter programs.

### Equal probe counts

The 26 earlier cases informed development. The [ten new rows](src/reuse_study.mkt)
were fixed before development and evaluated after the rewrite policy
was frozen. They use 1–48 starting values and 8–38 targets. Both arms
replay the final programs after serializing and decoding the CSV cells.

| Cases | Joint | Reuse | Probes per arm |
| --- | ---: | ---: | ---: |
| Original ten | 962 | 940 | 1,025 |
| Earlier eight irregular | 1,593 | 1,558 | 788 |
| Eight from `--joint` | 1,594 | 1,547 | 808 |
| New 0–5, stratified draws | 1,454 | 1,439 | 576 |
| New 6, five clusters | 228 | 210 | 96 |
| New 7, shifted squares | 187 | 181 | 116 |
| New 8, sparse multiples | 134 | 124 | 136 |
| New 9, three residues | 63 | 63 | 136 |
| **Ten new rows** | **2,066** | **2,017** | **1,060** |

Reuse won eight new rows and tied two. Across all 36 cases the programs
used **6,062 instructions**, down from 6,215. The full search took longer.
On the final local run the common work for the ten new puzzles took
359 ms. Adding the first full sweep gave 492 ms for joint and 554 ms
for reuse, excluding file I/O and the final serialization check.

### Fixed time after the common dictionary search

On the same ten new rows, each arm starts with the same verified program.
Each gets **8 ms per puzzle** for the final sweep, including helper
selection, rewriting where enabled and candidate replay. We snapshot
the best verified program at each completion strictly before 8 ms on
Makoto's millisecond clock. A probe finishing late gets no credit.
The experiment continues to eight probes to report the full-budget
result separately. File mode uses all probes and has no clock cutoff.

In five runs alternating arm order by puzzle and repetition on a shared
macOS ARM64 host, the joint totals were 2,081, 2,086, 2,079, 2,079 and
2,084. Reuse gave 2,070 each time. Median completed settings out of 80
were 50 for joint and 37 for reuse. Timing and cutoff results vary with
machine load. These measurements cover synthetic cases only.

## Indexed signed corrections for large targets

`--portfolio` compares two ways to finish the same Learn and dictionary
search. Both rewrite its winning program, then try eight more settings.
Both replay every completed candidate and use the same cutoff for trying
the rewriter on that candidate. Both also encode, decode and replay each
full winner. The reuse column is the ordinary file solver. The indexed
column uses the following changes.

1. The [bank builder](src/chain.mkt) starts from 8–11 small digits.
   It picks desired magnitudes from several ranges, then fills up to
   44 slots with the closest new sum, difference or product. Each costs
   at most one instruction. Existing inputs may already hold a constant.
2. For every multiplier m, [the index](src/residue.mkt) lists the
   available signed corrections in each residue class modulo m.
   The search can use 687 = 97 × 5 + 202, even though 202 exceeds 97.
   It rejects 283 = 97 × 5 − 202 when the limit is 484. A separate
   table recognizes values one instruction from the bank, including
   exact quotients. The search keeps up to eight residuals per depth
   through depth 32. It also considers a gap from the previous target.
3. [Shared factor detection](src/portfolio.mkt) tests triples in the
   first 48 targets with strides 1–8. A common divisor of consecutive
   differences can reveal a progression even when each target has a
   nonzero remainder. The planner ranks divisors of at least 4,096 by
   support across the full row, allowing small corrections. It can
   reserve one factor and one common remainder. Constructing both counts
   in the score after pruning unused writes.

The eight development rows use `irregular` indices 4–7 and `--joint`
fixtures 2–5. Their totals were 1,985 and 1,891 on 828 probes per arm.
The next eight [generator seeds and formulas](src/portfolio.mkt) were
fixed before development. Each puzzle's limit is its largest target.
Rows 0–4 spread independent draws over disjoint intervals from 10¹⁷
to 9 × 10¹⁷. The last three test structured large targets.

| Held-out row | Inputs | Targets | Dictionary | Reuse | Indexed |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 40 | 511 | 492 | 458 |
| 1 | 5 | 48 | 602 | 577 | 541 |
| 2 | 9 | 56 | 702 | 664 | 611 |
| 3 | 16 | 64 | 789 | 750 | 699 |
| 4 | 48 | 80 | 973 | 925 | 860 |
| 5, six clusters | 8 | 60 | 554 | 480 | 443 |
| 6, seven small remainders | 4 | 72 | 878 | 837 | 530 |
| 7, mixed progressions | 12 | 54 | 675 | 643 | 550 |
| **Total** | | **474** | **5,684** | **5,368** | **4,692** |

The indexed search won all eight comparisons at 848 probes per arm.
The single row with seven remainders accounts for 307 of the 676 saved
instructions. Equal numbers of settings can require different amounts of
work. The study measures a combined change in construction and search.
It cannot isolate a benefit from the common Learn policy.

### Fixed time on large targets

The comparison uses a shared macOS ARM64 host with the pinned self-hosted
seed. Each held-out row starts at the identical dictionary winner. The
timer includes helper selection, the initial rewrite, construction and
replay, excluding the final serialization check. A new best counts only
if verified strictly before the deadline on `os_steady_ms`. The initial
rewrite can save instructions even when zero additional settings finish.
The runs continue through all eight settings, alternating order by row
and repetition. The common dictionary work took 1,988 ms once across
the eight held-out cases.

| Median across three repetitions | Reuse instructions | Indexed instructions | Reuse settings completed | Indexed settings completed |
| --- | ---: | ---: | ---: | ---: |
| 20 ms per row | 5,684 | 5,454 | 0 | 3 |
| 80 ms per row | 5,468 | 5,187 | 21 | 25 |
| Full sweep | 5,368 | 4,692 | 64 | 64 |

The original 20 ms cutoff was too short to finish many settings, so
the 80 ms comparison was added after observing the first run. Each
column reports its own median. The three full sweeps took 2,281,
2,648 and 2,497 ms for reuse, and 1,992, 1,928 and 2,398 ms for
indexed. Elapsed times vary substantially with machine load.

### Independent file replay

The first five columns of the first 19 lines of `--portfolio` exclude
timing. Generate the held-out rows and solve them deterministically
with both file strategies using the executable built above.

```sh
"$work/elf" --portfolio-input > "$work/fixtures.csv"
"$work/elf" --example "$work/fixtures.csv" "$work/ordinary.csv"
"$work/elf" --example-indexed "$work/fixtures.csv" "$work/indexed.csv"
"$work/elf" --check-example "$work/fixtures.csv" "$work/ordinary.csv"
"$work/elf" --check-example "$work/fixtures.csv" "$work/indexed.csv"
```

The unchanged interpreter in a binary built before this change also
replayed the indexed CSV at 4,692. Regression tests cover all 64 new
raw candidates, terminal exact division, limit overshoots, an incorrect
register, a deleted last instruction and an invalid operation.
Use `--solve-indexed`, `--practice-indexed` or `--example-indexed`
to opt into the alternative final sweep. Their inputs and corresponding
replay commands are unchanged. Fewer than 16 targets or a limit below
4,096 selects the ordinary solver. The indexed variant may lose on other
inputs. It retains the common dictionary incumbent and does not attempt
the ordinary final sweep as well.

## Shared bases and target order

The optional [basis search](src/basis.mkt) keeps the common Learn and
dictionary search. It replaces the last eight settings with another
eight that use three changes.

* In the first 96 sorted goals, take the smallest goal `z` as a pivot.
  Look for repeated corners `a + b - z` or `a * b / z` from pairs of
  goals. For sums, cache the first arm and differences from the pivot
  along the other arm. For products, divide the first arm by its GCD
  `g` and the other by `z / g`. Check divisibility before multiplication.
  Up to 20 cached operands can then produce many targets in one step.
  If no grid is selected, remove hits of each detected affine family
  and try again, retaining up to three factors and their corrections.
* The [residue index](src/residue.mkt) adds two-operation expressions
  ending in an addition or subtraction for residuals below 32,768.
  Their intermediate must fit the limit. The first two settings search
  with beam width 14 and the rest use 22. The solver can retain up to
  six useful initial values. The expensive [graph rewrite](src/rewrite.mkt)
  only attempts substitutions at nodes whose value is at most ten million.
* When no shared terms were found, at most 128 targets are present,
  all exceed 4,096 and all are missing, the [constructor](src/chain.mkt)
  plans both direct values and adjacent differences. Dynamic programming
  partitions the sorted list into runs. Each run pays for its cheapest
  direct target and each gap plus one addition or subtraction. Starting
  at that target, the program walks left and right, reserving three slots
  for the root, previous value and gap. This minimizes the modeled run
  cost for those paths. Pruning and rewriting can change the actual cost.

All setup instructions count. Rows with fewer than 16 targets or a limit
below 4,096 use the ordinary solver. Basis keeps the shared incumbent and
can lose to indexed on other puzzles. The grid heuristic can miss a
family if the smallest goal does not belong to it.

### Fresh rows and matched settings

The ten [synthetic rows](src/basis.mkt) were frozen before developing
the search. Their CSV SHA-256 is
`1257b9799c58ad16631799ded6c0800fa46b600586f5da28c85e606e959edb4d`.
Development used the previous eight indexed fixtures, where the new
total was 4,530 versus 4,692. The fresh rows used 1,120 settings per
solver, including the common search. Work per setting differs.

| Rows | Dictionary | Indexed | Basis | Saved |
| --- | ---: | ---: | ---: | ---: |
| 0–4, independent high values | 3,894 | 3,426 | 3,338 | 88 |
| 5, clusters | 613 | 470 | 453 | 17 |
| 6, noisy multiples | 839 | 514 | 507 | 7 |
| 7, mixed progressions | 735 | 595 | 544 | 51 |
| 8, product grid | 687 | 574 | 160 | 414 |
| 9, sum grid | 706 | 601 | 228 | 373 |
| Total | 7,474 | 6,180 | 5,230 | 950 |

The solver improved every row. Without the two deliberately structured
grids, indexed used 5,005 instructions and basis used 4,842. This
comparison measures the combined changes, with no estimate of how often
these families occur in competition data.

### Timed comparison

`--basis` alternates the order of both strategies over three repetitions
of each fresh row. Each starts with the same verified dictionary program.
The timer includes helper discovery, rewriting, construction and replay
of the additional settings. A snapshot retains the best verified program
completed strictly before the per-row cutoff. The process continues to
the end of the sweep. The final serialized round trip is outside the
timer. Median totals across the three repetitions were as follows.

| Per-row budget after dictionary | Indexed cost | Basis cost | Indexed settings completed | Basis settings completed |
| --- | ---: | ---: | ---: | ---: |
| 20 ms | 7,146 | 5,255 | 5 | 31 |
| 80 ms | 6,232 | 5,231 | 55 | 73 |
| Full sweep | 6,180 | 5,230 | 80 | 80 |

The common search took 1,150 ms in aggregate. The full additional
sweeps took 1,100, 1,067 and 1,170 ms for indexed and 683, 672 and
733 ms for basis. Timing varies with load. The first five columns of
the first 22 lines of `--basis` contain the deterministic results.

### Replaying the fresh examples

```sh
"$work/elf" --basis-input > "$work/fresh.csv"
"$work/elf" --example-indexed "$work/fresh.csv" "$work/control.csv"
"$work/elf" --example-basis "$work/fresh.csv" "$work/basis.csv"
"$work/elf" --check-example "$work/fresh.csv" "$work/control.csv"
"$work/elf" --check-example "$work/fresh.csv" "$work/basis.csv"
SANITIZE=1 sh examples/learn-prizes/build.sh elf-calculator "$work/sanitized" tests
"$work/sanitized"
```

An earlier executable independently accepted both files at 6,180 and
5,230 instructions and rejected a truncated answer file. Its indexed
output was byte-identical to the current control. Tests check all 80
fresh raw programs, malformed registers, deleted instructions, illegal
operations, limit changes and two grids containing a stray target.
Use `--solve-basis` or `--practice-basis` with the existing replay
commands for the other CSV formats. File generation has no time cutoff.

## Linking independent targets

`--links` asks whether a target is cheaper to make from a value far away
in the sorted list. Given a known target x, a program can build y from
the absolute difference and one addition or subtraction. It can also
build x + y and subtract x, provided the sum fits the puzzle limit.
The same recipe works in reverse. This opens up many more choices for
numbers that happen to admit short arithmetic chains.

1. Keep the eight basis dictionaries and their original direct and
   adjacent-difference paths. Each can still win. For n targets, try
   linking if the pruned run cost is at most the current best cost
   plus ⌊n/4⌋. This cutoff is a search heuristic.
2. For each target, group later targets by index distance modulo four.
   The [residue planner](src/residue.mkt) expands every eligible sum
   and nonadjacent difference once before pruning. Each group shares
   one beam and returns at most one winning relation.
3. Add a vertex for the dictionary, with an edge to each target costing
   its direct chain. [Prim's algorithm](src/tree.mkt) finds a minimum
   spanning tree on the retained relations. A branch goes last when
   it needs the most live registers, freeing its parent’s slot earlier.
   When two branches each need three slots, start another tree with
   a direct calculation. The [constructor](src/chain.mkt) uses at most
   three scratch slots alongside 45 pinned registers.
4. Prune and independently replay both programs. Track the original
   basis incumbent separately so its rewrite decisions stay unchanged.
   An exhausted tree construction leaves the run candidate available.
   Only a strict improvement replaces the incumbent.

This optimizes a restricted tree before register allocation, pruning
and rewriting. It does not certify shortest programs. Linking applies
when 16–128 targets are all initially missing, the smallest exceeds 4,096
and no shared basis was detected. Other inputs use the basis solver.
Use `--solve-links`, `--practice-links` or `--example-links` to opt in.

### Independent holdout

Development used the five independent basis rows, improving each and
reducing their total from 3,338 to 3,288. The full previous set of ten
went from 5,230 to 5,169. The eight [new rows](src/links.mkt) use separate
seeds and sorted random draws without planted arithmetic structure.
The CSV was frozen before solver development with SHA-256
`5376d27d55e25c5a5bbefdb5630f76287e17943778b4d6de2b4e29641d23f484`.

| Targets | Starting values | Basis | Links | Saved |
| ---: | ---: | ---: | ---: | ---: |
| 24 | 4 | 273 | 273 | 0 |
| 40 | 1 | 291 | 290 | 1 |
| 52 | 8 | 550 | 545 | 5 |
| 68 | 13 | 583 | 572 | 11 |
| 80 | 48 | 829 | 818 | 11 |
| 92 | 6 | 935 | 920 | 15 |
| 112 | 20 | 1,131 | 1,109 | 22 |
| 128 | 3 | 1,288 | 1,262 | 26 |
| **Total** | | **5,880** | **5,789** | **91** |

Both arms evaluated 848 settings including the same common search.
Links can evaluate a second program per final setting, so equal settings
do not imply equal work. As in `--basis`, timing begins after the shared
dictionary search. Only settings completed and replayed before the
cutoff count. This includes both paths when a tree was attempted.
The final CSV round trip follows the timed section. Both arms finish
every sweep and alternate order over three repetitions. Each column
reports the median of the three totals over all eight rows.

| Per-row cutoff | Basis cost | Links cost | Basis settings finished | Links settings finished |
| --- | ---: | ---: | ---: | ---: |
| 20 ms | 5,917 | 6,657 | 23 | 10 |
| 80 ms | 5,880 | 5,809 | 56 | 42 |
| Full sweep | 5,880 | 5,789 | 64 | 64 |

On the final run the common search took 869 ms in total. Full additional
sweeps took 572, 559 and 591 ms for basis and 959, 977 and 979 ms for
links. An earlier run under heavier load gave 80 ms median totals of
6,137 for basis and 6,315 for links. The ranking at that cutoff varied
with machine load. The first five columns of the first 16 lines of
`--links` were identical between runs.

```sh
"$work/elf" --links-input > "$work/independent.csv"
"$work/elf" --example-basis "$work/independent.csv" "$work/direct.csv"
"$work/elf" --example-links "$work/independent.csv" "$work/links.csv"
"$work/elf" --check-example "$work/independent.csv" "$work/direct.csv"
"$work/elf" --check-example "$work/independent.csv" "$work/links.csv"
```

An unchanged earlier basis executable independently replayed both CSVs
at the reported costs and rejected a truncated file. Its control program
bytes matched the current basis solver. Tests force the tree construction
on all 64 settings of the eight fresh rows, compare the original run
bytes and reject illegal registers, bad opcodes and missing instructions.
They also exercise the sum limit and a register-pressure case where the
tree must be split.

## Adaptive register bank

`--bank` chooses which small constants to retain by looking at the
targets *before* building their arithmetic chains. The
[constructor](src/chain.mkt) starts from digits 1 through 4, 5 or 6
(through 8 for affine families) and keeps up to 5 or 12 available values
in 40–1,999. It repeatedly adds a value below 3,072 obtainable by a
single addition, subtraction or multiplication of retained values.
At most 45 registers are reserved, including shared factors and offsets.

The [score](src/coverage.mkt) rewards divisors of uncovered targets
and adjacent gaps. It also looks for endings of the form
`x = q*m*n ± c`. If both multipliers are known, the residue identifies
a useful correction. With one multiplier and a known correction, a
divisor of the corrected quotient supplies a missing multiplier.
These scans favor large products and stop after 256 divisor searches
per setting. Bit masks discount repeated hits. A seeded preference
for different constant sizes diversifies the eight banks. For shared
affine families, the score uses estimated quotients alongside unrelated
targets. The actual program must still satisfy the unmodified puzzle.

The same dictionary search precedes each arm. The last eight settings
replace the previous banks, so an improvement on every future row is
not guaranteed. The tree search now runs when the linear program is
within one instruction per five targets of the incumbent, previously
one per four. Equal settings allow different work per setting. The new
solver falls back to links for grids, fewer than 8 or more than 128
targets, a smallest target at most 4,096, or targets present initially.
Use `--solve-bank`, `--practice-bank` or `--example-bank` to opt in.

On the ten earlier `--basis-input` puzzles, links used 5,169 instructions
and bank used 4,973. Their five independent rows went from 3,288 to 3,143.
The first eight rows of `--bank` served as development data. The ten additional
[synthetic inputs](src/bank.mkt) were frozen before tuning. Their CSV
SHA-256 is `83493c258f895238b57fd1cb888c93cb3c8a32c70c1822b2a493dfd86f7681a7`.
Independent draws use upper bounds from 10⁹ to 10¹⁸. Initial register
counts range from 1 to 48. The last three rows vary target scales,
add small noise to multiples or align only half the targets.

| Row | Targets | Dictionary | Links | Bank | Settings each |
| --- | ---: | ---: | ---: | ---: | ---: |
| Eight development rows | | 6,988 | 5,789 | 5,550 | 848 |
| Independent 0 | 12 | 156 | 147 | 135 | 96 |
| Independent 1 | 18 | 254 | 213 | 201 | 96 |
| Independent 2 | 30 | 207 | 179 | 167 | 96 |
| Independent 3 | 45 | 561 | 475 | 446 | 116 |
| Independent 4 | 60 | 497 | 409 | 393 | 96 |
| Independent 5 | 82 | 984 | 829 | 799 | 116 |
| Independent 6 | 110 | 1,320 | 1,104 | 1,068 | 116 |
| Mixed scales | 64 | 580 | 490 | 472 | 116 |
| Noisy multiples | 52 | 509 | 414 | 393 | 116 |
| Partly aligned | 76 | 908 | 685 | 663 | 116 |
| Held-out total | 549 | 5,976 | 4,945 | 4,737 | 1,080 |

Three alternating trials on the held-out rows recorded the best
replayed program at completed setting boundaries strictly before
20 and 80 ms per row, after the common dictionary. Each arm ran to
completion. The median total at 20 ms was 5,331 for links and 5,183
for bank. At 80 ms it was 4,962 and 4,747. Median full additional time
was 849 and 772 ms respectively, with another 844 ms shared. A second
run gave 5,331 and 5,290 at 20 ms, 4,962 and 4,752 at 80 ms, and 981
and 983 ms in full. The speed difference is sensitive to machine load.
The first 21 lines of `--bank`, columns 1–5, matched exactly.

```sh
"$work/elf" --bank-input > "$work/bank-input.csv"
"$work/elf" --example-links "$work/bank-input.csv" "$work/control.csv"
"$work/elf" --example-bank "$work/bank-input.csv" "$work/bank.csv"
"$work/elf" --check-example "$work/bank-input.csv" "$work/control.csv"
"$work/elf" --check-example "$work/bank-input.csv" "$work/bank.csv"
```

The previous links executable independently verified both totals and
rejected a missing row. Its control CSV matched byte for byte. Tests
replay each of the 80 new settings, exercise register corruption, and
reject truncated winners, bad opcodes and undersized output buffers.

## Routing by target structure

`--route` compares the register bank with a [selector](src/route.mkt)
that sees only starting values, sorted targets and the value limit. It
retains the same verified dictionary incumbent and tries eight settings
per arm unless the dictionary already meets the missing-target bound.
The following choices are evaluated in order.

1. For a largest target at most 1,000,000, the
   [live register search](src/frontier.mkt) indexes all positive in-range
   results of one operation, including exact division. It emits a reachable
   target immediately. Otherwise it works backwards one step from outstanding
   targets to find an intermediate in the index. A helper that can reach
   more distinct targets wins. Its second operand is protected across the
   first write. If neither step works, a radix chain seeds the next search.
2. For clusters, at least half as many adjacent pairs as targets must have
   a larger endpoint above 10⁹ and a gap at most 20,000,000. Where the
   bank applies, four original settings alternate with two live searches
   and two banks scored on the small gaps and remaining targets. Other
   clusters use the live search throughout.
3. To find shared multipliers, try pairwise greatest common divisors
   directly and after subtracting a common offset from 1 through 8 for
   pairs up to 12 positions apart. Keep up to 512 distinct candidates
   of at least 10,000. Each needs support from at least four targets
   allowing small signed corrections. Prefer exact hits and uncovered
   targets. A product may support two different factors. With at least
   two selected factors, reserve up to 18 of them and plan on the
   reduced quotients. The [constructor](src/chain.mkt) charges for the
   factors and can combine two retained factors in a single instruction.
4. Rows containing small targets (at most 4,096) or already supplied
   targets can now use a bank for the remaining large values. The prior
   bank solver handles other rows, all rows above 128 targets, and rows
   below eight targets outside the small domain.

Every generated candidate must replay. A heuristic can miss useful
factors or pick a slower search. Retaining the dictionary gives no
guarantee against losing to the earlier bank on another puzzle.
The earlier ten `--bank-input` rows produced byte-identical programs.

The six development puzzles went from 1,260 to 1,034 instructions.
Fourteen more puzzles were generated and frozen before development.
Their CSV SHA-256 is
`b83a563c728d3fcb615fabfe0ce2f92e005a5eb07a302f56e82e3b5cefdbd520`.
These are local interpretations of the five public practice labels.
The trials include one starting register and a full bank of 48,
small limits, a target exactly at 10¹⁸, clusters near the ceiling and
several families of noisy products. They do not estimate family
frequencies in the competition.

| Held-out case | Targets | Bank | Route | Settings each |
| --- | ---: | ---: | ---: | ---: |
| Tiny, limit 73 | 13 | 18 | 17 | 96 |
| Tiny, limit 8,189 | 37 | 79 | 62 | 116 |
| Tiny, values up to 200,003 | 51 | 147 | 121 | 96 |
| Independent, up to 10⁹ | 24 | 137 | 137 | 96 |
| Independent, up to 10¹⁸ | 57 | 571 | 571 | 96 |
| Independent, full starting bank | 92 | 901 | 901 | 96 |
| Shared, near 10¹⁸ | 39 | 103 | 103 | 116 |
| Shared, wider cluster | 66 | 276 | 255 | 116 |
| Shared, three clusters | 80 | 293 | 293 | 116 |
| Multiplicative, five factors | 44 | 375 | 308 | 116 |
| Multiplicative, pairs of 16 values | 63 | 490 | 173 | 116 |
| Mixed scales | 47 | 379 | 350 | 116 |
| Mixed cluster and independent | 59 | 309 | 309 | 116 |
| Mixed noisy products and independent | 72 | 691 | 605 | 116 |
| Total | 744 | 4,769 | 4,205 | 1,524 |

Eight rows improved and six tied. Excluding the biggest win leaves
4,279 versus 4,032. The three independent cases tied. The largest
gain came from one product family. The hand-written routing and new
constructors account for the difference. Both solvers used the same
Learn dictionary, exhausting the 60 radix and order choices on these
rows. The families share some structure with development data.
Equal setting counts can involve different numbers of candidate
programs.

The clock measures each arm after the common dictionary. The shared
sample is prepared outside the two arms. Some fallback paths restart
the clock, so these are approximate search timings. File reading,
writing and dispatch contribute additional costs. Each run alternates the order of the two arms across
rows and trials. Only verified incumbents from completed settings
strictly before the cutoff count. Both arms continue to completion.

| Median over three trials | Bank | Route | Bank repeat | Route repeat |
| --- | ---: | ---: | ---: | ---: |
| Instructions at 20 ms per row | 5,167 | 4,459 | 5,167 | 4,459 |
| Instructions at 80 ms per row | 4,788 | 4,215 | 4,782 | 4,215 |
| Full additional time in ms | 752 | 644 | 748 | 639 |

The shared dictionary took 974 ms and 934 ms in these runs. Elapsed
times depend on load. Even in the first trial the three tiny cases
cost 26 ms together for route versus 6 ms for bank. The first 23
lines of `--route`, columns 1–5, matched on repeat.

```sh
"$work/elf" --route-input > "$work/route-input.csv"
"$work/elf" --example-bank "$work/route-input.csv" "$work/route-control.csv"
"$work/elf" --example-route "$work/route-input.csv" "$work/route.csv"
"$work/elf" --check-example "$work/route-input.csv" "$work/route-control.csv"
"$work/elf" --check-example "$work/route-input.csv" "$work/route.csv"
```

The unchanged earlier bank executable verified both totals and rejected
a truncated CSV. Its control CSV matched the new executable byte for
byte. Tests replay raw settings on the six development rows and all
held-out winners, then reject corrupted instructions. Local file
options are `--practice-route`, `--solve-route` and `--example-route`.

## Sharing intermediate values

`--fuse` tries to reuse a computation before the target it serves is
finished. For example, if another chain passes through 21 on its way
from 3 and 7 to 231, the solver can make 18 immediately by subtracting
3. It protects the register holding 21, then resumes that chain.
Only ordinary bank rows with 8–128 missing targets, no targets supplied
initially, smallest target above 4,096 and no detected affine or grid
family take this path. Other rows use the previous route solver.

* Start with the same dictionary search and eight bank proposals.
  Estimate the cost of each bank from setup plus the cheaper direct or
  adjacent path per target. Search nonadjacent links when that estimate
  is within one instruction per three targets of the incumbent or better.
  Always build a tree with direct and adjacent choices.
* [Index](src/residue.mkt) chain intermediates below 2³¹ along with
  one addition, difference or exact division by a bank value. A
  width-16 backward beam tries to reach each leaf from another
  chain's intermediate with strictly fewer instructions. Collisions
  can discard a candidate. The stored key must match exactly.
* The [scheduler](src/tree.mkt) accepts the largest estimated savings
  first. A chain lending an intermediate keeps its original arithmetic.
  Only leaves can move, forbidding dependency cycles. With 45 reserved
  registers, a lending chain must begin with at most one ancestor still
  live. The [emitter](src/chain.mkt) preserves its accumulator while a
  leaf uses the last scratch slot. Dead-code removal and register
  rewriting can change the realized gain. Every candidate is replayed.

The eight development rows from `--links-input` went from 5,550 to
5,472 instructions. [Twelve new puzzles](src/fuse.mkt) were frozen
before developing the search. Their CSV SHA-256 is
`af645204db51bf772dbb4947229372ee1b9439bd1f79d6c6a49779cbfb4be1fb`.
They alternate a limit equal to the largest target with a 10¹⁸ limit.
No row index, seed or family label enters the solver.

| Held-out case | Targets | Route | Fuse | Settings each |
| --- | ---: | ---: | ---: | ---: |
| Independent, 10¹⁸ | 15 | 182 | 181 | 96 |
| Independent, 10¹² | 23 | 176 | 175 | 96 |
| Independent, 10¹⁸ | 32 | 338 | 334 | 96 |
| Independent, 10¹⁰ | 42 | 238 | 234 | 96 |
| Independent, 10¹⁸ | 53 | 536 | 528 | 116 |
| Independent, 10¹⁵ | 67 | 575 | 575 | 116 |
| Independent, 10¹⁸ | 85 | 825 | 816 | 116 |
| Independent, full starting bank | 117 | 1,125 | 1,120 | 116 |
| **Independent subtotal** | **434** | **3,995** | **3,963** | **848** |
| Noisy multiples | 37 | 384 | 380 | 96 |
| Multiples with small offsets | 56 | 396 | 396 | 116 |
| Half noisy multiples | 68 | 665 | 657 | 116 |
| Mixed scales | 81 | 671 | 652 | 116 |
| **Total** | **676** | **6,111** | **6,048** | **1,292** |

Ten completed rows improved and two tied. There is no guarantee on
other inputs. On the earlier 14 `--route-input` rows, the aggregate
went from 4,205 to 4,186. On the ten `--bank-input` rows it went from
4,737 to 4,677.

Each trial starts both arms from the same verified dictionary program.
The additional timer includes dispatch, candidate generation, rewrite
and interpreter checks. It samples completed settings strictly before
each per-row cutoff and excludes the final serialization check.
The first 23 lines, columns 1–5, matched on repeat.

| Median over three alternating trials | Route | Fuse | Route repeat | Fuse repeat |
| --- | ---: | ---: | ---: | ---: |
| Instructions at 20 ms per row | 6,958 | 6,922 | 6,956 | 6,919 |
| Instructions at 80 ms per row | 6,131 | 6,053 | 6,127 | 6,053 |
| Full additional time in ms | 1,139 | 968 | 990 | 922 |

The common dictionary took 1,187 and 1,027 ms respectively. The short
cutoff was sensitive to load. Fuse lost one of the three 20 ms trials
in each run, 7,051 versus 6,958 and 6,920 versus 6,794. It won all six
80 ms trials. These are snapshots of a search that runs to completion.

We also timed the two complete file commands below with
`/usr/bin/time -lp` on a separate ordinary rebuild, using a fresh
output for each trial. This includes the shared dictionary, input,
dispatch, verification and file creation. The programs matched the
saved files byte for byte across all trials.

| Run | First solver | Route seconds | Fuse seconds |
| ---: | --- | ---: | ---: |
| 1 | Route | 2.21 | 1.84 |
| 2 | Fuse | 2.03 | 1.87 |
| 3 | Route | 2.11 | 1.99 |
| 4 | Fuse | 1.95 | 1.88 |

The medians were 2.07 and 1.875 seconds. These times depend on shared
machine load. The paired instruction comparison has the same setting
counts, but the solvers can do different amounts of work per setting.

```sh
"$work/elf" --fuse-input > "$work/fuse-input.csv"
"$work/elf" --example-route "$work/fuse-input.csv" "$work/fuse-control.csv"
"$work/elf" --example-fuse "$work/fuse-input.csv" "$work/fuse.csv"
"$work/elf" --check-example "$work/fuse-input.csv" "$work/fuse-control.csv"
"$work/elf" --check-example "$work/fuse-input.csv" "$work/fuse.csv"
```

The earlier route executable replayed both totals and the independent
subset, rejected a truncated answer and produced an identical control
CSV. Tests exercise strict cost rejection, self-reuse refusal, all 64
development settings before rewriting and the 12 serialized winners.
File options are `--example-fuse`, `--practice-fuse` and `--solve-fuse`.

## Releasing factors after their last use

The optional [weave search](src/weave.mkt) recognizes interleaved
families without the puzzle ID or practice labels. It uses the same
Learn and dictionary search as fuse, followed by eight settings.
On 20–128 missing targets all above 4,096, it tries two constructions
unless at least half the row consists of close successive pairs.

* Take pairwise greatest common divisors between one million and
  one trillion with at least three exact hits. Favor widely shared
  factors and discard their multiples and divisors. If at least half
  the targets are products of two selected factors, plan those
  products as edges. Produce an edge when its later endpoint becomes
  available. [Register allocation](src/chain.mkt) releases each factor
  after its final edge. Compute the peak number of live factors before
  building the dictionary so at least one working register remains.
  This path considers up to 40 factors and at most 29 live at once.
* Otherwise try `gcd(x-y,y-z)` for sorted triples where each successive
  index gap is at most 14. These differences cancel a shared unknown
  offset. Verify the common remainder across the row, requiring four
  hits for a shifted class. Greedily select disjoint classes. Build
  each multiplier and its remainder once, then stream its targets
  through the remaining register. Both temporary constants become
  expendable when the class ends. Unassigned targets use the earlier
  prefix-sharing method on a smaller target set.

The planner keeps at most 512 candidates. The dictionary learns from
the reduced quotients and the remaining full targets. A weak match
falls back to fuse. Once weave chooses a construction, it competes
against the common dictionary incumbent. It can miss a better fuse
program because it replaces those eight settings.

### Results and limits

The ten [synthetic puzzles](src/weave.mkt) were fixed before solver
development. Their CSV SHA-256 is
`373d2958ca44ceb11d6fcf89cd6cfa61071605408d18aceea9391d2684aff4f2`.
The 12 preceding fuse rows tied at 6,048. Each arm searched 1,120
settings on the new rows, including the common search.

| Held-out row | Targets | Fuse | Weave | Saved |
| --- | ---: | ---: | ---: | ---: |
| 0, independent | 58 | 569 | 569 | 0 |
| 1, independent, 48 inputs | 112 | 1,067 | 1,067 | 0 |
| 2, five shifts and unrelated targets | 74 | 684 | 606 | 78 |
| 3, thirteen shifts | 103 | 999 | 814 | 185 |
| 4, 24 exact factors | 124 | 1,152 | 866 | 286 |
| 5, small offsets and unrelated targets | 95 | 768 | 730 | 38 |
| 6, products among 29 factors | 120 | 598 | 301 | 297 |
| 7, varying noise | 68 | 652 | 652 | 0 |
| 8, half shifted | 86 | 863 | 791 | 72 |
| 9, several scales | 101 | 879 | 867 | 12 |
| **Total** | **941** | **8,231** | **7,263** | **968** |

Rows 4 and 6 account for 583 of the 968 saved instructions. The earlier
14 route puzzles show a loss overall, from 4,186 for fuse to 4,193 for
weave. Row 10 improved from 173 to 172 but row 13 regressed from
605 to 613. The other 12 programs matched byte for byte.
The ten older bank puzzles also regressed, from 4,677 to 4,682.
Only row 8 changed, from 393 to 398. The preceding twelve fuse
programs matched the saved answers byte for byte.

### Time and replay

Two runs of `--weave` matched on columns 1–5 of the first 25 lines.
Each ran three alternating trials on the ten new puzzles. The timer
starts after the common dictionary, charges detection and all additional
construction, rewriting and replay, and ends before the final serialized
round trip. Snapshots include only incumbents verified strictly before
the deadline. Each cell reports its own median.

| Per-row budget | Fuse | Weave | Fuse repeat | Weave repeat |
| --- | ---: | ---: | ---: | ---: |
| 20 ms, instructions | 9,515 | 8,348 | 8,934 | 7,986 |
| 20 ms, settings completed | 6 | 17 | 8 | 17 |
| 80 ms, instructions | 8,247 | 7,288 | 8,257 | 7,288 |
| 80 ms, settings completed | 50 | 60 | 53 | 59 |
| All 80 settings, elapsed ms | 1,157 | 1,029 | 1,129 | 967 |

The common search took 1,641 and 1,633 ms. The last two rows took
longer with weave in both first trials. Four additional file comparisons
with `/usr/bin/time -lp` alternated the leading solver and included
everything from startup through writing a fresh answer. Fuse took
2.80, 3.22, 3.76 and 3.02 seconds. Weave took 2.48, 2.89, 2.88 and
3.09 seconds, losing the final trial. Output bytes matched each solver's
saved answer each time. These elapsed times depend on shared host load.

```sh
"$work/elf" --weave-input > "$work/weave-input.csv"
"$work/elf" --example-fuse "$work/weave-input.csv" "$work/weave-control.csv"
"$work/elf" --example-weave "$work/weave-input.csv" "$work/weave.csv"
"$work/elf" --check-example "$work/weave-input.csv" "$work/weave-control.csv"
"$work/elf" --check-example "$work/weave-input.csv" "$work/weave.csv"
```

The earlier fuse binary reproduced the control CSV, accepted the weave
answer at 7,263 and rejected a missing row. Normal and sanitizer tests
exercise raw candidates, invalid registers, invalid operations, truncation
and serialized winners. File options are `--example-weave`,
`--practice-weave` and `--solve-weave`.

## Checking register pressure after each rewrite

The optional [blend solver](src/blend.mkt) makes three changes using
only the numeric starts, targets and limit.

* For classes with offsets at most eight, count those whose multiplier
  appeared in an earlier such class. If this count is at least one
  quarter of all classes, return to fuse. Its signed-digit strategy
  can retain a factor across different offsets. Use the existing fallback
  when neither a weave construction nor the fuse prefix search applies.
* In the fuse prefix search, alternate the four ordinary even-numbered
  settings with four [expanded searches](src/residue.mkt). These use
  32,767 spare slots before the borrowing phase starts. Each caches a
  two-step prefix ending in a signed correction, with a full 24-bit
  result, two operators and three operand registers. Smaller values
  win collisions. The first expanded setting uses the earlier width
  of 14 and the remaining three use 32 instead of 22.
* After the weave or prefix sweep, [rewrite](src/rewrite.mkt) the
  verified winner as a graph of up to 2,048 definitions including
  inputs. For values up to 50 million, try to replace an exclusive
  chain with earlier values and at most two instructions. Check the
  48-register allocation after each change. Roll back an infeasible
  substitution while retaining other savings. Then try visiting target
  roots in reverse order, computing dependencies before use. This can
  make later results available earlier. Keep a shorter serialized
  instruction stream only after independent replay. The older solvers
  retain their original 1,024-definition cutoff and allocation policy.

### Development and held-out results

The original bank row 8 returned from 398 to 393 and route row 13
from 613 to 605. The improvement to 172 on route row 10 persisted.
Aggregate results against weave on the older bank, route and fuse
inputs were 4,682 to 4,672, 4,193 to 4,182 and 6,048 to 6,039.
On the ten weave inputs the total fell from 7,263 to 7,216.
Independent row 0 stayed at 569 and row 1 fell from 1,067 to 1,065.

The twelve new inputs were frozen before developing blend. Their
CSV SHA-256 is
`c18930cb746c377649777593049b2cc4d59b9a9279876cd3288b27c880dd02fd`.
Both arms used 1,312 settings including the common dictionary.
Four rows improved and eight tied.

| Held-out rows | Weave | Blend |
| --- | ---: | ---: |
| 0–4, independent | 3,663 | 3,658 |
| 5, seven shifted groups mixed with independent values | 631 | 627 |
| 6–11, varied corrections, partial factors, products and clusters | 3,425 | 3,425 |
| **Total** | **7,719** | **7,710** |

Each report ran three alternating trials. The timer starts from the
common dictionary winner and charges selection, search, replay and
final rewriting. Snapshot scores include only verified results
completed strictly before the per-row deadline. A completed eighth
setting counts even if a subsequent rewrite missed the deadline.
Final serialization is outside the timer. Each cell gives its own
median. Columns 1–5 of the first 25 lines matched on both runs.

| Per-row budget | Weave | Blend | Weave repeat | Blend repeat |
| --- | ---: | ---: | ---: | ---: |
| 20 ms, instructions | 8,810 | 8,815 | 9,058 | 8,817 |
| 80 ms, instructions | 7,723 | 7,718 | 7,724 | 7,717 |
| Full extra search, elapsed ms | 998 | 1,088 | 1,082 | 1,064 |

The shared search took 1,552 and 1,529 ms. Equal counts permit
different work per setting. Blend took longer in the first run and
lost the first 20 ms median. These measurements establish no general
speed advantage. The two development variants that expanded all
eight settings increased the first independent weave row to 571.

```sh
"$work/elf" --blend-input > "$work/blend-input.csv"
"$work/elf" --example-weave "$work/blend-input.csv" "$work/blend-control.csv"
"$work/elf" --example-blend "$work/blend-input.csv" "$work/blend.csv"
"$work/elf" --check-example "$work/blend-input.csv" "$work/blend-control.csv"
"$work/elf" --check-example "$work/blend-input.csv" "$work/blend.csv"
```

The earlier weave executable accepted all five new answer files
covering the four earlier sets and the fresh set. It rejected a
missing row. Weave control bytes and deterministic report columns
were unchanged. Tests cover sparse lookup with a reduced limit,
long traces, malformed registers and truncated programs. The other
opt-in file modes are `--practice-blend` and `--solve-blend`.
Measurements used the pinned study seed and edition 11 Learn sources.

## Starting with the final eight settings

The [Sprint study](src/sprint.mkt) compares three strategies. It covers
20–128 sorted targets, all above 4,096 and all missing, where Blend
would use the prefix or streamed factor construction. The `active`
column marks these rows. Other puzzles retain Blend, as do puzzles
where all eight constructions fail. No case IDs or labels are used.

* **Blend** searches its ordinary dictionary and then eight additional
  settings.
* **Eight** skips the initial search on active rows. It runs Blend's
  final eight settings in the original order starting without an
  incumbent, then applies the same register-aware rewrite.
* **Sprint** also evaluates eight settings. It uses the Learn pool to
  order them by measured cost and features describing scale, digit
  count, reused input allowance and prefix table. In the independent
  target search it keeps two groups of pair differences and sums
  when Blend's direct cost estimate would suppress them all. Stronger
  estimates retain the four original groups.

For this last search the [backward planner](src/residue.mkt)
precomputes `ceil(2^64 / m)` for each multiplier m. The high word of
the product with x estimates the quotient. The error before taking
the floor is less than `x / 2^64 < 1`. Thus divisible inputs are exact
and the ordinary remainder needs at most one correction. Signed
offsets from the residue table are divisible by construction. This
calculation preserves exact integer semantics. The results below
combine several changes and do not isolate a speedup from arithmetic
alone.

### Cost and elapsed time

The new input CSV was frozen before development. Its SHA-256 is
`ddcfe09be04d8f2e1942655668c6f4651f0795523f46b1784dcc1b2e0945cad5`.
Seven of the twelve earlier Blend rows and eleven of twelve new rows
used the shortcut. For less promising banks, trying one, two and four
groups on the five earlier independent rows gave 3,658, 3,649 and
3,647 instructions respectively. Two groups took 0.82 seconds in
development against 1.05 for four, so Sprint uses two.

| Set | Blend | Eight | Sprint |
| --- | ---: | ---: | ---: |
| Earlier twelve Blend rows | 7,710 | 7,710 | 7,701 |
| Fresh 0–7, independent and varied scales | 5,810 | 5,810 | 5,807 |
| Fresh 8–10, mixed factors and products | 1,613 | 1,613 | 1,611 |
| Fresh 11, cluster fallback | 286 | 286 | 286 |
| **Fresh total** | **7,709** | **7,709** | **7,704** |

Eight tied Blend on every new row. Sprint saved four on row 7 and
two on row 10 but lost one on row 2. It tied the ten earlier weave
puzzles in aggregate at 7,216. Skipping the initial search can lose
on other inputs. The two shorter searches match setting counts,
although each setting can visit a different number of states.

Two runs matched on the first five columns of the first 27 lines.
Each report rotates the three solvers across three trials per fresh
puzzle. Timers include selection, construction and interpreter checks
from scratch, excluding final serialization. Deadline totals cover
only active rows. Each solver keeps verified incumbents completed
strictly before the cutoff. The comparison favors Blend by crediting
its complete initial dictionary winner even if the dictionary missed
the deadline, while charging that time before its last eight settings.
The shorter arms count 4,097 if they have no winner by a deadline.
Full times include the fallback row. Each cell is a median.

| Budget | Blend | Eight | Sprint |
| --- | ---: | ---: | ---: |
| 80 ms per active row | 10,250 | 7,463 | 7,475 |
| 160 ms per active row | 9,474 | 7,439 | 7,441 |
| All twelve, elapsed ms | 2,742 | 1,373 | 1,824 |
| 80 ms repeat | 10,250 | 7,458 | 7,466 |
| 160 ms repeat | 9,658 | 7,436 | 7,441 |
| All twelve repeat, elapsed ms | 2,708 | 1,342 | 1,804 |

Eight led at both median deadlines. Sprint led on final instruction
count. The timings depend on machine load. Runs used the pinned
study seed and edition 12 Learn sources.

```sh
"$work/elf" --sprint-input > "$work/sprint-input.csv"
"$work/elf" --example-blend "$work/sprint-input.csv" "$work/sprint-control.csv"
"$work/elf" --example-eight "$work/sprint-input.csv" "$work/eight.csv"
"$work/elf" --example-sprint "$work/sprint-input.csv" "$work/sprint.csv"
"$work/elf" --check-example "$work/sprint-input.csv" "$work/eight.csv"
"$work/elf" --check-example "$work/sprint-input.csv" "$work/sprint.csv"
```

The previous Blend executable verified both new answer files, and
Blend's own answer file matched byte for byte. Tests compare reciprocal
and division paths, check all eight raw settings and reject malformed
registers, missing instructions and invalid limits. Both suffixes
also work with `--practice` and `--solve`.

## Choosing which intermediate to share

The [Splice study](src/splice.mkt) allows a target chain to change
its arithmetic when a different sequence of the same length would
help another target. For instance, the products 3 × 5 × 8 and
5 × 8 × 3 both give 120 in two instructions. One exposes 15 for
another calculation and the other exposes 40.

For each direct target, sum or difference in the selected tree,
the [backward search](src/residue.mkt) keeps up to twelve completions
at the original instruction count. These alternatives are limited to
chains of one to fifteen writes. Each usable prefix carries its chain,
variant and write index. The [tree planner](src/tree.mkt) allocates
the largest proposed savings first. Its first accepted borrower fixes
the lender's variant, so subsequent borrowers must agree. Lenders
need a spare register to preserve the prefix and cannot themselves
borrow. The emitted program includes all dictionary setup and runs
through the existing interpreter. A table collision or an early
choice may discard a better route.

The earlier Sprint puzzles served as development data. The twelve
new synthetic rows were frozen before solver changes with SHA-256
`dc933ad53e8a4b2155eb3d394d3646ffc37187da3091764c4700da84d408241b`.
Rows 0–7 contain independent integers at varied scales, rows 8–10
mix products and offsets, and row 11 contains clusters. No metadata
or row number enters the solver. All four arms share Sprint's
fallback and use eight settings on active rows. **Wide** changes
only the borrowing beam from 16 to 32 residuals. **Splice** adds
the alternative paths to Wide. Equal settings can require different
numbers of arithmetic operations.

| Completed programs | Eight | Sprint | Wide | Splice |
| --- | ---: | ---: | ---: | ---: |
| Earlier twelve Sprint rows | 7,709 | 7,704 | 7,690 | 7,677 |
| Fresh 0–7, independent | 5,548 | 5,544 | 5,532 | 5,521 |
| Fresh 8–11, mixed and structured | 2,193 | 2,193 | 2,193 | 2,193 |
| **Fresh total** | **7,741** | **7,737** | **7,725** | **7,714** |

Splice beat Sprint on seven fresh independent rows, lost two
instructions on row 6 and tied the other four rows. Of the 23 net
savings, twelve came from the wider beam and eleven more from
alternative paths at that width. The development set had eight wins
and four ties against Sprint. On that set, restricting target-pair
search to one group gave 7,687, so the new solver retains Sprint's
two or four groups.

The four arms rotate order over three trials. Times include solver
selection, construction, interpreter checks and any completed final
rewrite. Serialization and a further round trip follow the timer.
The first six columns through line 27 give the deterministic scores
and active flags. Each deadline uses the best verified result strictly
before the cutoff, charging 4,097 if none finished. Deadline totals
exclude the two fallback rows, 8 and 11. Full elapsed times include
all twelve. These are medians under concurrent local workloads.

| Budget | Eight | Sprint | Wide | Splice |
| --- | ---: | ---: | ---: | ---: |
| 80 ms per active row | 15,981 | 9,956 | 13,011 | 16,035 |
| 160 ms per active row | 9,679 | 6,590 | 9,604 | 9,579 |
| All twelve, elapsed ms | 4,412 | 5,233 | 5,542 | 6,416 |

Missed deadlines dominate these scores. The Splice total at 80 ms
ranged from 9,588 to 26,852 across the three trials. Sprint led at
both median deadlines, so Splice remains an opt-in length optimization.

```sh
"$work/elf" --splice-input > "$work/splice-input.csv"
"$work/elf" --example-sprint "$work/splice-input.csv" "$work/splice-control.csv"
"$work/elf" --example-splice "$work/splice-input.csv" "$work/splice.csv"
"$work/elf" --check-example "$work/splice-input.csv" "$work/splice.csv"
```

The `-splice` suffix is also available for `--solve` and `--practice`.
An edition 13 executable replayed the new answer file and refused
a missing row. Its Sprint answers matched the current Sprint answers
byte for byte on both sets. Tests exercise alternative factorizations,
all eight raw settings, truncated programs, invalid registers and
out-of-range limits. Runs used the pinned study seed and edition 13
Learn and standard library sources.

## Scheduling nested calculations

[Duo and Relay](src/relay.mkt) run the eight Sprint settings and
the eight Splice settings. The Learn pool sees only the original
scores in each sweep. **Duo** keeps the shorter verified answer
for each puzzle, preferring Sprint on ties. **Relay** also tries
to shorten each original tree before moving to the next setting.
It retains Duo if no verified alternative wins.

After the first sharing pass, the [planner](src/tree.mkt) indexes
the intermediate values that the program actually kept. It can now
pause a calculation to compute a second target and lend one of that
second chain's values to a third. It can also move a target with its
dependent subtree. Before accepting a change it checks for cycles
and counts the scratch registers required from the leaves upward.
The child needing the most registers after it consumes its parent
goes last, so the [emitter](src/chain.mkt) can reuse the parent's
register. The fixed bank leaves three scratch registers.

**Leaf** performs the same additional searches as Relay, but only
leaf targets may borrow and a borrower cannot lend. The number of
programs worth emitting and replaying can differ. All arms use the
same 16 original proposals on active rows. Eligibility requires
20–128 sorted, initially missing targets above 4,096 and Sprint's
independent-target branch. Elsewhere the two original solvers use
the same construction, so Duo and Relay run it once.

The new [fixture](src/relay.mkt) was frozen before implementation
with SHA-256 `62090747a244a2a975b53858f3a1ba59a04e9c9fe70b82daf92ef7f8b3b913d0`.
The first nine columns of `--relay` are deterministic. Each arm runs
from scratch, rotating order by puzzle. Timing includes the independent
interpreter and final rewrite. Serialization and a further round trip
follow the timer.

| Set | Sprint | Splice | Duo | Leaf | Relay |
| --- | ---: | ---: | ---: | ---: | ---: |
| Earlier Splice rows | 7,737 | 7,714 | 7,712 | 7,695 | 7,685 |
| Fresh independent rows 0–7 | 5,793 | 5,764 | 5,764 | 5,747 | 5,733 |
| Fresh mixed, product, clustered and small rows 8–11 | 1,344 | 1,344 | 1,344 | 1,344 | 1,344 |
| **Fresh total** | **7,137** | **7,108** | **7,108** | **7,091** | **7,077** |

Relay improved all eight independent rows against Duo. The four
other rows took the shared fallback. Leaf saved 17 instructions
and Relay saved another 14. Leaf replayed 108 additional candidates
and Relay replayed 120. The initial fresh run took 3,874 ms for Duo,
4,393 ms for Leaf and 4,476 ms for Relay. These are completed-search
results. A repeat matched all nine deterministic columns and took
3,823, 4,238 and 4,321 ms respectively. Extra search time may make
Relay less useful under a deadline.

```sh
"$work/elf" --relay-input > "$work/relay-input.csv"
"$work/elf" --example-duo "$work/relay-input.csv" "$work/duo.csv"
"$work/elf" --example-relay "$work/relay-input.csv" "$work/relay.csv"
"$work/elf" --check-example "$work/relay-input.csv" "$work/duo.csv"
"$work/elf" --check-example "$work/relay-input.csv" "$work/relay.csv"
```

Both suffixes also work with `--practice` and `--solve`. Tests cover
the earlier Splice loss, nested sharing, excessive register pressure,
cycles, malformed operands and truncated code. Edition 14 replayed
all four Duo and Relay answer files. The earlier Sprint and Splice
answers on the new puzzles matched byte for byte. Runs used the
pinned study seed and edition 14 Learn and standard library sources.

## Sharing products with different offsets

[Scatter](src/scatter.mkt) looks for targets of the form `q*f + d`
where the multiplier `f` repeats but the signed offset `d` can differ
on every target. It scans pairs up to 12 positions apart in sorted
order. A common offset between −16 and 63 gives a candidate from
`gcd(x-y, y-d)`. Trying small divisors of this candidate can recover
a shared multiplier when the two quotients also share a divisor.
The search checks each candidate against the whole row with offsets
from −255 to 255. The product itself must fit the value limit before
a subtraction. Successful quotients can suggest further multipliers.

The detector needs 20–128 initially missing targets above 4,096 and
skips tightly clustered rows. A multiplier needs four matches with
at least two distinct remainders. Up to 18 chosen multipliers must
together cover at least a fifth of the row. Otherwise Scatter uses
Relay. The [emitter](src/chain.mkt) retains each multiplier through
its last paired product and constructs the correction while protecting
the product. It releases those registers for later groups. Unassigned
targets share a separate tree of calculations using the same dictionary.

On detected rows, **Direct** uses Splice on the original targets,
**Pinned** keeps the detected multipliers as fixed register hints,
and **Scatter** streams them with signed corrections. All three try
eight Learn pool settings, replay proposals and polish their winner.
Pinned and Scatter share the projected quotient features. Each runs
its own Learn ordering. These are equal proposal counts. Search time
per proposal varies. The unmodified **Relay** baseline includes its
usual dispatch, with two eight-setting searches and extra schedules
on its independent branch. Scatter is opt-in and can lose to Relay.

The twelve [fixtures](src/scatter.mkt) were frozen before implementing
the solver, with SHA-256
`a49072a24d7ba1481d7edf661850dca59d0b39e1eb001f9828d46dd11aa4ae32`.
Rows 0–7 mix near-products with different levels of noise and unrelated
targets. Rows 8–11 check fixed offsets, exact products, clusters and
independent draws. Only starting values, targets and the limit reach
the solver.

| Set | Relay | Direct | Pinned | Scatter |
| --- | ---: | ---: | ---: | ---: |
| Earlier Weave puzzles | 7,203 | 7,208 | 7,230 | 7,192 |
| Fresh detected rows 0, 2, 3, 6, 7 | 3,701 | 3,868 | 3,444 | 3,068 |
| Other seven fresh rows | 4,218 | 4,218 | 4,218 | 4,218 |
| **Fresh total** | **7,919** | **8,086** | **7,662** | **7,286** |

Scatter improved four rows and lost two instructions on row 0.
It matched Relay on seven rows, including three with planted structure
that failed the detector. It covered 311 of 436 targets on detected
rows. Row 6 alone fell from 780 to 369. The result depends on the
deliberate mix of synthetic families.

The first seven columns of `--scatter` matched in two runs. Rotating
the order by puzzle, the fresh sets took 3,984 / 3,869 / 2,970 / 3,012 ms
in table order, then 3,943 / 3,914 / 2,960 / 2,954 ms. Each timing
includes detection, fallbacks and replay. A final serialization and
independent replay follow the timer. These measure completed searches.

```sh
"$work/elf" --scatter-input > "$work/scatter-input.csv"
"$work/elf" --example-relay "$work/scatter-input.csv" "$work/relay-control.csv"
"$work/elf" --example-scatter "$work/scatter-input.csv" "$work/scatter.csv"
"$work/elf" --check-example "$work/scatter-input.csv" "$work/scatter.csv"
```

The same suffix works with `--practice` and `--solve`. Edition 15
replayed all 22 Scatter answers and reproduced the fresh Relay file
byte for byte. The ordinary and sanitized suites passed with the
pinned study seed and edition 15 Learn and standard library sources.
Checks include overshoot at the cap, invalid registers, truncated
code, missing rows and refusal to overwrite an answer.

## Finding products with unequal remainders

The [Mix experiment](src/mix.mkt) extends the [family detector](src/scatter.mkt).
On targets that earlier groups leave uncovered, it adjusts both members
of a pair independently at four strides. A common divisor or one of its
small quotients can suggest a new multiplier. The search tries up to
450 pairs per stride, favors repeated corrections above eight when
constructing the dictionary and checks the register program by replay.

All three expanded variants use eight probes on detected rows.
Pinned keeps multipliers fixed, Stream computes them as needed, and
Mix can let Learn choose either layout when at least three quarters
of corrections are at most eight and at most two groups overlap.
Otherwise Mix uses Stream. Undetected rows use Relay. The count of
proposals is matched across the three variants, with no wall-time cap.

| Synthetic set | Scatter | Pinned | Stream | Mix |
| --- | ---: | ---: | ---: | ---: |
| Earlier Scatter batch | 7,286 | 7,395 | 7,084 | 7,081 |
| New twelve puzzles | 7,328 | 7,459 | 7,055 | 7,055 |

Mix saved 273 instructions on the new batch. Five rows improved, seven
tied and none regressed against Scatter. Detected coverage rose from
328 to 448 targets. Only six probes used the pinned option. Stream tied
Mix on every new row, so this comparison gives no evidence for switching
layouts on these puzzles. The independent Relay run used 8,078.

The new input was frozen at SHA-256
`7b3a5eaca910208b0d6cc8a11bc5805bd708402022998fda97fe9e1f5f93250e`.
An earlier pilot already used these rows and gave 7,066 for Mix.
Treat them as exploratory, even though the output uses the label
`held`. The final first eight columns matched across three runs.
The total times on this batch in one run were 3,424, 3,494, 3,449 and
3,269 milliseconds in table order. Their ordering varied under load.

```sh
"$work/elf" --mix
"$work/elf" --mix-input > "$work/mix-input.csv"
"$work/elf" --example-mix "$work/mix-input.csv" "$work/mix.csv"
"$work/elf" --check-example "$work/mix-input.csv" "$work/mix.csv"
```

The same suffix works with `--practice` and `--solve`. An edition 16
interpreter replayed all twelve programs as well as nine earlier
batches. A missing row failed. Unit controls include a planted
multiplier with unequal offsets, an invalid register, an undersized
buffer, a lowered cap and damaged code. The synthetic score cannot
establish competition performance.

## Reusing a repeated step

[Stride](src/stride.mkt) looks for an addition that can produce
many of the requested values. On 16–128 sorted targets all above
4,096, each target nominates its differences from its preceding
eight neighbors, or fewer at the start. A merge counts **all**
pairs x, x+d for each proposed d. The most frequent step wins,
with ties going to the smaller step. At least half the targets
must have a predecessor at that step. The test can miss steps
hidden among more than eight nearby values.

The pairs form disjoint paths. Build the initial value for each
path and retain the step while producing the others by addition.
With at least two paths and a common divisor of their starting
values of at least 1,024, retain that divisor too. Makoto Learn
ranks eight dictionary settings. The [construction](src/chain.mkt)
uses bounded rewrites and replays the chosen answer. If the test
fails or the path construction produces no answer, use Scatter.
The file interface exposes `--example-stride`, `--practice-stride`
and `--solve-stride`. Stream is also available under the same three
prefixes. It tests Mix without switching layouts.

### A frozen comparison

An independent local agent supplied [16 puzzles](validation/main.mkt)
with 1,280 targets. The first results on these puzzles informed
Stride, so they count as development. Before seeing the next batch
we froze the solver. A separately generated [20-puzzle batch](validation/holdout.mkt)
contains 1,680 targets. It deliberately favors progressions, including
overlapping paths and missing terms, plus mixed steps and controls.
Each of ten families occurs twice. These are synthetic puzzles and
give no estimate of Kaggle performance.

| Batch | Stride | Mix | Scatter | Stream | Relay |
| --- | ---: | ---: | ---: | ---: | ---: |
| Development, 16 rows | 7,448 | 7,902 | 7,897 | 7,897 | 8,048 |
| Held out, 20 rows | **9,983** | 10,350 | 10,587 | 10,350 | 10,692 |

All counts are total instructions after replay. Each arm had the
same 900-second ceiling per batch on this host. Actual search
costs and elapsed times vary. On the held-out batch Stride beat
Scatter on seven rows, tied twelve and lost one instruction on
row 16. Two four-strand cases, rows 4 and 19, saved 318 and 203.
Against Mix the gain was 367. Mix used 78 and 159 fewer instructions
on product controls 6 and 14. Development also showed losses on
rows 1 and 12 of 103 and 165 versus Scatter. These losses motivated the
[separate selector](#choosing-between-two-finished-programs).

The earlier edition 16 interpreter independently replayed all ten
answer files, including each puzzle separately, and rejected
truncated Stride outputs. The ordinary and sanitizer builds produced
identical Stride files. The digests below identify the frozen input
to the compiler and the two generated batches, in that order.

```text
e7f380ee108a7974ba11c6ae3bb1bfb9e2952cdb45938ea9014905f7c9ef0877  source.input
13f4abe4b20114e6e2cdcb54a94f07dcc38a7281f5e7acd9ab05636226f82d61  validation-input.csv
bf15537e3fa70665eecfe63053c6b9c9939571b43f64a0b3e52c03e4f13bc33a  holdout-input.csv
```

Run `sh examples/learn-prizes/check.sh elf-calculator` for both
generated batches, five strategies, file replay and refusal tests.
The [runner](../learn-prizes/check.sh) uses the wall-clock ceiling
when `timeout` is installed. For just the held-out rows use

```sh
set -eu
umask 077
work=$(mktemp -d)
sh examples/learn-prizes/build.sh elf-calculator "$work/elf"
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < examples/learn-elf-calculator/validation/holdout.mkt > "$work/gen.c"
cc -std=c11 -O1 -fwrapv -fno-strict-aliasing "$work/gen.c" -o "$work/gen"
"$work/gen" > "$work/holdout-input.csv"
for arm in stride mix scatter stream relay; do
    set -- "$work/elf" "--example-$arm" "$work/holdout-input.csv" "$work/$arm.csv"
    if command -v timeout >/dev/null; then set -- timeout 900 "$@"; fi
    "$@"
    "$work/elf" --check-example "$work/holdout-input.csv" "$work/$arm.csv"
done
```

### Choosing between two finished programs

[The offline selector](validation/choose.mkt) was added after seeing
the comparison. It replays **both** programs against each input
puzzle, including the one that would be discarded. It writes the
shorter answer, favoring the first file on ties. A mismatch, missing
ID, illegal instruction or incomplete result stops the batch before
the output file is created. Output requires a new destination.
The selector expects all three inputs in matching strictly increasing
ID order, the five-column puzzle header and two-column program header.
It accepts examples or a full set of 1,000 scored IDs. It does not
consume the separate practice format.

Combining Stride and Mix used **7,180 instructions** on the 16
development puzzles and **9,745** on the other 20. The latter saved
238 by choosing Mix on rows 6, 14 and 16. This uses both searches
and was chosen after inspection, so it is an exploratory result.
The [fresh comparison](#charging-both-searches-to-one-budget)
below charges both searches to the same budget.

The runner builds the selector and checks the outputs after the five
individual strategies. To reuse the files from the preceding example
with the same `work` directory, run

```sh
src=examples/learn-elf-calculator
mkdir "$work/pair"
cp "$src/validation/choose.mkt" "$work/pair/main.mkt"
cp "$src/src/wire.mkt" "$src/src/replay.mkt" "$work/pair/"
sh toolchain/maintainer/reference-input.sh "$work/pair/main.mkt" "$work/input" bytes csv decimal fs -- replay wire > "$work/choose.input"
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$work/choose.input" > "$work/choose.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$work/choose.c" -o "$work/choose"
"$work/choose" "$work/holdout-input.csv" "$work/stride.csv" "$work/mix.csv" "$work/combined.csv"
"$work/elf" --check-example "$work/holdout-input.csv" "$work/combined.csv"
```

### Charging both searches to one budget

A separate [generator](validation/blind.mkt) supplied 24 fresh synthetic
puzzles after the two-file selector and solvers were frozen. Each of six
families contributes 312 targets over four sizes, 32, 64, 96 and 120.
Each also sees banks of 1, 6, 17 and 48 values and four limit profiles.
No complete target list repeated one in the earlier comparison files.
The CSV digest is
`09acc6781f095127455bce652d776f311ae0fa85bea3499e538504ca6eb9270c`.

| Family | Example numbers in variant order |
| --- | --- |
| Independent | 19,6,2,16 |
| Progressions | 8,24,23,14 |
| Products | 5,10,17,1 |
| Uneven sequences | 13,7,21,11 |
| Digits and scales | 3,20,12,18 |
| Mixtures | 4,15,9,22 |

Each row below charges the whole 24-puzzle batch to one 900-second
wall-clock allowance. Run Mix from scratch, run the other strategy
serially, then check both programs and select the shorter by puzzle.
Mix used 12,724 instructions and produced identical files every time.
Times are single measurements on a shared machine. No run reached
the cap. Separate verification after selection is outside the timer.

| Partner | Partner alone | With Mix | User CPU seconds | Elapsed seconds |
| --- | ---: | ---: | ---: | ---: |
| Stride | 12,449 | **12,448** | 18.45 | 25.06 |
| Scatter | 12,576 | 12,576 | 18.79 | 23.62 |
| Relay | 12,576 | 12,576 | 18.51 | 24.02 |

All 128 instructions of the difference between the paired strategies
came from example 24, seven interleaved progressions. Its count fell
from 333 to 205. Mix saved one instruction over Stride on example 8.
On example 15, Mix alone cost 871 against 723 for all three partners.
The other 21 rows tied across all four solvers. An older interpreter
replayed the nine answer files and supplied the per-puzzle scores.
The selector and current interpreter rejected a shortened answer.
This is a local comparison with little evidence for gains away from
progressions. There is no official score.

Run `sh examples/learn-prizes/check.sh elf-calculator` to reproduce
the CSV, the three serial pairs and the refusal checks. The runner
uses `timeout` if installed. The recorded run used it.

### Finding every step that covers half the targets

The [Span option](src/stride.mkt) widens the nomination range from
eight preceding targets to ⌊n/2⌋. For n distinct sorted targets,
suppose k pairs have the same positive difference. The k source
ranks are distinct and so are the k destination ranks. Their total
rank increase is bounded by the sum of the largest k ranks minus
the sum of the smallest k, or k(n−k). At least one pair thus has rank
increase at most n−k. For k ≥ n/2 this is at most ⌊n/2⌋. Consequently
Span nominates every step that can pass the cutoff, including ties.
The proof applies to detection within the same 16–128 target and
minimum-value limits. It gives no optimality guarantee on program
length. In the worst case Span counts more candidate differences.
Both versions keep the same dictionary budget and fallback.

The [diagnostic generator](validation/gaps.mkt) uses 48 targets,
the same six starting values and limit 10¹⁸. A step of
951,874,327,109,683 advances one period of the interleaved sequences.
A direct count of all 1,128 pairs per row checks the intended
multiplicities. Width 24 has exactly enough pairs. Width 25 just
misses the cutoff. The last control has no repeated difference.

| Width | Pairs at step | Stride | Span |
| ---: | ---: | ---: | ---: |
| 7 | 41 | 149 | 149 |
| 8 | 40 | 159 | 159 |
| 9 | 39 | 209 | 167 |
| 12 | 36 | 220 | 193 |
| 16 | 32 | 245 | 225 |
| 24 | 24 | 406 | 291 |
| 25 | 23 | 420 | 420 |
| Control | 0 | 435 | 435 |
| **Total** | | **2,243** | **2,039** |

The [runner](../learn-prizes/check.sh) compares `--example-stride`
and `--example-span` on the same generated file. The older interpreter
checked every row. The original solver also reproduced the Stride file.
The input SHA-256 is
`f884cb1d8343b8df519fd0b2787318dbf15fd2f8345d5ec1f877559fe77703e0`.
These examples deliberately isolate the rank threshold after inspecting
the earlier results. They do not estimate gains on competition data.
On the earlier 20 and 24 puzzles, Span reproduced the Stride files
byte for byte at 9,983 and 12,449 instructions respectively.
The same option is available as `--practice-span` and `--solve-span`
for authorized files.

## Joining several repeated differences

[Forest](src/forest.mkt) builds one graph on the sorted targets.
It considers lists of 16 through 128 targets with minimum above
4,096. From the positive differences with at least three occurrences
it keeps up to 32, in descending frequency and then increasing
difference. For each subset under consideration, a pair separated
by one to four multiples of a selected difference has an edge with
weight ten minus the number of steps. Visit edges by increasing
step count, adding one whenever it joins distinct components.
This gives a maximum-weight forest for that choice of differences.
The weight estimates avoided starts. It does not include the cost
of making a step or the value of a particular start.

Add the difference giving the greatest increase in weight, with
shortlist order breaking ties. Stop at an increase below 16 or
after four selections. Bridge stops after one. Require at least
five links and at least one per six targets. If these tests fail
or the solver cannot realize the forest, use Scatter. For each of
the eight dictionary settings in Learn order, [the generator](src/chain.mkt)
pins each step and chooses a root in each component, preferring
banked values and then the shortest plan found. It walks the tree
using addition and subtraction. Intermediate values stay between
the endpoints. Visiting the largest subtree last bounds the number
of pending parent registers by the integer part of log₂ of the
target count. Each earlier child has fewer than half its parent's
subtree vertices. There is also a bound of one plus the number of
branch vertices with degree at least three. Reserve the smaller
bound and cap the dictionary at 43. Check the emitted program,
rewrite and replay. Use `--example-forest` or `--example-bridge`
for synthetic batches. Both suffixes also work with `--practice`
and `--solve` for authorized files.

### A hidden comparison on competing differences

A separate generator author committed a [24-puzzle batch](validation/rivals.mkt)
before seeing any results. The solver, comparisons and budget were
frozen before seeing the generator or puzzles. Each family has
39, 58, 81 and 104 targets across four examples and covers all four
profiles for magnitude, bank size and limit. These are marginal
balances. The six families are competing strides, noisy interleaves,
rays with a common origin, grids with holes, unstructured draws and
irregular products. Every planted difference occurs at least
⌊n/6⌋ times. In the last two families no difference occurs more
than three times in a row of targets. The file has SHA-256
`3113edb1b0bac651ba6e0a9ab34aaf1f0fffdb73143f9a928c2f346e741a4cf8`.

Each strategy had 900 seconds for the file, including both runs and
selection for a serial pair. The single run times below exclude the
separate replay. Host contention varied. The equal ceiling permits
different amounts of work.

| Strategy | Instructions | Elapsed seconds |
| --- | ---: | ---: |
| Span | 7,975 | 9.67 |
| Forest | 7,015 | 7.94 |
| Bridge | 7,872 | 8.28 |
| Mix | 7,985 | 9.66 |
| Stride | 7,975 | 7.95 |
| Scatter | 7,985 | 12.33 |
| Forest with Mix | 6,962 | 20.73 |
| Span with Mix | 7,781 | 17.83 |
| Bridge with Mix | 7,546 | 19.31 |

Forest saved 960 instructions against Span, with 13 wins,
eight ties and three losses. The losses were on examples 4, 9 and
17. The extra Mix run saved a further 53 instructions. On earlier
examples available during development, Bridge and Forest scored
7,414 and 7,118 on the first 16, 10,053 and 8,511 on the next 20,
12,899 and 12,239 on the prior 24, and 1,899 each on the eight
targeted cases. Those are retrospective comparisons.

### Four probes per eligible puzzle

On another [independently generated batch](validation/order.mkt)
we froze the solver and primary comparison before inspecting the
35 puzzles. All 2,492 targets are distinct and disjoint from the
1,692 in the preceding batch. Five additive families cover broken
progressions, clusters, translated ratio pairs, repeated shapes
and uneven walks. Two controls use ratio pairs and product grids.
Each family includes 36, 52, 68, 88 and 112 targets and five
profiles each of bank, scale, limit and step size. The first five
families balance each pair of profiles. The input SHA-256 is
`4ac804b9ab8714962dc7eb91f05dad9ee10d60f712f335cf3bb0b0d0adf55466`.

The planner chose Forest on 25 puzzles. The ten controls all took
the identical Scatter fallback. For eligible rows the audit fails
if the selected settings give no program. The reference exhausted
the eight settings. All other arms tried four distinct settings
starting at zero. Shuffle used descending Fisher–Yates on settings
1 through 7 with state 42 plus the example number and multiplier
48,271 modulo 2,147,483,647. Learn uses the original features.
Width replaces the parity feature with the flag for the narrower
residue search used by the first two settings (14 versus 22). Each arm had 900
seconds. Times are one observation on a shared machine.

| Audit suffix | Zero-based order | Instructions | Elapsed seconds |
| --- | --- | ---: | ---: |
| forest | Learn, all eight | 9,082 | 14.77 |
| first | 0,1,2,3 | 9,127 | 10.14 |
| balanced | 0,5,3,4 | 9,132 | 10.99 |
| shuffle | 0 then shuffled | 9,146 | 8.17 |
| learn | Learn, four | 9,117 | 7.73 |
| width | Learn with the changed feature | 9,121 | 7.31 |

The primary comparison saved **15 instructions** for Learn over
balanced. Learn won nine, tied 22 and lost four. This small
difference on one synthetic batch does not show general superiority.
The eight-setting output matched the earlier Forest executable
byte for byte. The earlier interpreter accepted every answer and
rejected a truncated file in both experiments.

A shorter sweep sometimes wins. On example 2, the first four
settings retained setting 1 at 97 instructions and the final
rewrite reduced it to 95. The eight-setting sweep had already
found setting 5 at 96, so setting 1 never received that final
rewrite. In a follow-up, `--audit-finish` tried every setting in
index order, ran the bounded rewrite without an incumbent cutoff,
then polished and replayed each program independently. It used
**9,066** on these 35 puzzles and **6,997** on the preceding 24.
These results use extra work and both batches had already been
inspected. Test a policy that spends its last rewrite on a close
runner-up on new examples before changing the production solver.

The [runner](../learn-prizes/check.sh) regenerates both inputs,
runs all arms and checks the answers. To replay an individual
experiment, use a new file path in a private run directory.

```sh
./study --audit-learn order-input.csv new-learn.csv > new-learn.log
./study --check-example order-input.csv new-learn.csv
./study --audit-finish order-input.csv new-finish.csv > new-finish.log
./study --check-example order-input.csv new-finish.csv
```

Each `row` record gives the example number, probe count, sequence
of **one-based** digits, step count, link count and final cost.
Each `probe` record in Finish gives the example number, one-based
probe, raw cost, bounded rewrite cost and polished cost. A failed
construction receives 4,097. No audit flag accepts scored IDs.
All results here are synthetic.

## Learning which programs to rewrite

In a new [private synthetic batch](validation/refine.mkt), changing
the edges of the graph saved 709 instructions. Predicting which
second program to rewrite changed four choices and saved zero.
These comparisons use all 48 puzzles, including the twelve that
used Scatter in every arm. The solver, comparisons and input digest
were fixed before inspecting the puzzles.

The six sizes are 40, 56, 76, 84, 100 and 116 targets. Each occurs
once in each of eight families, with varying initial banks and
limits. The families use separated runs, wrapped progressions,
additive cubes with holes, scaled copies with noise, quadratic
pairs, mixed products and pairs, products alone and unstructured
values. The final two serve as controls. The 3,776 distinct targets
are separate from the previous ordering and competing-gap batches.

**Rewrite selection.** On eligible puzzles, each of the first five
arms runs the same eight settings through a bounded rewrite. Finish
applies the final rewrite to all. Once refines just the shortest,
breaking ties by setting. Two, Draw and Predict make one more choice.
Two takes the next shortest. Draw samples another setting with a
fixed seed derived from the ID. [Predict](src/finalists.mkt) uses
Makoto Learn on the savings of settings already selected, including
the first selection on the current puzzle. It subtracts the nearest
observed saving, capped at six, from each remaining length. Its
features are bounded length, first rewrite saving, multiplication
and division counts, number of components and setting parity. The
scales are 500, 16, 160, 60, 64 and 3. Graphs exceeding the respective
1,024 and 2,048 node limits retain their previous program.

**Multiplicative edges.** [Orbit](src/forest.mkt) supplements up
to 32 differences with up to 24 frequent reduced ratios. A ratio
must occur at least three times and have numerator at most 64.
At most four operands stay pinned. A nonintegral step divides
exactly before multiplying, including when reversing the direction.
It costs two instructions per hop. Integer ratios and differences
cost one. Edges cost at most four. Orbit rewrites all eight
candidates and Orbit-Two takes the two shortest.

| Arm | Final rewrites on forests | Instructions | Wall seconds |
|---|---:|---:|---:|
| Finish | 288 | 16,249 | 30.33 |
| Once | 36 | 16,292 | 15.54 |
| Two | 72 | 16,277 | 18.08 |
| Draw | 72 | 16,280 | 14.97 |
| Predict | 72 | 16,277 | 16.04 |
| Orbit | 288 | 15,540 | 14.15 |
| Orbit-Two | 72 | 15,546 | 15.17 |

These are single sequential timings on a shared host with a
900-second ceiling per arm. The arms differ in work. Orbit beat
Finish on the six scaled-copy puzzles and tied on 42. Those six
used **integer** multipliers. Orbit-Two lost six instructions on
three puzzles combined. Predict tied Two on all 48. The separate
[trace checker](validation/trace.mkt) checks 2,352 probe and row
records, including agreement of selected costs with the full runs.
It can only check feasibility of the second prediction because the
trace omits operation counts. A separate rebuild reproduced the full
Predict and Orbit logs and program files byte for byte.

### Fractional ratios and near misses

A [second generator](validation/fraction.mkt) tested the unchanged
solver on 24 puzzles with 1,248 distinct targets. Each family has
six rates, 3/2, 5/4, 11/7, 17/5, 43/29 and 64/63. The families
contain exact scaled pairs, geometric chains of length four,
pairs with one perturbed image and pairs with both images perturbed.
The last family has no reduced ratio with numerator at most 64.
It tests whether near matches introduce spurious edges.

| Arm | Instructions | Wall seconds |
|---|---:|---:|
| Finish | 6,968 | 1.83 |
| Orbit | 6,156 | 1.43 |
| Orbit-Two | 6,159 | 1.17 |

Orbit won 14, tied six and lost four to Finish. All six controls
tied. All four losses occurred on geometric chains. The two-choice
variant tied Orbit except for a three-instruction regression on
puzzle 20. **After seeing the results**, using the existing
[two-file selector](validation/choose.mkt) to take the shorter
verified program from Finish and Orbit gave 6,099. It pays for
both searches. These 24 examples supplied the training data for
the [limited second search](#which-puzzles-merit-a-second-search).

### Reproducing the two batches

Run `sh examples/learn-prizes/check.sh elf-calculator` from the
repository root with the self-hosted compiler. The extended run
generates both inputs, runs each arm, checks the traces and rejects
a changed trace and truncated outputs. Inspect `refine-summary.txt`
and `fraction-rows.tsv` (Finish, Orbit, Orbit-Two in ID order).
For one file use `--example-orbit INPUT OUTPUT` followed by
`--check-example INPUT OUTPUT`. The prior edition also replayed
all seven and three program files and the extra selected file.
Neither batch uses official puzzles or establishes eligibility.

## Which puzzles merit a second search?

The [next batch](validation/quarter.mkt) contained 64 puzzles with
4,320 distinct targets across eight families. We fixed the input
digest, solver, rankings and comparisons before inspecting the puzzles.
All strategies shared one Orbit run on all 64. Each picked **16**
puzzles before seeing any Finish results on this batch, then ran
Finish on those 16. We kept the shorter verified program, preferring
Orbit on ties.

The [selector](validation/budget.mkt) used Makoto Learn to predict
the saving from Finish, with losses recorded as zero. Its nearest
neighbor came from the 24 fractional puzzles. Features measured
ratio frequencies, chain density, denominator, program length and
division count per target, target count and maximum digit count.
Chains ranked by the percentage of targets with both a predecessor
and a successor under the most frequent noninteger ratio. Only
reduced ratios with numerator at most 64 and at least three pairs
qualified. Learn broke ties by Chains. All final ties favored lower IDs.

| Ranking | Puzzles improved | Total instructions | Seconds for 16 Finish searches |
|---|---:|---:|---:|
| Learn | 2 | 24,155 | 1.48 |
| Chains | 2 | 24,155 | 1.51 |
| Longest Orbit program | 0 | 24,258 | 6.46 |
| Shuffle, seed 914173 | 3 | 24,086 | 2.50 |

Orbit alone used 24,258 instructions in 6.33 seconds. These single
timings on a shared host show that matching search counts left
substantial differences in elapsed time. Learn and Chains selected
exactly the same 16 puzzles. One random draw beat both.

Running Finish on **all** 64 took 10.42 seconds and 26,751
instructions. Taking the shorter result on each puzzle after both
full searches gave 23,863. All eight wins over Orbit came from a
single family where four additive offsets compete with a ratio
linking two centers. The ratio can displace useful offsets from the
four reserved registers.

## Choosing a graph before generating programs

[Scout](src/forest.mkt) uses that observation to choose between the
additive and mixed forests. It sums ten minus the cost of each edge
and takes the larger estimate, favoring the mixed forest on ties.
It can spend extra time building graphs but runs just one sweep of
up to eight probes on the chosen forest. If neither graph qualifies,
it uses Scatter.

The 64 puzzles above are now development data. Scout matched the
two-search total of 23,863 there. On the earlier fractional puzzles
it matched Orbit at 6,156, missing the 6,099 available from running
both searches. The graph estimate can miss real program savings.

We froze Scout and the comparisons before inspecting the [next 56
puzzles](validation/contest.mkt) or their generator. They contain
3,624 distinct targets. Six families combine offsets, integer scales
and fractional ratios. The remaining 14 puzzles include seven with
translations alone and seven with no repeated difference.

| Solver | Instructions | Wall seconds |
|---|---:|---:|
| Orbit | 16,772 | 5.39 |
| Finish | 19,253 | 5.52 |
| Scout | 16,758 | 5.17 |

Scout's output matched the file obtained by choosing the shorter
verified program from both full runs, byte for byte. It tied Orbit
on 55 puzzles. Only `example_0006`, with quadratic roots and
perturbed translated values, improved from 339 to 325. A single
win and one timing per solver give little evidence of a general
advantage. The previous solver also replayed all three files.

The extended `sh examples/learn-prizes/check.sh elf-calculator` run
uses `quarter-*` for the selection experiment and `contest-*` for
the new Scout comparison. For a local example file, run
`--example-scout INPUT OUTPUT` then `--check-example INPUT OUTPUT`.
Use `--audit-scout` for a trace. The corresponding modes for
authorized practice and scored files are `--practice-scout` and
`--solve-scout`. Both experiments used private synthetic puzzles.
No leaderboard score or prize eligibility follows from these totals.

## Testing one channel change before generation

[Pivot](src/forest.mkt) starts from Scout's choice. Try removing
one selected channel at a time and greedily add a replacement.
If replacing a two-register ratio with a one-register channel frees
a register, also test each available difference in the free slot.
Retain a strict improvement in the estimated graph value. A tie
preserves the original choice. Generate programs in just one sweep
of up to eight probes using the usual rewrites and fallback. The
extra graph work matters when comparing time budgets.

| Synthetic batch | Role | Orbit | Scout | Pivot |
|---|---|---:|---:|---:|
| Fraction | Development | 6,156 | 6,156 | 6,156 |
| Refine | Development | 15,540 | — | 15,535 |
| Quarter | Development | 24,258 | 23,863 | 23,786 |
| Contest | Development | 16,772 | 16,758 | 16,713 |
| [Reserve](validation/reserve.mkt) | Withheld, 80 puzzles | 23,938 | 23,938 | 23,938 |
| [Fresh](FRESH.md) | Stress test, 48 puzzles | 12,540 | 12,497 | 12,497 |

Lower totals mean shorter checked programs. Contest was withheld for
Scout and became development data for Pivot. The gains there and on
Quarter **did not recur** on the two new batches. Pivot and Scout
emitted identical files on both. On Fresh they beat Orbit eight times
and lost once. On puzzle 3 Orbit used two channels for 16 links and
finished at 297 instructions. The other two used four channels for
16 links and finished at 306. Generation settings differed too.
Test a penalty for opening additional channels on new batches,
retaining puzzle 3 as a regression case.

### A second search on twenty of eighty

The Reserve design and source inputs were frozen before inspecting
the withheld generator or examples. It uses 5,200 distinct targets
in eight families including translated and scaled values, disturbed
chains, near-ceiling targets, additive cubes and scattered controls.
Each row has 48 registers. Orbit, Scout and Pivot returned identical
programs. Finish used 28,316 instructions. Even choosing the shorter
of Scout and Finish on every row after both full searches cost 23,938.

Before the Finish run, select 20 rows using Learn trained on the 24
Fraction rows, chain frequency, Scout length and 16 seeded shuffles
(914173 + 104729j for j from 0 to 15). This is an equal allocation
of extra results. Compute times can differ. Extract only those rows
for each method from the independent Finish searches, keeping Scout
on ties. A separate run on Learn's 20 rows reproduced its extracted
file. All 19 merged programs replayed at 23,938. These rows offer no
way to distinguish the policies. A future routing test needs solvers
with complementary wins. Truncated, mismatched and surplus answer
sets were rejected.

### Replay

Run `sh examples/learn-prizes/check.sh elf-calculator` after building
the self-hosted seed. The extended run writes `reserve-*`, `fresh-*`
and the development comparisons. For a single example batch use
`--example-pivot INPUT OUTPUT` followed by `--check-example INPUT OUTPUT`.
Use `--audit-pivot` for a trace. The corresponding modes for authorized
practice and scored files are `--practice-pivot` and `--solve-pivot`.
The results above concern local synthetic examples only.

## How it works

[Search](src/search.mkt) asks the self-hosted [Learn pool](../../toolchain/learn/pool.mkt)
for a radix, a reuse policy and ascending or descending target order.
[Construction](src/chain.mkt) tries a one-instruction calculation first.
It then decomposes an unmet target backwards, reserving operands until
the target is complete. Policy 0 uses fixed radix digits. Policy 1 also reuses
available factors and differences. Policy 2 allows small signed corrections
after a multiplication. A backward pass discards writes that contribute
to no first target occurrence.

The file solver follows the original search with up to 20 more settings
using arbitrary cached corrections and exact integer square roots.
[Helper selection](src/reuse.mkt) considers common divisors of consecutive
targets and frequent differences between targets one or two positions apart.
The first 128 targets propose constants and the whole row determines their
support. Each of up to three selected constants gets its own 20 settings.
The solver constructs the constant from the starting values, reserves its
register, and counts every instruction needed to use it.

The [dictionary](src/chain.mkt) reserves up to 44 registers for small
integers and distinct products of those integers. At least four registers
remain available for intermediate values. The [beam search](src/window.mkt)
works backwards from each target, retaining up to 16 residuals per
instruction count through depth 32. Exact multiplication costs one step.
A multiplication followed by a signed correction costs two. A rounded-up
product is allowed only if the intermediate fits the puzzle limit.
The search reconstructs the selected path from its operands. Dictionary
setup counts toward the score after removal of unused writes. The width
and depth bounds can exclude shorter programs.

The [interpreter](src/replay.mkt) starts afresh for every completed program.
It checks all 48 registers, both operands before any overwrite, positivity,
the per-puzzle limit, exact division, all targets and all instructions.
Exhausting the 4,096-instruction construction buffer costs 4,097 in the
search and cannot produce a winning program. A replay failure aborts the
search. These are executable checks with the self-hosted seed.

## Local CSV files

Only use inputs you are authorized to use under the
[competition rules](https://www.kaggle.com/competitions/santa-2026/rules).
Keep data and generated programs private. The tool has no submission step.

```sh
umask 077
"$work/elf" --practice /private/path/practice_puzzles.csv "$work/practice.csv"
"$work/elf" --check-practice /private/path/practice_puzzles.csv "$work/practice.csv"
"$work/elf" --solve /private/path/puzzles.csv "$work/programs.csv"
"$work/elf" --replay /private/path/puzzles.csv "$work/programs.csv"
```

File mode keeps the shortest verified program across up to 156 settings.
It skips further sweeps when the missing-target lower bound is met.
The binary first probe remains available if later attempts exceed the limit.
One [synthetic regression](src/search.mkt) used 76 instructions after 24
probes, 69 after the original 60 settings and 55 with the extended solver.

The standard input header is `id,starting_values,targets,value_limit,registers`.
Targets must be strictly increasing. Output uses `id,program`. For each mode,
the two files must have the same unique IDs, in any row order.

| Mode | Required IDs | Puzzle columns |
| --- | --- | --- |
| `--solve` and `--replay` | All 1,000 from `scored_0001` to `scored_1000` | Standard header |
| `--practice` and `--check-practice` | All 200 from `practice_0001` to `practice_0200` | Standard fields plus `family`, `design_tier`, `lower_bound`, in any order |
| `--example` and `--check-example` | A nonempty subset of `example_0001` to `example_1000` | Standard header |

The reader validates the practice family and difficulty labels and recomputes
the lower bound. Practice metadata has no effect on candidate selection.

[Batch processing](src/batch.mkt) replays the serialized bytes in memory
and recomputes the total before creating a fresh output file. A preexisting
path is refused. The [JSON reader](src/wire.mkt) accepts literal operators and unpadded decimal
register indices, with optional JSON whitespace. Program cells are limited
to 131,072 bytes. Input and answer files are limited to 16 MiB and 256 MiB
respectively. The solver may exhaust its budget on a valid puzzle.

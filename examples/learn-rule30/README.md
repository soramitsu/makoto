# Rule 30 center column

Start from one live cell on an infinite zero background and apply
new = left XOR (center OR right). Let c(t) be the center cell at time t.
Is c eventually periodic, and does its density of ones tend to 1/2? **Both
questions remain open.** This study computes c(0) through c(65535) and
separates finite observations from a [counting bound](strip/README.md)
for arbitrary rows with an alternating center.

- **Evolution.** Every cell outside [-t,t] is zero at time t, so an array over
  [-65535,65535] has no boundary effect. The [packed version](src/evolve.mkt)
  asserts this at every step. A separate cell-by-cell version uses the table
  of the number 30. Both give the same center through time 2047 and the same
  complete row at time 2047. A third calculation shifts the origin with the
  left edge, traverses the words in reverse, and checks the four live
  neighborhoods separately. It agrees at all 65,536 center cells. Tests
  corrupt the last cell and a word boundary in a smaller instance.
- **Periods.** For each p the [period check](src/period.mkt) finds the last t
  with c(t) != c(t+p). An eventual period p can only start after that t.
- **Block rules.** Cut time into blocks of s cells. [Rule (s,r,d)](src/family.mkt)
  says that cell r of a block equals the cell d later, or for d = 0 that it is
  alive. There are 34,320 rules with s <= 32, r < s and d <= 64. Exceptions
  are counted in 1,000 blocks, so about 500 means no regularity. Training
  uses cells below 32768 and picks the rule or its negation. The holdout
  keeps that choice and uses only later cells.
- **Learn.** The [search](src/search.mkt) calls `pool::next` 64 times on each
  of 16 disjoint pools of 1,024 rules. It sees s, r, d, d mod s and the
  training counts it has measured.

## Results

There are 16525 ones in the first 32768 cells and 32877 in all 65536, which is
218 more ones than zeros. The largest difference is 419, at prefix 24979.

| Periods up to | Any such period starts at t >= | Longest agreement reaching the end |
| ---: | ---: | --- |
| 64 | 65469 | 7 comparisons, p = 37 |
| 1024 | 64511 | 14 comparisons, p = 136 |
| 32768 | 32768 | 18 comparisons, p = 25545 |

If an eventual period p at most 32,768 begins at m, then m + p is at
least 65,518. Otherwise the final 19 or more comparisons would agree.
The [prize](https://rule30prize.org/) requires settling the infinite case.

| Block rules on Rule 30 | Training exceptions | Holdout exceptions |
| --- | ---: | ---: |
| Best of all 34,320, (15,6,28) | 426 | 503 |
| Best 110 in training, mean | 448.69 | 501.28 |
| Whole family, mean | 487.49 | 499.84 |
| Learn, mean of 16 pools | 459.43 | 495.25 |
| Shuffled order, mean of 16 pools | 460.87 | 497.12 |

**The regularities vanish on the holdout.** 19,380 rules had fewer exceptions
there than the training winner, and only 48 of the best 110 stayed below 500.
The output row labelled `holdout_extreme` is exploratory. Selection used
the holdout itself and the distance from 500 in either direction. Its 563
exceptions count the sign fixed during training.

**Learn was no better than random order on Rule 30.** It had 10 wins, 1 tie and
5 losses against one shuffled order, and 738, 87 and 775 against 100 more
orders per pool. On a planted wave where every rule with d = 37 is exact, it
found an exact rule in 12 pools and the shuffled order in 8.

An earlier run used pools of 2,145 rules, reduced afterwards to save time.
Learn had 7 wins, 1 tie and 8 losses there on Rule 30, and lost to the
shuffled order on the wave with 2, 10 and 4. Neither run shows a reliable
advantage. The holdout conclusion rests on the exhaustive scan, not on Learn.

## Alternating center starting with zero

[Condrey's result on a constant trace](https://arxiv.org/abs/2609.09431)
rules out period one for any nonzero finite seed. The
[period-two research notes](https://www.wolframcollatzmahler.com/mathematicians.html)
motivate checking an alternating center instead. Here the starting row
can be any row with a zero at the center. A nonconstant period-two tail
could always be shifted by at most one step to start in this phase.

**If the first 64 center cells alternate starting with zero, there must
be a live cell at distance at least 52 and at most 63 to the left in
the starting row.** This is a finite computational implication. For the
prize seed, a long alternating tail could start much later, with a much
wider starting row.

To see what the [calculation](src/alternating.mkt) checks, write R, C
and L for three adjacent columns. The update rule gives
`L(t) = C(t+1) XOR (C(t) OR R(t))`. Knowing C and R determines the
column to their left with one fewer time step. With C equal to 0101…,
the odd-time values of R drop out of this first equation. Repeating
the calculation fixes the first 63 cells to the left at time zero.

The 32 even-time values of R have no consecutive ones. A one persists
for the following step when the center is zero, then the center is
one and forces R to zero. Enumerating the 5,702,887 words satisfying
that restriction alone gives a minimum required left radius of 43.
For a stronger necessary condition, keep a set of possible configurations
of cells 1 through 6. Start with all 64. Filter by each even-time value
of R and advance twice, allowing all four possible pairs of bits at cell
7. Every genuine right half has a path in this calculation. Allowing
arbitrary boundary bits can introduce extra paths. We count distinct
words, irrespective of how many paths realize them.

| Center length | Words retained by six cells | Minimum forced left radius |
| ---: | ---: | ---: |
| 16 | 36 | 8 |
| 32 | 439 | 20 |
| 48 | 5,032 | 38 |
| 64 | 58,098 | 52 |

The 52 bound concerns all right halves. It need not be attainable.
A [second implementation](audit/main.mkt) works backwards through sets
of states compatible with a suffix. It uses the eight-entry rule table
and tries the two possible left neighbors at each step. It reproduced
all eight six-cell counts and minima. Tracking ten cells instead of six
leaves 10,950 words of length 32, still with minimum left radius 52.
The last three columns in its output give the number of words, minimum
radius and number attaining that minimum in the relaxed model.

Separately, with the entire starting row supported in [−w,w], we can
enumerate every initial right half, evolve it against the prescribed
center, and truncate the required left half at w cells. The first
required one omitted at distance d forces the first mismatch at time
d. Any earlier disagreement on the left shortens the prefix. No maximum
in the table below reached the 64-cell cutoff.

| w | Maximum alternating length | Left mask | Right mask |
| ---: | ---: | ---: | ---: |
| 4 | 7 | 1 | 0 |
| 8 | 15 | 129 | 32 |
| 12 | 17 | 129 | 288 |
| 16 | 26 | 33,045 | 516 |
| 20 | 35 | 857,638 | 17 |

Bit zero in each mask is the nearest neighbor. Forward evolution with
no forced center checks every reported maximizer. Tests compare all
left and right masks through radius six, flip every reconstructed bit
in one example, and check that the state calculation retains the traces
of 4,096 actual right halves. A useful next target is a bound growing
with the trace length by a proved recurrence. This calculation gives no
such recurrence.

## Longer alternating traces

The [independent strip checker](strip/README.md) gives an all-length
upper bound on the number of compatible initial left strings.
[Widening and replay](actual/README.md) reduce the 129-bit bound to
190,693 and establish exact left radii of 114 and 173 for lengths
129 and 193. The minimum live counts are 18 and 28, respectively.
The longer notes include witnesses and the seven-cell construction.

## Reproduce

Run from the repository root with output paths that do not exist yet. The
tests print nothing on success. The study took 2.7 seconds of CPU time.

```sh
mkdir -p target/learn-prizes
sh examples/learn-prizes/build.sh rule30 target/learn-prizes/rule30-tests tests
target/learn-prizes/rule30-tests
sh examples/learn-prizes/build.sh rule30 target/learn-prizes/rule30-study
target/learn-prizes/rule30-study
target/learn-prizes/rule30-study --alternating
```

The independent audit has no library dependencies. Its seed input is
the single Makoto file. Use these commands to rebuild and check it.

```sh
work=$(mktemp -d)
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < examples/learn-rule30/audit/main.mkt > "$work/audit.c"
cc -std=c11 -O2 -DMAKOTO_TEST "$work/audit.c" -o "$work/tests"
"$work/tests"
cc -std=c11 -O2 "$work/audit.c" -o "$work/audit"
"$work/audit"
```

## Limits

A finite prefix decides neither question. A period could start later or be
longer than 32768, and the density could still drift. The block rules are one
small family, many share cells, and the counts are not a statistical test.
Nothing here is a formal proof.

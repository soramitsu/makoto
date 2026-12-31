# Searching for elementary Collatz descent lemmas

**The cost of computing features changes the result.** Counting odd steps
won when every method had 32 probes. At equal shortcut-map budgets, Learn
with two cheap features and a simple ranking by trailing ones both found
the hardest class in 61 of 64 pools. These finite checks leave the
convergence of arbitrary trajectories open.

Let `T(n) = n/2` for even `n` and `(3n+1)/2` for odd `n`. The first `j`
parities of `n = 2^j*m + r` do not depend on `m`, so with `a` odd steps
`T^j(n) = 3^a*m + T^j(r)`. If `3^a < 2^j` this lies below `n` for every `m`
from an exact threshold, computed in [descent.mkt](src/descent.mkt). For
example `T^4(16m+3) = 9m+2`. These stopping-time lemmas are classical.

| `k` | Classes mod `2^k` | Lemmas with first index `k` | Survivors |
| ---: | ---: | ---: | ---: |
| 4 | 16 | 1 | 3 |
| 8 | 256 | 7 | 19 |
| 12 | 4,096 | 30 | 226 |
| 16 | 65,536 | 476 | 2,114 |

Survivors have no lemma within `k` steps. For every `k` up to 16 the count
matches a separate count of parity words. Of the 791 lemmas with index at
most 16, only the classes of 0 and 1 need `m >= 1`.

## The search

The rows are the 8,192 integers 3 mod 4 below `2^15`, and a larger first
index `j` means a harder class. Four seeded partitions each give 16 pools
of 512. [Learn](../../toolchain/learn/pool.mkt) measures 32 rows per pool
from three features: trailing ones, binary digit sum and odd steps among
the first 8. The controls measure the first 32 shuffled rows, or the top 32
by one feature. The pools reuse integers across partitions, so the 64
comparisons are not independent.

On the holdout, each method ranks 512 integers from `[2^15, 2^16)`, none
congruent modulo `2^15` to a row of the searched pool. The last column
counts integers with `j > 16` in the top 51, over 3,264 picks. For the
shuffled control it uses Learn's predictor on the shuffled measurements.
The four partitions reuse the same 8,192 holdout integers, giving 32,768
appearances. The comparison fixes the number of full probes. Computing
the prefix feature also costs eight shortcut steps per candidate, which
matters when comparing elapsed work to shuffling or counting trailing ones.

| Policy | Mean best `j` | Pools at the maximum | Learn wins, ties, losses | Holdout |
| --- | ---: | ---: | ---: | ---: |
| Learn | 63.1 | 14 of 64 | | 1,625 |
| Shuffled | 47.4 | 5 | 47, 5, 12 | 1,460 |
| Trailing ones | 65.2 | 23 | 19, 19, 26 | 1,600 |
| Odd steps in 8 | 69.8 | 27 | 9, 21, 34 | 2,129 |

The whole-pool mean is 77.3. Unranked holdout picks give 431.

The rule about residues modulo `2^15` was added after a first run whose
holdout could contain them. That run gave Learn 1,576 and trailing ones
1,601, the opposite order, so treat those two as equal on the holdout.

The [one-run lemma](src/block.mkt) was derived by hand, not found by Learn.
Write `n = 2^s*m - 1` with `m` odd, let `v` count the trailing zeros of
`3^s*m - 1` and let `j` be least with `2^j > 3^s`. For `n > 1` and
`s <= 75`, the first descent is at `j` if `s + v >= j` and later than
`s + v` otherwise. It held for all 8,192 integers 3 mod 4 in
`[2^15, 2^16)` and 8,192 seeded ones below `2^60`, fixing `j` for 3,501
and 3,500 of them.

## Equal work

[The second experiment](src/work.mkt) charges each call to the shortcut
map, including the eight calls per row that produce the parity feature.
Each policy spends 4,608 calls on each of the same 64 pools. Precomputing
all prefixes costs 4,096 calls. Those policies keep every completed result
from the prefix pass and resume the unfinished rows from step eight.
Learn ranks the remaining rows using only completed probes. A partial
final probe costs work and earns no credit. The original map independently
checks the winning certificates. The whole-pool maximum and those audits
are computed separately and are never shown to the selector.

| Selection | Shortcut evaluations | Finished rows | Sum of best indices | Pools at maximum |
| --- | ---: | ---: | ---: | ---: |
| Learn with parity feature | 294,912 | 25,106 | 4,103 | 15 |
| Shuffled | 294,912 | 29,759 | 4,880 | 57 |
| Trailing ones | 294,912 | 28,417 | 4,935 | 61 |
| Odd steps in eight | 294,912 | 24,753 | 4,376 | 21 |
| Cached prefixes then shuffle | 294,912 | 25,621 | 4,220 | 19 |
| Learn with trailing ones and digit sum | 294,912 | 28,389 | 4,929 | 61 |

The two-feature version was added after seeing how expensive prefix
features were. Its result is exploratory. The totals measure map calls
only. Feature arithmetic, sorting, Learn's distance calculations and
verification have different CPU costs. Shuffling already reaches the
maximum frequently because this budget covers most of the rows. Repeat
on a new range and compare cheaper policies at much smaller budgets.

## Reproduce

```sh
work=$(mktemp -d)
sh examples/learn-prizes/build.sh collatz "$work/tests" tests && "$work/tests"
sh examples/learn-prizes/build.sh collatz "$work/study" && "$work/study"
"$work/study" --work
```

The tests exit 0 without output. The study takes about 2 seconds of CPU.
[walk.mkt](src/walk.mkt) replays lemmas on the original map `n/2`, `3n+1`
in checked `u128`. Overflow, the step cap and a zero input are separate
results that never count as a descent. It confirmed 2,373 members of the
791 lemmas and 192 members of Learn's winners.

## Limits

The search stops at `j = 126`. The integer 35,655 has no lemma by then and
is reported as open. The budget, features and pool size were set once, and
other choices could change the comparison. Classes survive at every modulus
checked. Covering more of them would not bound an arbitrary trajectory.

# Heesch depth and search budget

The [goal](https://epoch.ai/frontiermath/open-problems/heesch-number)
requires a seven-layer witness and finiteness. All counts here are over
connected, unmarked, grid-aligned polyhexes up to rotations and reflections.
The census visits 1,448 free eight-cell shapes. Thirteen have holes, and
1,047 have periodic tiling certificates under the configured tests.
That leaves 388 candidates. This is a retrospective comparison after
classification, so the counts exclude the cost of screening out tilers.

The ordinary run uses up to 3,000 steps per target depth through seven
cells and 500 for eight- and nine-cell shapes. The `--deep` run uses 4,000
and 1,000 respectively. At eight cells the deeper run found 58 exact zeros,
96 exact ones, one exact two and 233 unresolved shapes. It certified two
layers for another eight of the unresolved shapes. The exact counts depend
on correct exhaustion. Limits provide only lower bounds.

| Run | Eight-cell candidates reaching two | Learn mean probes | Shuffle mean probes | Compact-first mean probes |
| --- | ---: | ---: | ---: | ---: |
| Ordinary | 1 | 116.7 | 167.3 | 49.5 |
| Deeper | 9 | 34.4 | 35.8 | 35.3 |

The means use 32 deterministic shuffles and measure the probes to find
any best checked depth. In the deeper run compact-first found one within
64 probes in all 32 shuffles, compared with 28 for Learn and 31 for shuffle.

At nine cells the study grows the 16 best parents by one neighboring cell.
It breaks ties by compactness then list order. Each policy gets 48 probes.

| Budget | Eligible children | Method | First two-layer patch | Tilers | Exhausted | Limited |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| Ordinary | 138 | Learn | 38 | 13 | 19 | 16 |
| Ordinary | 138 | Shuffle | 35 | 11 | 17 | 20 |
| Deeper | 171 | Learn | 8 | 10 | 32 | 6 |
| Deeper | 171 | Shuffle | 12 | 6 | 35 | 7 |

The two policies reported the same shape in the ordinary run and different
shapes in the deeper run. Neither found a seven-corona candidate. The
sibling sets differ between budgets, so the comparison cannot isolate
the effect of search depth alone. An earlier version grew only parents
at the maximum observed depth and had smaller pools of 11 and 122.

Further work should prioritize unresolved cases, independently certify
non-extension and compare the small-size census to
[Kaplan's published tables](https://cs.uwaterloo.ca/~csk/heesch/unmarked.pdf).
A depth-seven cap cannot establish that an eighth layer is impossible.

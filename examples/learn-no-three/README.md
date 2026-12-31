# Makoto Learn and no-three-in-line grids

The [prize question](https://rstation.ai/problems/no_three_in_line) asks
for more than 1.8n points in an n by n integer grid, with no three on a
line of any slope, for arbitrarily large n. Rows alone
limit every set to 2n. **This study found no such family.** Its best
formula stays below 1.5n, and no set at any held-out size reached 1.8n.

## What was searched

Take a prime p, set n = 2p and split the grid into four p by p tiles. Each
tile holds the p-1 points of its own curve (x+a)(y+b) = k (mod p). The
offsets a and b are multiples of 1/2 from -3/2 to 3/2 and k is -4..-1 or
1..4, so one list of twelve parameters defines a set at every prime. The
4(p-1) starting points are close to 2n, but many of them are in line.

- **Kept** is the size after deletion. The point in the most collinear
  triples goes first, then any deleted point that fits again is restored.
- **Filled** adds every other grid point that completes no triple, in row
  order. It is a separate finite search at each n and gives no formula.

Rows were chosen on p = 11, 13, 17 and 19 only. The twelve held-out primes
run from 23 to 199, so n goes up to 398. [The search](src/plane.mkt)
compares integer cross products. [A separate checker](src/check.mkt) tests
bounds, duplicates and reduced directions on every reported set.

## One curve in all four tiles

A line meets xy = k (mod p) in at most two residue classes. Three points in
line must therefore include two that agree mod p, and inside this grid that
forces slope 1 or -1 (rows and columns hold at most two points). Take the
classes on one slope 1 residue line in pairs. Of the eight points in a pair,
at most six can stay. At most two classes on slope 1 lines are unpaired, and
those keep at most four points each. So at most 3(p-1)+2 = 1.5n-1 points
survive for any offsets and any k. This is a written argument, not a
machine-checked proof.

Offsets matter. [An exact matching](src/pairing.mkt) gives the largest
valid subset over all p²(p-1) choices of a, b and k mod p:

| p | n | Curves | Best, a = b = 0 | Best, all offsets | Bound 3(p-1)+2 |
| --- | --- | --- | --- | --- | --- |
| 11 | 22 | 1,210 | 22 | 30 | 32 |
| 13 | 26 | 2,028 | 28 | 36 | 38 |
| 17 | 34 | 4,624 | 36 | 48 | 50 |
| 19 | 38 | 6,498 | 38 | 54 | 56 |

Without an offset the curve gives about n points. The half-period offset
x(y+1/2) = 1 gives exactly 3(p-1) = 1.5n-3 at these primes and at all twelve
held-out primes. [Epoch AI](https://epoch.ai/frontiermath/open-problems/no-three-in-line)
describes the classical asymptotic construction of Hall, Jackson, Sudbery
and Wild. The local checker uses zero-based coordinates. The official
interface requires one-based coordinates and a separate Python entry point.

## Search results

Each of 16 seeded pools has 256 parameter rows. The learner and uniform
sampling without replacement each measured 64. Cost is the number of points
short of 2n, summed over the four training primes.

| Pool | Learner total | Random total | Pool minimum total | Learner lower, equal, higher |
| --- | --- | --- | --- | --- |
| Mixed | 1,160 | 1,162 | 1,152 | 1, 14, 1 |
| Four distinct curves | 1,415 | 1,403 | 1,386 | 4, 4, 8 |

**The learner had no advantage here.** Mixed pools include repeated curves,
and both policies usually found one with cost 72, the value for 3(p-1)
points at each prime. Among all 4,096 mixed rows, the lowest cost was 72 for
one repeated curve, 88 for two curves on diagonal tile pairs, 76 for two
curves on row pairs and 85 for other arrangements. The lowest cost with four
distinct curves was 84. No row beat the repeated curve on training cost.

Held-out sizes, as a multiple of n:

| p | n | Half-shift curve | Mixed, kept | Mixed, filled | Distinct, kept | Distinct, filled | Fill only |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 23 | 46 | 1.434 | 1.434 | 1.478 | 1.195 | 1.543 | 1.369 |
| 43 | 86 | 1.465 | 1.465 | 1.546 | 1.127 | 1.511 | 1.360 |
| 101 | 202 | 1.485 | 1.485 | 1.549 | 1.079 | 1.445 | 1.366 |
| 199 | 398 | 1.492 | 1.492 | 1.527 | 1.000 | 1.444 | 1.389 |

These are the rows chosen by the learner. The full output also has the
random choice and the other eight primes. The mixed row is one repeated
curve with a half offset, so its ratio rises toward 1.5 and cannot pass it.
Four distinct curves create triples in many directions, and their ratio
falls as n grows. In this policy comparison the largest filled ratio was
1.554, from the random mixed choice at p = 101.

## Row pairs against a fixed half shift

The optional `--row-pairs` run revisits the same 16 mixed pools. Of the
1,036 rows with two different curves repeated across the rows of tiles,
three tied at the minimum training cost of 76. The first in seed and row
order (zero-based seed 6, index 106) uses (a,b,k) = (−1/2,1,−1) for
the first two tiles and (−1/2,0,1) for the last two. This selection
scans all eligible rows and has a larger budget than the policy comparison.
It uses no held-out measurements or filled counts.

All runs use the same row-order fill and independent checker. The
two controls use x(y+1/2) = 1 in every tile. One applies the same greedy
deletion as row pairs. The other uses a maximum matching subset before
filling. Counts are summed over the twelve held-out primes (sum of n = 1,876).

| Starting set and selection | Kept | Filled | Kept at n = 398 | Filled at n = 398 |
| --- | ---: | ---: | ---: | ---: |
| Row pairs, greedy | 2,224 | 2,714 | 464 | 572 |
| Half shift, greedy | 2,778 | 2,882 | 594 | 614 |
| Half shift, exact | 2,778 | 2,893 | 594 | 614 |

The first row pair lost to each baseline at eleven filled sizes and tied at
p = 29. The output includes the other two training minima as a sensitivity
check. Across all three, only the third ever beat either baseline after
filling, with 89 points against 87 for both controls at p = 29.

The half-shift subsets had equal sizes before filling at every prime, but
their coordinates matter. At p = 23 the exact subset filled to 73/46
(1.586 truncated), the highest ratio in this comparison. At p = 83 the
greedy subset filled to 256 points and the exact one to 255. Exact matching
maximizes the initial subset only.

## Reproduce

```sh
mkdir -p target/learn-prizes
sh examples/learn-prizes/build.sh no-three target/learn-prizes/no-three-tests tests
target/learn-prizes/no-three-tests
sh examples/learn-prizes/build.sh no-three target/learn-prizes/no-three-study
target/learn-prizes/no-three-study
target/learn-prizes/no-three-study --row-pairs
```

The test program prints nothing and exits 0 on success. The study is
deterministic and prints CSV. It took 7.4 s of CPU on a busy macOS ARM64 host.

## What this does not show

- It does not rule out families above 1.5n. The upper bound covers one
  repeated curve only, and the other results are measurements of small
  parameter pools.
- Deletion is greedy. Except for the exact single-curve columns, a larger
  subset of the same points may exist.
- Fill order was not tuned, and filled sizes say nothing about larger n.
- The row-pair comparison covers three training minima in sampled pools.
  Other arrangements may behave differently.

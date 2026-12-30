# Five 640D Weierstrass recoveries and the 64-call slowdown

Learn reached the target on all five [previous misses](../range14/README.md)
in **608–877 calls**. With a 1,024-call cap those five searches used
**22.1% fewer evaluations** and returned **19.6% sooner** by the median
of paired times. At 320D and 64 calls, replaying measured costs took
**1.8% less optimizer time**. Full Weierstrass time at 64 calls was
indistinguishable within the measured uncertainty.

The five recoveries came from cases used in development. On 400 new
cases both versions hit **393 targets by 1,024 calls**. Neither gained
ground on the other at any evaluation in that sample.

![Calls to first hit, showing savings against the 1,024-call cap](targets.svg)

We used COCO BBOB large-scale function 16. A hit closes half the cost
gap from the initial box midpoint to the known optimum. The benchmark
uses the optimum for scoring and for setting a ceiling in the stopping
experiment. Learn chooses inputs using only bounds and measured costs.
The [search rules](../../../../docs/learn-minimize.md) use no instance
identifiers, benchmark names or extra evaluations.

## Why the five searches ran late

Each joint batch probes 16 directions, then fits a new center from the
measured costs. A fit can guide the next probes even when it is too
early to spend a call on measuring the fit itself. For these wide
searches we changed when Learn switches from random signs to balanced
signs and how much of the local search's displacement to retain.

* **2806** found a useful corner and then a better local point on call
  39. Of the 51 local trials on calls 14–64, 47 beat the midpoint.
  But all 16 joint probes lost to the midpoint. The fitted center beat
  15 of the probes. Learn now keeps half the displacement to the local
  winner and starts balanced probing there after the first batch.
* **2807** deferred both early fits. All second-batch probes lost to
  the midpoint. The third fit beat the first batch's best probe but
  lost to its own best probe. The fourth fit set a record. Learn now
  keeps that measured center and switches to a 32-batch sign cycle.
  The scheduled blend remains available.
* **20328, 2869 and 20363** started joint search later. In each old
  run the pre-switch best stood for another 271 calls. We now consider
  both the size of gains and the number of strict improvements to the
  running minimum in each 64-call window.
  * **20328** had 18, 6, 6 and 0 improvements. Window three gained less
    than window two despite as many records. After the stall, Learn
    starts halfway to the winner with a 64-batch cycle.
  * **2869** had 8, 1, 1, 6, 9 and 4 improvements. **20363** had
    16, 1, 11, 6, 4 and 9. After one record in window two and at
    least four in each of the last three windows, Learn starts at the
    midpoint with balanced signs. It uses a longer cycle on 20363
    because progress had already recovered in window three.

| Instance | First changed input | First lower best cost | First hit, previous → updated | Gap closed at 1,024, previous → updated |
| ---: | ---: | ---: | ---: | ---: |
| 2806 | 82 | 85 | 1,033 → 608 | 49.57% → 58.69% |
| 2807 | 132 | 148 | 1,033 → 828 | 49.52% → 56.63% |
| 2869 | 385 | 562 | 1,098 → 877 | 48.02% → 56.30% |
| 20328 | 257 | 375 | 1,106 → 800 | 48.29% → 57.90% |
| 20363 | 385 | 588 | 1,030 → 877 | 49.36% → 55.32% |

Previous hit times come from the [longer runs](scaled640.csv.gz).
At [1,024 calls](replay640.csv.gz), mean gap closure on the five rose
from 48.95% to 56.97%. At [4,096](extension640.csv.gz) it rose from
74.31% to 77.90%. Each of the five finished ahead.

## Evaluation efficiency and coverage

We checked [all 6,600 earlier cases](paths.csv.gz) at 320D and 640D,
instances 1–2900 and 20001–20400. We validated cached cost sequences
against the earlier checkpoints, final best and first hit times.
The [replay](../reconsider/path.mkt) feeds the two searches identical
costs only while their exact inputs match. All 6,595 earlier successes
matched throughout. We ran both solvers live on all five divergences.

The new pairs cover [2901–3000](fresh.csv.gz) and
[20401–20500](independent.csv.gz) at both dimensions. At 320D all
3,500 cases reached the target by 896 calls. The table shows the
**640D** results over 3,500 cases.

| Calls | Previous hits | Updated hits |
| ---: | ---: | ---: |
| 512 | 3 | 3 |
| 640 | 141 | 142 |
| 768 | 1,456 | 1,457 |
| 896 | 2,918 | 2,923 |
| 960 | 3,312 | 3,317 |
| 1,024 | 3,488 | 3,493 |
| 2,048 | 3,499 | 3,499 |

Across all 7,000 cases, 8,487 best costs improved and none worsened
in **10,752,000** comparisons through 3.2 times the dimension. No 50%,
90% or 99% hit was lost or delayed. Mean evaluations charged to a
first hit or the 1,024-call cap fell from 629.460 to 629.299. Most
searches took the same number of calls.

Both versions missed the same seven fresh 640D cases at the fixed
cap. Instances 2919, 2956, 2986, 20414, 20433 and 20487 first hit at
1,030, 1,033, 1,084, 1,033, 1,067 and 1,067 calls, respectively.
**20445** closed just 26.77% at 1,024 and 27.32% at 4,096. It was
the only scaled miss. We kept all seven out of search tuning.

The separate 4,096-call checks cover the five recoveries, 14 earlier
640D recoveries, [two 320D controls](extension320.csv.gz) and the
[seven new misses](extension-fresh.csv.gz). Across 114,688 comparisons
the updated best cost was lower 18,727 times and higher zero times.

## Time to return

The archived timings used Rust. The [timing script](../target_time.sh)
now collects new measurements with the [Makoto solver](../coco/solver.mkt)
and `--study horizon5 --previous range14 --current horizon5`.

We timed the call with a real ceiling and live COCO callbacks.
The baseline exhausted its budget on each case.
One pass cost 5,120 evaluations before and 3,990 after. If allowed to
continue, the previous version first hit at a mean of 1,060 calls,
compared with 798 after the change.

After warming up, we alternated the order of the two versions for
[24 pairs per case](target.csv.gz). Learn finished faster in 82 of 120
pairs. The median updated time divided by previous time was **0.8040**.
It was 0.8395 when the previous solver ran first and 0.7516 when the
update ran first. Taking a median paired ratio within each case first
gave 0.8422 across the five. Every case's median return time fell.
The machine was shared and absolute times varied considerably.

## The 64-call slowdown

The [previous study](../range14/README.md#the-256-call-slowdown)
measured a 1.03% increase in 320D replay time at 64 calls. These
searches end before any new decision about joint directions. We
replaced a separate chain of observation indices with open addressing
in the duplicate table. It stores a row number per occupied slot and
probes at triangular offsets on collisions. A matching weighted sum
still requires an exact comparison of the full input. The order of
proposals is independent of table size.

The initial allocation allows eight slots per planned evaluation,
rounded up to a power of two and capped at 1,024 slots. At 64 calls on
a 64-bit machine this costs 1.5 KiB more index space than the old
buckets and links. At 256 it saves 2 KiB. The table doubles on demand
at half load. No allocation depends on the box volume.

The archived timings used Rust. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.
For the code generation control, `--single-unit` now enables link-time
optimization of the generated C.

The benchmark verified identical inputs and costs at all tested
budgets before timing. Replay used five measured Weierstrass cost
streams per dimension from instances 11–15. The other workload
evaluated a shifted quadratic. We alternated versions and
reversed which Rust module held each version. Each
file contains 2,400 searches per version per cell. We used three
files per module order for the two primary comparisons, two for
the others. Each ratio is the median of paired batch ratios.
The microsecond columns are separate medians per search.

| 320D replay at 64 calls | Reference µs | Updated µs | Paired ratio |
| --- | ---: | ---: | ---: |
| [Previous version](overhead-normal-1.csv.gz) | 11.900 | 11.658 | **0.9823** |
| [Version before the slowdown](prior-overhead-normal-1.csv.gz) | 12.217 | 11.983 | **0.9848** |
| [Repeat against previous](retry-overhead-normal-1.csv.gz) | 12.133 | 11.950 | 0.9877 |
| [One code generation unit](single-normal-1.csv.gz) | 11.925 | 11.708 | 0.9737 |

Both module orders favored the update against the previous version
(0.9909 and 0.9783) and the one before it (0.9862 and 0.9840).
Median paired ratios at 64 calls also improved across
[five adjacent sizes](vary-normal-1.csv.gz) starting at 320D (0.9937)
and [five](cold-normal-1.csv.gz), [ten](pressure-normal-1.csv.gz)
and [twenty](overflow-normal-1.csv.gz) sizes spaced six axes apart
(0.9896, 0.9890 and 0.9918).

Holding the new search policy fixed, replacing the [old chains](chains-overhead-normal-1.csv.gz)
gave a 0.9865 ratio at 320D and 64 calls. Changing just the initial
reservation from [four slots](quarter.patch) to eight gave 0.9990.
We also tried an [initial limit of 2,048 slots](uncapped.patch).
That version slowed some 256-call pilots and doubled the initial
table size at 256. Direct comparisons between the two limits were
close and sensitive to build layout.

| Dimension | Replay 64 | Replay 128 | Replay 256 | Quadratic 64 | Quadratic 128 | Quadratic 256 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 0.9823 | 0.9887 | 0.9896 | 0.9985 | 1.0016 | 1.0019 |
| 640 | 0.9924 | 0.9857 | 0.9761 | 0.9992 | 0.9990 | 0.9996 |

Some controls were slower. Fixed 320D quadratic times rose 0.16%
at 128 and 0.19% at 256 calls. At 640D and 256 calls the native
replay ratio was 0.9761 in the primary comparison and 0.9813 on
repeat, but 1.0138 with one code generation unit and 1.0013 when
cycling through twenty sizes. The evidence supports a speedup in
the requested replay workload. It does not establish a universal
speedup.

## Live objective times

For each case we divided the median updated time by the median
previous time, including objective calls and callbacks. The interval
is a 95% sign interval for the median across cases. The last column
uses the median of adjacent paired ratios. All intervals include
parity. These full-budget measurements on a shared Apple M2 Ultra
cannot resolve a small change in end-to-end Weierstrass time.

| Workload | Cases | Pairs | Median ratio | 95% interval | Adjacent pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 320D Weierstrass, 64 calls, [new](live64.csv.gz) and [earlier](repeat64.csv.gz) | 200 | 4,800 | 0.9993 | 0.9954–1.0054 | 1.0002 |
| Same cases vs. the version before the slowdown, [new](prior-live64.csv.gz) and [earlier](prior-repeat64.csv.gz) | 200 | 4,800 | 0.9984 | 0.9948–1.0028 | 0.9998 |
| 320D [Sphere](sphere64.csv.gz), 64 calls | 100 | 2,400 | 0.9971 | 0.9943–1.0000 | 1.0000 |
| 320D and 640D [Weierstrass](short.csv.gz), 128 calls | 100 | 1,200 | 0.9727 | 0.8873–1.1073 | 0.9985 |
| 640D [Weierstrass](live256.csv.gz), 256 calls | 50 | 600 | 0.9742 | 0.8244–1.1218 | 0.9944 |

The 64-call Weierstrass samples cover instances 2901–3000 and
2801–2900. Against the previous version their individual median
ratios were 1.0059 and 0.9966. The 128- and 256-call samples use
2901–2950.

## Other functions

The [fixed](fixed.csv.gz) and [scaled](scaled.csv.gz) suites each
cover 24 functions, six dimensions from 20 to 640, and five instances.
Both versions matched on all 720 cases per suite with 670 fixed and
623 scaled hits. The median paired time ratio to first hit or cap was
1.0000 in each suite. Best costs also matched at every evaluation
across 80 [Griewank–Rosenbrock and Lunacek](family.csv.gz) pairs and
230 [additional 640D pairs](other.csv.gz) on the other 23 functions.
These comparisons use previous Makoto builds. We did not retime
third-party solvers.

## Reproduce

### Path replay

From `examples/learn-minimize/scaling`, follow the
[Makoto setup](../studies/README.md#historical-path-replay) and select
`range14` as the previous policy. To reuse measured cost vectors,
add `--cache DIR` to the path command.

```sh
work=$(mktemp -d)
./reconsider_paths.sh --study horizon5 --previous range14 --out "$work/paths.csv"
gzip -dc horizon5/paths.csv.gz | cmp - "$work/paths.csv"
```

### Archive checks and legacy experiments

Run from `examples/learn-minimize/scaling`. The first command checks
the archive with Kamotsu, gzip and shell utilities. The remaining commands
install [the pinned packages](../requirements.txt) and restore both
solver versions in a temporary directory. Use Rust 1.95.0.
The [audit](../study.sh) with `--replay` reruns the five cases
through 4,096 calls, checks each incumbent and reconstructs the
center, radius and balanced signs at the first changed batch.

```sh
./study.sh horizon5
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r requirements.txt
./test_scaling.sh --live
unset PYTHONPATH
src="$work/tree/crates/makoto-learn/src"
runner="$work/tree/examples/learn-minimize/scaling"
old="$work/previous"
mkdir -p "$src/minimize" "$runner"
cp ../../../crates/makoto-learn/src/minimize.rs "$src/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$src/minimize/"
patch -d "$src" -F0 -p1 < regions/previous.patch
patch -d "$src" -F0 -p1 < ridge6/previous.patch
patch -d "$src" -F0 -p1 < bend8/previous.patch
patch -d "$src" -F0 -p1 < trough7/previous.patch
cp -R "$src" "$old"
patch -d "$old" -F0 -p1 < horizon5/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R horizon5 range14 reconsider crossing "$runner/"
"$runner/study.sh" horizon5 --replay "$old"
"$runner/overhead.sh" --previous range14 --check-inputs
```

The separate integer control matched all 869,120 proposals. Run
`bash horizon5/reproduce.sh` to regenerate all 68 CSVs. The
[script](reproduce.sh) restores [this version](../trough7/previous.patch)
and the two reference versions in temporary storage. It selects
`horizon5-chains`, `horizon5-quarter` and `horizon5-uncapped` for the
Makoto table comparisons. It recaptures the earlier costs from COCO.
The archived run reused validated histories and ran independent
workloads concurrently.
Timing will vary with the host and build.

| Source | SHA-256 |
| --- | --- |
| Updated `minimize.rs` | `ef3b278dbd6080f34ff462ad791c7fb4e774c424abe0874934eb2085360ca21e` |
| Updated `minimize/block.rs` | `8194c196fb5351d13d5af13928ab00b5f6cde71125207cf248cd8261849cdcd5` |
| [Previous](previous.patch) `minimize.rs` | `07acc3d79d0bff0ac986936365cbe21da754db9e6facb7867ea34709b4f87a11` |
| Previous `minimize/block.rs` | `7641eb282c5d48ef7742720a759fd12094c1e478a462427be98fbfc43f262cc7` |
| [Before the slowdown](../range14/previous.patch) `minimize/block.rs` | `b578ffd7c30c8b050c746abadf87f453e42b10a49526d1c73464e8ec71704aa2` |

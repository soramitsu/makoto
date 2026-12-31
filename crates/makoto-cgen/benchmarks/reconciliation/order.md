# Execution order and repeatability on the Apple M1 Ultra

The [grouped backend study](blocked.md) applies this protocol to a new
kernel. The results below retain the full history of the earlier build.

The [collected-first kernel](collected.md) passed both elapsed tests in
**18/36 blocks** on the latest 120-pair retest. These exact binaries
previously passed 36/36. Across all four short studies 123 of 144
blocks passed both checks. The 600-pair study stays separate. The
kernel, optimized safe Rust column loop, workload generators, comparison
rules and rotations were unchanged.

No workload passed all 16 short blocks. Across those four studies
Makoto won 10,994 of 17,280 elapsed pairs. The median order-balanced
speedup was 1.00745. The short studies passed 132/144 pooled elapsed
checks, 125/144 order-balanced elapsed checks and 137/144 order-balanced
CPU checks. The table below keeps the counts for each study separate.

| Two builds per study | Pairs per block | Pooled elapsed | Order-balanced elapsed | Both | Order-balanced CPU |
|---|---:|---:|---:|---:|---:|
| Original | 120 | 36/36 | 35/36 | 35/36 | 36/36 |
| Fresh replication | 120 | 34/36 | 35/36 | 34/36 | 36/36 |
| Higher precision | 600 | 36/36 | 36/36 | 36/36 | 36/36 |
| Architecture replay | 120 | 36/36 | 36/36 | 36/36 | 36/36 |
| Same binaries retested | 120 | 26/36 | 19/36 | 18/36 | 29/36 |

## Retesting the same binaries

The repeat uses the two pairs of signed chain and slice executables
from `collected-arch`. They have the same full-file hashes. The test
keeps the workload generators, matched Rust control, rotation and both
elapsed gates. All 4,320 new pairs count. It measures repeatability
on the same machine, with no claim of independence between runs.

Makoto won 2,354 of 4,320 pairs. The median position-balanced speedup
was 1.00108, and none of the 36 position-adjusted 95% intervals had a
lower endpoint above one. The one-minute load average ranged from
270.75 to 466.73 at the recorded boundaries. In 3,179 pairs at least
one arm took over twice its thread CPU time on the wall clock. All
remain in the score. Both the workload and the run matter when
interpreting a sub-percent difference.

| Workload | Elapsed wins out of 120 | Position-balanced elapsed speedup | Both |
|---|---:|---:|---:|
| Retail | 57–75 | 0.81672–1.00920 | 3/4 |
| Balanced | 68–89 | 1.01742–1.19928 | 4/4 |
| 95% payment | 53–73 | 0.90057–1.10524 | 3/4 |
| 95% maintenance | 50–62 | 0.88381–1.00677 | 1/4 |
| Full-width carries | 64–77 | 0.90692–1.05988 | 1/4 |
| Mismatch | 57–69 | 0.91711–1.04657 | 2/4 |
| Overflow | 58–87 | 0.89672–1.12628 | 2/4 |
| Chained first | 52–68 | 0.84363–1.00190 | 1/4 |
| Chained repeat | 58–64 | 0.88298–1.00339 | 1/4 |

The [consistency check](../../../../formal/native/reconciliation/study_reports/README.md)
replays raw measurements and checks the full executable identities.
It rejects reused blocks across studies, including any of the five
disjoint 120-pair windows within a 600-pair block. The 600-pair
scores stay separate. One missed elapsed gate in any short study
causes exit code 2 after writing the per-block results.

```sh
work=$(mktemp -d)
export KAMOTSU="$(command -v kamotsu)"
sh formal/native/toolchain.sh --prepare snapshot "$work/driver"
export MAKOTO_DRIVER="$work/driver"
PYTHON=python3.12 sh formal/native/reconciliation/qualify_collected.sh --consistency \
  --evidence target/services-02 --output "$work/comparisons"
```

### Earlier payment validation experiment

In a separate pilot we evaluated `valid_payment` before comparing
scheduled and collected fees on the regular payment path. The
candidate passed the native build and independent verification of
1,756 obligations. Its linked batch grew from 989 to 1,007 instructions.
The Rust loop had the same 1,101 instructions except for eight calls
to `slice_index_fail`, whose address moved by 72 bytes. These are
different binaries from the pinned studies above.

All prefix snapshots matched. In a 24-pair slice screen the candidate
passed both elapsed gates against Rust for retail, maintenance-heavy,
mismatch and overflow. It missed balanced, payment-heavy and full-width
carries. Carries won only 7 of 24 pairs with a position-balanced CPU
speedup of 0.965. The candidate was left out of qualification. The
retained screen is in `niuepay-machine/collected/relocated/eager-screen`
under the evidence root.

## Architecture replay at 120 pairs

The `collected-arch` study ran after the longer experiment with the
original 120 pairs, two builds, two runs and nine workloads. All 4,320
pairs count. Makoto won 2,915. The median of the block median elapsed
ratios was 0.99244. The median position-balanced speedup was 1.00777.

| Workload | Elapsed wins out of 120 | Order-balanced speedup | Both |
|---|---:|---:|---:|
| Retail | 72–95 | 1.00700–1.00834 | 4/4 |
| Balanced | 85–103 | 1.01689–1.01802 | 4/4 |
| 95% payment | 67–84 | 1.00517–1.00627 | 4/4 |
| 95% maintenance | 65–79 | 1.00481–1.01366 | 4/4 |
| Full-width carries | 78–99 | 1.01298–1.01762 | 4/4 |
| Mismatch | 61–88 | 1.00055–1.00673 | 4/4 |
| Overflow | 75–103 | 1.01696–1.03281 | 4/4 |
| Chained first | 73–80 | 1.00419–1.01131 | 4/4 |
| Chained repeat | 69–84 | 1.00322–1.00747 | 4/4 |

The first mismatch block on the second build passed by one pair over
a tie. Its median elapsed ratio was 0.999843 and its position-balanced
speedup was 1.000554. Seven of the 36 position-adjusted 95% intervals
excluded a tie in Makoto's favor. The one-minute load average ranged
from 86.21 to 141.30. All 1,271 pairs where either arm took more than
twice its thread CPU time are included. The mixed outcomes across
short studies show that the lead is sensitive to the run. The new
result required no change to the compiler, schedule or timing rules.

## Earlier studies and rules

The original order miss occurred in balanced input. On fresh builds it
moved to the maintenance-heavy input. We chose 600 pairs before starting
the longer run, keeping the same nine inputs, two runs per build and
two independent builds. Each arm processes a million synthetic receipts.
Makoto won 15,628 of 21,600 elapsed pairs. The median of the 36 elapsed
ratio medians was 0.99228. The median order-balanced speedup was 1.00789.

The pooled test requires a median Makoto/Rust elapsed ratio below one
and a strict majority of pair wins. The [order diagnostic](paired_stats.py)
takes the median log Rust/Makoto speedup at each position in a rotation,
then exponentiates the unweighted mean of those medians. It must exceed
one. Slices use four positions, including the two different positions
with Rust first. The chain uses all six permutations of the three arms
and compares the two column loops. CPU time is diagnostic.

| Workload | Elapsed wins out of 600 | Paired median ratio | Order-balanced speedup | Both |
|---|---:|---:|---:|---:|
| Retail | 381–459 | 0.9919–0.9937 | 1.0060–1.0083 | 4/4 |
| Balanced | 468–514 | 0.9818–0.9850 | 1.0154–1.0186 | 4/4 |
| 95% payment | 368–415 | 0.9942–0.9954 | 1.0046–1.0059 | 4/4 |
| 95% maintenance | 350–417 | 0.9938–0.9959 | 1.0044–1.0059 | 4/4 |
| Full-width carries | 458–518 | 0.9825–0.9847 | 1.0155–1.0176 | 4/4 |
| Mismatch | 397–455 | 0.9924–0.9945 | 1.0056–1.0078 | 4/4 |
| Overflow | 470–568 | 0.9697–0.9702 | 1.0307–1.0313 | 4/4 |
| Chained first | 358–438 | 0.9916–0.9936 | 1.0057–1.0081 | 4/4 |
| Chained repeat | 393–448 | 0.9920–0.9933 | 1.0067–1.0083 | 4/4 |

The smallest balanced lead was 0.44%. The position-adjusted 95% sign
interval excluded a tie in 34 blocks. One maintenance block and one first
chain block included a tie. These per-block intervals assume independent,
stable observations within each position. They make no correction for
multiple workloads or earlier tuning. Host load ranged from 45.07 to
138.53. All 1,110 pairs with an arm taking over twice its thread CPU time
remain included. In a sensitivity check, partitioning every long block
into consecutive groups of 120 pairs produced joint scores of 34, 34,
36, 35 and 36 out of 36. These groups share builds and are dependent.
Short-run leads are fragile. This is a warm kernel comparison on one
machine and excludes service I/O, compilation and proof time.

## Reproduction

The [joint gate](order_gate.py) checks each input and executable, log,
snapshot, manifest and ordered clock tuple. Both calculations consume
the same validated tuples. Repeated blocks, mixed sizes and incomplete
rotations fail. A performance miss with `--require-faster` writes the
entire report and exits 2.

```sh
b=crates/makoto-cgen/benchmarks/reconciliation
e=target/services-02
for name in collected collected-order; do
  run="$e/niuepay-$name"
  python3.12 -OB "$b/order_gate.py" "$run" "$run-rebuild"
done
run="$e/niuepay-collected-600"
python3.12 -OB "$b/order_gate.py" "$run" "$run-rebuild" --samples 600 --require-faster
run="$e/niuepay-collected-arch"
python3.12 -OB "$b/order_gate.py" "$run" "$run-rebuild" --samples 120 --require-faster
```

For fresh blocks in both orders use the [Makoto driver](README.md#reproduce-locally).
Each trial records the position of every arm, and the reader below weights
all positions equally.

```sh
work=$(mktemp -d)
sh "$b/driver/study.sh" --samples 120 --references valid-first \
  "$e/niuepay-machine/collected/kernel.c" "$work/study"
python3.12 -OB "$b/paired_stats.py" --csv "$work/study/valid-first/first-mixes.csv" --markdown
```

The [independent machine audit](../../../../formal/native/reconciliation/README.md#independent-arm64-qualification)
pins the first four sets of clocks. The consistency check also pins
the retest. The machine audit checks that every mapped
section in the eight chain and eight slice links matches its corresponding
verified build. The caller theorem concerns the chain executable.

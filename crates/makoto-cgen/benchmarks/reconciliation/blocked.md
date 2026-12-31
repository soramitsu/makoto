# Grouped ARM64 reconciliation on one million receipts

The opt-in grouped backend passed **36/36 in each of four studies** on
the Apple M1 Ultra on 2026-12-18. It won 13,290 of 17,280 elapsed pairs.
Across 144 blocks the median order-balanced speedup was 1.957× elapsed
and 1.880× CPU.
The comparison is against the existing optimized safe Rust
column implementation. It measures aggregation on prepared input columns.
It excludes receipt conversion, storage, networking and proof production.

## What changed

[The pass](blocked.py) verifies the digest of the entire emitted Makoto C
file before replacing the call at the public batch entry. It verifies the
digest of the result too. The [handwritten NEON code](blocked.h) processes
32 sets of eight rows in each 256-row group. It checks amount conservation,
receipt kind, flags and payment assessments before committing any group.
The two lanes keep a low word and a carry word per amount. The final
merge checks two 64-bit counters and five 128-bit totals.

On a bad group or an overflow the previous accumulator remains intact.
The original emitted scalar routine starts at the beginning of that
group and processes the remaining suffix, preserving error priority and
the accepted prefix. A short final group also uses that routine. This
optimization requires readable, stable columns for the entire group,
including later rows after a refusal. It is inappropriate for volatile
or effectful reads. It raises peak stack in the timed caller from 912 to
1,456 bytes.

The original receipt covers the source. The [grouped machine qualification](../../../../formal/native/reconciliation/grouped-arm64.md)
checks the additional code separately. No default lowering changed.
The measured improvement does not establish how a general compiler
optimization or a Rust implementation of the same grouped algorithm
would perform.

## Two full studies

Each study consists of two independent builds, two runs per build and
nine blocks per run. Each block contains 120 pairs in a fixed rotation.
The second study uses byte-identical copies of the four executables
from the first, one slice driver and one chain driver for each build.
Both elapsed clocks and CPU clocks retain all pairs.
A separate 24-pair pilot passed all seven slice workloads and is excluded
from these scores. The [previous studies](order.md) cover a different
implementation, including its 18/36 same-binary retest.

| Study | Pooled elapsed | Order-balanced elapsed | Both | Order-balanced CPU | Elapsed pair wins | Median elapsed | Median CPU |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Original | 36/36 | 36/36 | 36/36 | 36/36 | 3,197/4,320 | 2.019× | 1.871× |
| Same binaries repeated | 36/36 | 36/36 | 36/36 | 36/36 | 3,306/4,320 | 1.994× | 1.882× |

A pooled pass requires both a majority of Makoto wins and a median
Makoto/Rust elapsed ratio below one. The order check takes the median
log Rust/Makoto speedup in each rotation position, averages those
medians across positions and exponentiates the result.
A block passes both when that mean exceeds one and the pooled check
passes. A higher speedup favors Makoto. The table below uses all eight
blocks per workload and reports the median across blocks.

| Workload | Wins in a block of 120 | Lowest elapsed | Median elapsed | Median CPU | Both |
| --- | ---: | ---: | ---: | ---: | ---: |
| Retail | 84–96 | 1.689× | 1.957× | 1.878× | 8/8 |
| Balanced | 89–97 | 2.220× | 2.916× | 2.380× | 8/8 |
| 95% payment | 79–102 | 1.425× | 1.492× | 1.451× | 8/8 |
| 95% maintenance | 77–93 | 1.219× | 1.252× | 1.268× | 8/8 |
| Full-width carries | 85–106 | 2.457× | 2.649× | 2.412× | 8/8 |
| Late mismatch | 87–96 | 1.872× | 2.005× | 1.894× | 8/8 |
| Late overflow | 89–105 | 2.822× | 3.114× | 2.623× | 8/8 |
| Chain, first | 77–98 | 1.851× | 1.968× | 1.868× | 8/8 |
| Chain, repeat | 83–95 | 1.843× | 1.903× | 1.862× | 8/8 |

The host was busy. The one-minute load average ranged from 143.5 to 419.1
at the recorded measurement boundaries. In 6,152 of 8,640 pairs
at least one implementation took more than twice its thread CPU time
in elapsed time. No such pair was removed. The position-balanced
95% interval was wholly above one in 30 of 72 elapsed comparisons
and 72 of 72 CPU comparisons. These are per-block intervals.
They do not give a simultaneous guarantee across all runs or predict
performance on another host. The elapsed order diagnostic favored Makoto
in all 72 blocks both when Makoto ran before Rust columns and when
Rust columns ran before Makoto.

The grouped [consistency check](blocked.py) also requires a CPU
order-balanced win and a finite speedup above one in each execution
order on **both** clocks in every block. Each order uses the geometric
mean of the position estimates for that order. This leaves the
original pooled and joint scores intact. Replaying the same 8,640
pairs met the stronger condition in 36/36 blocks per study. The
smallest elapsed speedups were 1.164× with Makoto first and 1.250×
with Rust first. The corresponding CPU minima were 1.250× and 1.258×.

## Independent rebuild and repeat

The [replication check](../../../../formal/native/reconciliation/study_reports/README.md)
adds two new builds and a repeat on those same binaries. It compares
all 16 sections, fixups, entry points and batch call sites with the
earlier qualified links. It checks the ordered clock identities and
rejects reuse across all four studies. Both additional measurements ran
while the single-process Sail qualification was active.

| Study | Joint score | Both clocks and orders | Elapsed wins | Median elapsed | Median CPU |
| --- | ---: | ---: | ---: | ---: | ---: |
| New builds | 36/36 | 36/36 | 3,202/4,320 | 1.919× | 1.872× |
| New builds repeated | 36/36 | 36/36 | 3,585/4,320 | 1.917× | 1.896× |

Each workload passed all 16 blocks across the four studies. The median
elapsed speedups were 1.912× on retail, 1.941× on late mismatch, and
1.902× and 1.916× on the two chain measurements. The smallest elapsed
estimate in either execution order was 1.152×. The pooled win counts
ranged from 73 to 115 per 120 pairs.

The machine was under load. At least one participant spent more than
twice its CPU time in elapsed time in 11,736 of 17,280 pairs. All pairs
remain in the analysis. The per-block 95% intervals excluded parity in
70/144 elapsed comparisons and 144/144 CPU comparisons. These figures
describe this machine, workload and implementation of each algorithm.

## Guarded replay follow-up on 2026-12-20

After the guarded Sail capture finished, two fresh builds and a repeat
on the same Apple M1 Ultra passed the same 120-pair gates. The clocks
include the measured application code only. The offline proof and Sail
tools run separately. The optimized safe Rust reference and the Makoto
NEON specialization were unchanged.

| Study | Both clocks and orders | Elapsed wins | Median elapsed | Median CPU |
| --- | ---: | ---: | ---: | ---: |
| Fresh builds | 36/36 | 4,319/4,320 | 1.929× | 1.928× |
| Same binaries repeated | 36/36 | 4,313/4,320 | 1.907× | 1.906× |

Across these 72 blocks the median speedups were 1.921× elapsed and
1.920× CPU. The smallest order-balanced elapsed estimate was 1.267×.
The 95% intervals excluded parity for all 72 blocks on each clock.
Only four pairs recorded elapsed time greater than twice CPU time for
either participant. All 8,640 pairs remain in the calculation. The
machine was less contended than in the preceding replication.

| Workload | Blocks passed | Elapsed wins | Median elapsed |
| --- | ---: | ---: | ---: |
| Retail | 8/8 | 959/960 | 1.925× |
| Late mismatch | 8/8 | 958/960 | 1.926× |
| Chain, first | 8/8 | 960/960 | 1.903× |
| Chain, repeat | 8/8 | 958/960 | 1.893× |

The [guarded capture](../../../../formal/native/reconciliation/grouped-arm64.md#guarded-instruction-replay)
checks the original linked retail image. The measured links have their
own identities. The comparison includes section and fixup checks against
the original links. To replay these timings, use the final two commands
below with `$e/niuepay-machine/retail-steps/measure` as the trial path.
The two new studies appear as `fresh` and `fresh_repeat` in the comparison.

## Reproduction

Use the [same environment](../../../../formal/native/reconciliation/grouped-arm64.md#reproduction)
and the retained release, Rust controls and generated fixtures. The
source compiler was Apple Clang 21.0.0. Rust 1.97.1 used opt-level 3, a
single codegen unit and fat LTO. The loop comparison checks all 1,101
Rust words, including the destinations and referenced data of the eight
cold bounds-failure calls after relinking.

```sh
b=crates/makoto-cgen/benchmarks/reconciliation
d=formal/native/reconciliation
e=target/services-02
work=$(mktemp -d)
sh formal/native/selfhost.sh --prepare snapshot "$work/driver"
export MAKOTO_DRIVER="$work/driver"
PYTHON="$py" sh "$d/qualify_collected.sh" --grouped --evidence "$e" --output "$work/retained"
PYTHON="$py" sh "$d/qualify_collected.sh" --replicas --evidence "$e" --output "$work/all-four"
"$py" -OB "$b/blocked.py" --evidence "$e" --sanitize
"$py" -OB "$b/blocked.py" --evidence "$e" --emit "$work/kernel.c"
```

The first two commands compare the ordered clock digests, independently
reconstruct every block and reject reused windows. They read the timed
binary files as data. The sanitizer command compiles and runs the
[differential checks](blocked_differential.c) with AddressSanitizer and
UndefinedBehaviorSanitizer. All 79,832 cases matched.

To generate two fresh studies on the matching Darwin toolchain, choose a
new directory name. The first two commands report every measured block
and exit 2 for a missed consistency check. The second command replays the
new measurements without executing the timed links. The third checks
the new runs against the original pair of studies.

```sh
"$py" -OB "$b/blocked.py" --evidence "$e" --measure "$work/trial" --repeat
"$py" -OB "$b/blocked.py" --evidence "$e" --replay "$work/trial" --repeat
PYTHON="$py" sh "$d/qualify_collected.sh" --replicas --evidence "$e" --study "$work/trial" --output "$work/new-comparison"
```

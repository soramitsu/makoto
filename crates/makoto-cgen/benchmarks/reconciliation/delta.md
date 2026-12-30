# Deferred maintenance in NiuePay reconciliation

The [candidate](delta.py) keeps the public contracts of the
[count-first package](count.md). It reduces the work on each accepted
maintenance row. The experiment uses Makoto 0.2.0 and `makoto-linear/4`.
It remains an opt-in, unreviewed S0 library.

## Why opening balances matter

For a valid maintenance row, scheduled equals collected plus waived.
That identity applies to **new receipts**. The caller can start with
three unrelated balances, and a refusal must leave the rejected row
out of all three.

The [fast path](delta.mkt) starts two wide sums at zero. It checks
each receipt in the existing order, adds only the two increments on
a successful maintenance row and keeps payment totals up to date.
At either exit it computes

```text
maintenance rows = accepted rows − (current payments − opening payments)
scheduled total  = opening scheduled + (collected increment + waived increment)
collected total  = opening collected + collected increment
waived total     = opening waived + waived increment
```

For example, start with 100 scheduled, 30 collected and 5 waived.
Accept a maintenance receipt of 9 split into 7 and 2, then a payment,
then refuse a malformed receipt. The result has two accepted rows,
one new maintenance receipt and balances 109, 37 and 7. Reconstructing
scheduled from the final collected and waived balances would give 44.

A low-word addition can carry once per receipt. For at most 65,535
receipts, reserving `2 × 65,535 + 2` high-word units covers both
increment sums, combining them and adding the opening amount. Each
of the three maintenance high words must therefore be at most
`18,446,744,073,709,420,543` to select this implementation. The count
and payment checks still depend on length. The original checked loop
handles callers outside the conservative bound, including successful
batches near the numerical limit. The public interface gains no
precondition.

## Measurements on 14 December 2026

The Apple M1 Ultra runs use 120 pairs per comparison. Each pair processes
the same million synthetic rows. A pass requires a favorable median of
the paired elapsed ratios and more than 60 Makoto wins. Thread CPU time,
run order and intervals are diagnostics. No pair is discarded.

The earlier count-first loop lost the 95% maintenance comparison twice
more at a one-minute load average between 4.4 and 5.0. Its median elapsed
time divided by Rust time was 1.0186 and 1.0183. This used the earlier
per-row Rust implementation with guarded subtraction.

The new loop was compared with two Rust implementations. Both use guarded
subtraction, local accumulation and a single writeback. The
[matched Rust implementation](delta.rs.in) also defers the same two
fields and uses the same capacity guard. Giving both languages the
algorithm isolates a much smaller difference.

**Independent slices** reset the accumulator for each group of up to
65,535 rows. Each cell gives the median paired Makoto/Rust elapsed time
and Makoto wins out of 120. Smaller ratios favor Makoto.

| Rows | Matched first | Matched repeat | Per-row first | Per-row repeat |
| --- | ---: | ---: | ---: | ---: |
| Retail | 0.9718 (100) | 1.8461 (51) | 0.9670 (113) | 0.9678 (98) |
| Balanced | 0.9883 (92) | 0.9810 (69) | 0.9628 (99) | 0.9656 (96) |
| 95% payment | 0.9706 (100) | 0.9809 (72) | 0.9715 (101) | 0.9724 (108) |
| 95% maintenance | 0.9959 (73) | 0.9901 (69) | 0.9194 (100) | 0.9089 (105) |
| Full-width carries | 0.9890 (91) | 0.9882 (82) | 0.9651 (96) | 0.9633 (100) |
| Mismatch | 0.9667 (101) | 0.9613 (80) | 0.9674 (91) | 0.9666 (76) |
| Overflow | 0.9565 (81) | 0.9660 (70) | 0.9562 (93) | 0.9561 (86) |

The matched comparison passed 13 of 14 elapsed tests. All 14 thread
CPU medians favored Makoto with a majority of wins. The retail repeat
failed the elapsed gate. In 109 of its 120 pairs, at least one elapsed
time exceeded twice its thread CPU time. The median CPU ratio was
0.9819 with 66 wins. The host was heavily loaded during this study.
That limits conclusions about small differences and comparisons across
runs. The missed elapsed result stays in the gate.

**Chained calls** carry the previous output forward across 16 batches.
The ratios below use Rust time divided by Makoto time, so larger values
favor Makoto.

| Rust control | Elapsed speedup | Thread CPU speedup | Elapsed wins |
| --- | ---: | ---: | ---: |
| Matched first | 1.0396× | 1.0320× | 73/120 |
| Matched repeat | 1.0321× | 1.0285× | 85/120 |
| Per-row first | 1.0331× | 1.0331× | 100/120 |
| Per-row repeat | 1.0350× | 1.0352× | 90/120 |

**Additional inputs** use three more fixed seeds for each valid workload.
Every seed rotates the workload order. The matched comparison passed
all 15 elapsed tests. These are paired median Rust/Makoto speedups.

| Workload | First seed | Second seed | Third seed |
| --- | ---: | ---: | ---: |
| Retail | 1.0265× | 1.0283× | 1.0323× |
| Balanced | 1.0097× | 1.0101× | 1.0096× |
| 95% payment | 1.0282× | 1.0241× | 1.0233× |
| 95% maintenance | 1.0037× | 1.0015× | 1.0063× |
| Full-width carries | 1.0130× | 1.0118× | 1.0101× |

Maintenance won 65, 61 and 79 pairs. All three position-adjusted 95%
intervals include parity, as do both intervals for the original
maintenance input. Treat that margin as unresolved. Runs are synthetic
and the intervals assume stationary independent observations within
each position. Each interval applies to one comparison.

The matched results total 30 passes in 31 elapsed comparisons. Against
the earlier per-row Rust algorithm, Makoto passed all 31, including the
15 additional ledgers. Its maintenance speedups for those three seeds
were 1.0977×, 1.0978× and 1.0942×. The separate original Rust comparison
and rerun of count-first provide context for these results.

## Repeat campaign

The same measured Makoto image ran another 7,440 pairs on the same M1
Ultra. The [reader](../../../../formal/native/reconciliation/deferred_timing.sh)
matches comparisons by workload and actual seed. It counts 14,880
comparison pairs in the two campaigns plus 120 shared primary pairs
once. The 2,040 older count-first pairs are separate.

| Elapsed gate | First campaign | Second campaign | Passed in both |
| --- | ---: | ---: | ---: |
| Same algorithm in Rust | 30/31 | 30/31 | 29/31 |
| Earlier per-row Rust | 31/31 | 31/31 | 31/31 |

The second matched campaign passed both chained runs, all 14 slices and
14 of 15 additional ledgers. Median Rust/Makoto elapsed ratios for the
chains were 1.0323× and 1.0351×, with 103 and 87 Makoto wins. The retail
repeat passed on this run. Its 63 wins are close to the cutoff.

The miss moved to 95% maintenance on seed `6578923090894608781`.
Makoto won 60/120 pairs by elapsed time and 58/120 by thread CPU time.
Median Rust/Makoto ratios were 0.9987× and 0.9972× respectively. All
five matched maintenance intervals included parity in each campaign.
A consistent advantage on maintenance remains unproven.

The one-minute load readings ranged from 133.9 to 322.9 during the first
campaign and 37.3 to 157.0 during the second. In 1,504 of the 3,720 new
matched pairs, at least one elapsed time was over twice its CPU time.
Only six of the 31 new matched comparisons had a position-adjusted 95%
elapsed interval wholly above parity. Keep this optimization opt-in.

Set `v` to the outer `7f2d9dfc-delta-arm` archive for this comparison.

```sh
audit=formal/native/reconciliation
PYTHON=python3.12 bash "$audit/deferred_timing.sh" --previous "$v/validation" --campaign "$v/retest"
```

## Third measurement

On December 15 the same Apple M1 Ultra ran the two distribution
passes and both one-million-row chains again for each Rust control.
This study ended after the chains. There were no additional seed runs.
It retained all 3,840 new pairs. Across the three studies the total
is 18,840 distinct pairs, counting the shared 120-pair primary once.

The [independent reader](../../../../formal/native/reconciliation/caller_consistency/src/main.mkt)
uses the raw clocks and exact rational medians on the same 16
comparisons for each control in all three studies. This common subset
has 11,520 pairs. The earlier 15 extra seed comparisons per control
are excluded from this table. A pass requires a median Rust/Makoto
ratio above one and at least 61 Makoto wins in 120 pairs.

| Same 16 comparisons | First | Second | Third | Passed every time |
| --- | ---: | ---: | ---: | ---: |
| Matched Rust, elapsed | 15 | 16 | 14 | 13 |
| Matched Rust, thread CPU | 16 | 16 | 15 | 15 |
| Per-row Rust, elapsed | 16 | 16 | 16 | 16 |
| Per-row Rust, thread CPU | 16 | 16 | 16 | 16 |

The first study missed repeat retail. The third missed first carry
and first overflow at 60 wins each on elapsed time. First maintenance
missed on CPU time with 60 wins. The strict elapsed replay therefore
exits with status 2. Both new matched chains passed the gate.

| Matched chain | Median elapsed ratio | Wins | Median CPU ratio | Wins | Delayed pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 1.0310× | 75 | 1.0290× | 84 | 86 |
| Repeat | 1.0489× | 64 | 1.0376× | 76 | 105 |

The host was heavily loaded. Sampled one-minute load ranged from
158.2 to 796.0. In 1,363 of 1,920 matched pairs and 1,082 of 1,920
per-row pairs, at least one elapsed time exceeded twice its thread CPU
time. Every matched position-adjusted 95% interval included parity on
both clocks. Even the two chain elapsed intervals spanned 0.189–5.495×
and 0.138–15.051×. Retain these observations as a busy-host repeat.
A stable speed advantage needs an isolated host and more independent
runs. Deferred maintenance remains opt-in.

Set `v` to the extracted `7f2d9dfc-delta-caller` directory. The first
command replays every new clock block, its scope and the Rust controls.
The second independently checks all common workloads against both
earlier studies. The third reproduces the strict gate result.

```sh
audit=formal/native/reconciliation
bench=crates/makoto-cgen/benchmarks/reconciliation
PYTHON=python3.12 bash "$audit/deferred_timing.sh" --scope chains \
  --previous "$v/arm" --campaign "$v/chains"
KAMOTSU="$PWD/target/release/kamotsu" sh "$audit/caller_consistency.sh" --archive "$v"
python3.12 -OB "$bench/delta_runs.py" "$v/arm/validation/delta-run" \
  --replay "$v/chains/study" --require-faster
```

To repeat that scope on the pinned Apple toolchain, run the
`delta_runs.py --out` step below. The subsequent `seed_timing.py`
commands belong to the larger study.

## Fourth measurement

The fourth study on the same Apple M1 Ultra added 7,440 pairs. It
included all 15 additional seed cases per control. The [reader](../../../../formal/native/reconciliation/stack_timing.sh)
checks 39 clock files, rejects reused blocks even under changed labels
and counts the shared 120-pair primary once. The resulting 219 blocks
contain **26,280 distinct pairs**. The two comparisons below overlap.
The third study has no additional seeds, so it contributes only to
the common set.

| Control and clock | Fourth, common | Passed in all four | Fourth, full | Passed in all three full studies |
| --- | ---: | ---: | ---: | ---: |
| Matched Rust, elapsed | 16/16 | 13/16 | 28/31 | 26/31 |
| Matched Rust, thread CPU | 16/16 | 15/16 | 30/31 | 29/31 |
| Per-row Rust, elapsed | 16/16 | 16/16 | 30/31 | 30/31 |
| Per-row Rust, thread CPU | 16/16 | 16/16 | 31/31 | 31/31 |

The common set covers 15,360 pairs and the full set covers 22,320.
Each pass still needs a paired median Rust/Makoto ratio above one
and at least 61 wins. The fourth study's two million-row chains
against matched Rust gave the following results.

| Chain | Elapsed ratio | Wins | Adjusted elapsed 95% interval | CPU ratio | CPU wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 1.0307× | 101/120 | 1.0017–1.0667× | 1.0293× | 105/120 |
| Repeat | 1.0286× | 104/120 | 1.0102–1.0516× | 1.0290× | 110/120 |

These intervals adjust for trial position within each workload.
They do not provide simultaneous coverage across the suite. During
the common runs sampled one-minute load ranged from 14.6 to 22.2.
No matched pair had either elapsed time over twice its thread CPU time.
This happened in 140 of 1,920 per-row pairs.

Load rose before the additional seeds. Samples reached 70.1–138.4
during the matched trials and 158.4–208.3 during the per-row trials.
The same delay test flagged 1,150 and 1,059 of the respective 1,800
pairs. All observations were retained. Makoto missed the matched elapsed
gate on retail, balanced and 95% maintenance with 56, 57 and 56
wins. The per-row comparison missed retail with exactly 60 wins.
All 15 additional matched elapsed intervals included parity. Just
9 of 31 matched elapsed intervals were wholly above parity overall.
The evidence supports a narrow chain result. Keep deferred maintenance
opt-in pending isolated-host measurements.

Set `v` to the extracted `7f2d9dfc-delta-stack`. The first command checks
all four studies against their clock files. The second passes the strict
gate for the new common cases. Each additional seed command exits with
status 2 because of the misses above.

```sh
audit=formal/native/reconciliation
bench=crates/makoto-cgen/benchmarks/reconciliation
run="$v/caller/arm/validation/delta-run"
PYTHON=python3.12 bash "$audit/stack_timing.sh" --previous "$v/caller" --campaign "$v/full"
python3.12 -OB "$bench/delta_runs.py" "$run" --replay "$v/full/study" --require-faster
python3.12 -OB "$bench/seed_timing.py" "$run" --delta --rust-delta --replay "$v/full/hold-delta" --require-faster
python3.12 -OB "$bench/seed_timing.py" "$run" --delta --replay "$v/full/hold-difference" --require-faster
```

## Matched Rust rerun on 16 December 2026

The [matched-only run](delta_runs.py) uses the same frozen `7f2d9dfc`
Apple ARM64 batch and the same deferred algorithm in Rust columns. The
two million-row chains won 65 and 85 of 120 elapsed pairs. Their paired
median Rust/Makoto ratios were 1.0184 and 1.0389. Five of seven independent
mixes passed. For 95% maintenance, Makoto won 60 pairs with a median
Makoto/Rust ratio of 1.0008. For full-width carries it won 53 with a
ratio of 1.4206. On this busy M1 Ultra, every position-adjusted elapsed
interval included parity. The experiment remains opt-in.

Each chain passed 17,867,493 correctness checks. On 12,366 refusals from
seeded boundary states, Makoto and the matched Rust columns both preserved
the previous totals. The separate receipt-based Rust port changed totals
in 6,534 cases. This result depends on the order of writes in that port.
The batch uses pairs of 64-bit words and does not exercise the compiler's
128-bit division helper.

Point `v` at the matched archive. For a fresh run, replace
`--replay "$v/matched"` with `--out new-matched`. The replay checks the
primary batch, both linked Rust loops and distinct paired clock records
before calculating the results. The saved run returns 2 with
`--require-faster` because both missed mixes count toward the gate.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
python3.12 -OB "$bench/delta_runs.py" "$v/delta-run" --matched-only \
  --replay "$v/matched" --markdown --require-faster
```

## Bounded projection

The [bounded caller](projection.md) uses the same Makoto kernel and
projects each group of at most 65,535 receipts into reusable storage.
Its separate four-arm comparison includes generation, allocation,
projection and teardown. Keep these observations out of the kernel-only
clock files.

## Correctness and scope

* Native verification accepted 1,796 obligations with zero open or
  assumed and empty partial and intrinsic lists. Comparing IDs with
  count-first gives 1,059 identical propositions, 208 changed propositions,
  366 removed IDs and 529 new IDs. The frozen compiler reproduced all
  1,799 locked files and the C object. All 16 relinked Mach-O sections
  agreed. The complete executable hashes differed.
* Each Rust comparison passed 4,674 boundary batches against Makoto and
  the original Rust loop. An [additional test](delta_checks.py) exercises
  453 ledgers around the new bound, 201 retries, 192 resumed suffixes and
  nine invalid shapes. All 2,406 snapshots match the original Rust and
  independent integer calculations. Nine altered archives were rejected.
  These observations check the results without instrumenting branch selection.
* [Three seeds for each of seven workloads](seed_checks.py) give 21 million
  rows. All 624 snapshots agreed, including 96 refusals checked again as
  a prefix, refused row and suffix. Only the five valid workloads enter
  the additional timing runs. Their 240 boundary states come from the
  same independent integer oracle.
* The [proof scope](../../../../formal/native/reconciliation/README.md#deferred-maintenance)
  distinguishes source replay, the projected computation and the linked
  instructions. The [ARM64 proof](../../../../formal/native/reconciliation/README.md#deferred-arm64-execution)
  checks the batch. The [caller proof](../../../../formal/native/reconciliation/README.md#deferred-caller-and-first-refusal)
  connects all 16 calls to the final tuple or the first invalid row
  under the measured ABI and memory assumptions. The
  [driver extension](../../../../formal/native/reconciliation/README.md#receipt-array-to-closure)
  derives the 160 MB receipt array from a modeled generator and
  preserves it on both exits when storage is disjoint. Two fresh
  probes agreed on all 50 million live column bytes, 576 additional
  receipts, 61 growth checkpoints and 12 refusal and retry cases.
  They also checked all 13 defects for both receipt kinds, plus two
  unchanged payments that must still succeed.
* The [linked generator](../../../../formal/native/reconciliation/README.md#linked-receipt-generator)
  covers 133 words and six constants from the same executable. A
  separate interpreter agrees with the independent reference on all
  160 million generated bytes and one million generator states. The
  seven totals are independent of initial scratch. The first absent
  timestamp retains the original scratch word at offset 176, so keep
  the raw receipt buffer private.

  This qualification adds no timing samples. Native Linux timing
  and end-to-end service behavior remain open. These workloads cannot
  establish a language-wide performance or security ranking.

## Reproduce

Run from the repository root. Set `v` to the original study (the
`validation` directory of the outer archive) and `TOOLS`
to a trusted matching pair of compiler binaries. Use Python 3.12 for the
independent benchmark observations and a Kamotsu built from this checkout
on PATH or selected with `KAMOTSU`. The offline reader treats the archive
as data. `--independent` regenerates the 21 million rows.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
audit=formal/native/reconciliation
PYTHON=python3.12 bash "$audit/delta_archive.sh" --archive "$v" --independent
python3.12 -OB "$bench/delta_runs.py" "$v/delta-run" --replay "$v/study" --markdown
python3.12 -OB "$bench/seed_timing.py" "$v/delta-run" --delta --rust-delta \
  --replay "$v/hold-delta" --markdown
python3.12 -OB "$bench/seed_timing.py" "$v/delta-run" --delta \
  --replay "$v/hold-difference" --markdown
```

For fresh timings on the pinned Apple ARM64 toolchain, use new paths.
The generator also accepts `--checkout "$fixture" package` for the
corresponding original NiuePay source. The benchmark compiles a disposable
copy. Keep the same tools throughout.

```sh
python3.12 -OB "$bench/delta.py" "$v/run" package --mutants "$v/mutants.py"
python3.12 -OB "$bench/run.py" package --tools "$TOOLS" --thread-cpu \
  --samples 120 --archive delta-run --mutations
python3.12 -OB "$bench/delta_checks.py" delta-run --out threshold --controls
python3.12 -OB "$bench/seed_checks.py" delta-run --delta --out seeds --independent
python3.12 -OB "$bench/delta_runs.py" delta-run --out study > study.json
python3.12 -OB "$bench/mixes_controls.py" delta-run study/comparisons/delta/first \
  --delta --rust-delta
python3.12 -OB "$bench/seed_timing.py" delta-run --delta --rust-delta --out hold-delta
python3.12 -OB "$bench/seed_timing.py" delta-run --delta --out hold-difference
```

Append `--require-faster` to the comparison or additional timing commands
to exit with status 2 if any elapsed comparison misses its gate. Retain
the original files and full run order when repeating a measurement.


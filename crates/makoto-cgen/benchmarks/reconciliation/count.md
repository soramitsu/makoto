# Reading the count first in NiuePay reconciliation

The [count-first variant](count_first.py) improved the full-width carry case.
It still missed the speed gate on 95% maintenance in every matched run.
Keep it opt-in. Both it and the [grouped variant](grouped.md) remain
unreviewed S0 library experiments on Makoto 0.2.0, profile `makoto-linear/4`.

## Implementation

In `record_batch`, the fast loop reads `count[i]` before `kind[i]`.
The shape checks for all eight immutable columns and the loop bound
precede both reads. The arguments to the row routine keep their order.
In `record_room`, payments come first. Maintenance still checks the
amount before the count, and now checks the count before the flags.
A bad amount returns 1 even when other fields are wrong. An incorrect
maintenance count and incorrect flags both return 2. The public contracts,
checked fallback and prefix returned on failure are unchanged.

On the measured Apple ARM64 binary, words 66–112 of the fast loop use
no stack accesses. A successful nonfinal maintenance row takes 24
instructions, down from 27. A payment takes 29 in either build. There
is a size cost. The function grew from 280 to 299 words. The frame
remained 128 bytes. These are properties of the linked functions and
the compiler versions in the archive. Other targets may schedule the
same Makoto source differently.

The choice followed exploratory measurements of several source orders,
including ones that produced identical code. Those measurements informed
selection only. The comparisons below use the released candidate.
The timed rows repeat across trials. The separate 21 million rows
described below test correctness only.

## Timings on 14 December 2026

Apple M1 Ultra, macOS 27.2.1, Apple clang 21.0.0, rustc 1.97.1.
Each pair processes one million synthetic receipts. Construction of
columns, proof time, storage and network traffic are outside the clock.

**Chained calls** pass the output record into the next of 16 slices.
The three arms rotate through six orders. Each entry below reports
the median paired Rust columns time divided by Makoto time over 120
pairs. The original Rust columns gave **1.3414×** elapsed and 1.3352×
thread CPU. Giving Rust the same guarded subtraction and a single
writeback per call narrowed the gap.

| Matched Rust | Elapsed speedup | Makoto wins | CPU speedup |
| --- | ---: | ---: | ---: |
| First | 1.0152× | 85 | 1.0148× |
| Repeat | 1.0163× | 100 | 1.0164× |
| Recheck first | 1.0166× | 96 | 1.0170× |
| Recheck repeat | 1.0171× | 88 | 1.0171× |

**Independent slices** reset the accumulator between calls. Each table
cell gives the median paired elapsed time of count-first divided by the
matched Rust time. **Below 1 favors Makoto.** Each cell uses 120 pairs.

| Input | First | Repeat | Recheck first | Recheck repeat |
| --- | ---: | ---: | ---: | ---: |
| Retail | 1.0109 | 0.9841 | 0.9837 | 0.9863 |
| Balanced | 0.9812 | 0.9800 | 0.9794 | 0.9791 |
| 95% payment | 1.0053 | 0.9866 | 0.9900 | 0.9896 |
| 95% maintenance | 1.2682 | 1.0154 | 1.0139 | 1.0104 |
| Full-width carries | 0.9902 | 0.9782 | 0.9798 | 0.9793 |
| Late mismatch | 0.9861 | 0.9872 | 0.9871 | 0.9862 |
| Late overflow | 0.9567 | 0.9592 | 0.9569 | 0.9586 |
| Passed | 4/7 | 6/7 | 6/7 | 6/7 |

A pass requires a favorable median and a strict majority of wins.
Each campaign has two matched chains and 14 distribution comparisons.
Both reports also show the same primary run. Counting that run once
gives **3,960 pairs** against Rust. The strict gate fails both campaigns.

Contention matters here. One-minute load averages during the first two
distribution runs ranged from 292 to 363 on a 20-core host at the recorded
endpoints. On the recheck they ranged from 58 to 77. In chronological
order, 500, 117, 163 and 176 of 840 pairs had at least one elapsed
time above twice that arm's CPU time. All samples remain in the tables.
The first maintenance-heavy elapsed ratio was 1.2682 while the CPU
ratio was 1.0400. The [order diagnostics](paired_stats.py) give each
position in a rotation equal weight and include sign-based intervals.
Those intervals assume stable independent observations within a position.
The adjustment covers positions within one clock and row. It does not
cover selecting among implementations or workloads.

### Two additional runs

The caller audit adds 1,920 comparisons using the same released
count-first code and Rust subtraction control. The third campaign
brings the total to **5,880 pairs** against Rust, counting the
original comparison once.

| 120 pairs per comparison | First | Repeat |
| --- | ---: | ---: |
| Chain, Rust/Makoto median elapsed | 1.0210× | 1.0103× |
| Chain, Makoto wins | 81 | 74 |
| Chain, Rust/Makoto median thread CPU | 1.0159× | 1.0108× |
| Independent slices passing elapsed gate | 6/7 | 3/7 |
| 95% maintenance, Makoto/Rust median elapsed | 1.0165 | 1.0508 |
| 95% maintenance, Makoto/Rust median thread CPU | 1.0165 | 1.0143 |

All six chain medians favor Makoto. All six maintenance-heavy slice
runs miss the gate. The last repeat also missed retail, 95% payments
and late mismatch. The load average rose from 69 to 88 during the
first slice run and from 105 to 127 during the repeat on 20 cores.
For both additional chains the order-adjusted elapsed intervals
include parity. The small median leads need quieter replication.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
v=target/services-02/7f2d9dfc-closure
python3.12 -OB "$bench/count_runs.py" "$v/validation/count-run" --replay "$v/local" --markdown
```

For a fresh Apple ARM64 run use `--out NEW_DIRECTORY` in place of
`--replay "$v/local"`. The retained comparison exits 2 when
`--require-faster` is added.

### Direct comparison with grouped Makoto

Both versions use the same
input buffers. The driver alternates execution order and reverses object
link order in a second build. In both builds the linked batches matched
their archived bytes. Rust computes the expected results outside the
timed sections. These 1,680 extra pairs isolate the trade-off between
the two versions. Values above 1 favor count-first.

| Grouped time divided by count-first time | Count linked first | Grouped linked first |
| --- | ---: | ---: |
| Retail | 0.9927× | 0.9941× |
| Balanced | 1.0172× | 1.0182× |
| 95% payment | 0.9678× | 0.9641× |
| 95% maintenance | 1.0553× | 1.0572× |
| Full-width carries | 1.0182× | 1.0177× |
| Late mismatch | 0.9925× | 0.9901× |
| Late overflow | 0.9473× | 0.9475× |

The maintenance gain over grouped was insufficient to catch matched Rust.
The payment and overflow costs also make a default change hard to justify.
A quiet host and a native Linux service run remain open.

## Checks beyond the timed inputs

* Native verification replayed 1,633 proofs with empty assumption,
  partial and intrinsic lists. Forty-three changed sources failed in
  their edited functions. The [machine audit](../../../../formal/native/reconciliation/README.md#count-first-reconciliation)
  checks this particular Core and ARM64 binary under its documented assumptions.
* The boundary suite checked 4,674 batches. Three additional seeds
  per distribution exercise 336 whole slices. For each of the 96
  refusals a separate run checks the accepted prefix, refused row
  and remaining suffix from zero. Both Rust references, Makoto and
  [independent Python sums](seed_checks.py) agreed on 624 snapshots.
  The matched Rust validator agreed with the original on all 9,437,184
  decisions. The independent prefix sums matched the 112 states in
  the timed fixture. A deliberately wrong waiver failed before timing.
* The [Linux guest checks](linux.md) agreed on all 35 result lines,
  including the expected 8,208 mismatches for the deliberately incorrect
  control. Only the batch symbol changed among the compared exports.
  It shrank from 1,136 to 1,048 bytes on AArch64 and 1,652 to 1,522
  bytes on x86-64. The earlier native Linux timing kit targets grouped.

## Reproduce

Use matching trusted tools from `7f2d9dfc`, fresh output names, and the
same Apple ARM64 toolchain for new timings. The [task list](../../../../docs/native-proof-tasks.md#niuepay-count-first-reconciliation-on-2026-12-14)
includes fresh proof and locked rebuild commands. The source generator
writes only the specified output. New timing runs execute local code.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
v=target/services-02/7f2d9dfc-validation
python3.12 -OB "$bench/count_first.py" "$v/run" count-package --mutants "$v/mutants.py"
python3.12 -OB "$bench/run.py" count-package --tools "$TOOLS" \
  --thread-cpu --samples 120 --mutations --archive count-run
python3.12 -OB "$bench/count_runs.py" count-run --out trials > trials.json
python3.12 -OB "$bench/seed_checks.py" count-run --count --out seeds --independent
python3.12 -OB "$bench/count_pair.py" "$v" --out pair --markdown
python3.12 -OB "$bench/mixes_controls.py" "$v/count-run" \
  "$v/recheck/comparisons/difference/first" --count --difference
```

To generate the candidate from the external checkout instead, use
`python3.12 -OB "$bench/count_first.py" --checkout "$fixture" count-package`.
To read the retained data without running its binaries, use

```sh
for study in "$v" "$v/recheck"; do
  python3.12 -OB "$bench/count_runs.py" "$v/count-run" --replay "$study" --markdown
done
python3.12 -OB "$bench/count_pair.py" "$v" --replay "$v/paired" --markdown
python3.12 -OB "$bench/seed_checks.py" "$v/count-run" --count --replay "$v/seeds" --independent
python3.12 -OB "$bench/room_linux_tests.py" --archive "$v"
```

Add `--require-faster` to either timing reader to enforce every elapsed
comparison. Both commands exit 2 on these results. The recheck reuses
the primary chain. Its other four trial streams are distinct.

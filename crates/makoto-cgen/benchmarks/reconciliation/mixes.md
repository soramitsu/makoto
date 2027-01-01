# Reconciliation across receipt distributions

This companion to the [retail benchmark](README.md) compares two implementations
of the same batch operation on eight shared input columns. It reuses the
generated C, FFI, optimized transactional Rust `ref_record` and compiler flags
from the archived `7f2d9dfc-batch` run. The archive adds one executable, a
driver linked with that C object. The reader checks the object digest and uses
the native [image host](../../../../formal/native/reconciliation/batch_image/README.md)
to compare all 728 bytes of `record_batch` with the audited executable.
This identity check covers the kernel. It does not extend a source certificate
to the driver, the reference implementation or the timings.

The [payment experiment](payment.md) uses a different verified 748-byte body.
It includes an additional Rust comparison with the same payment shortcut
and a joint speed gate. The results below refer to the earlier variants.

The [batch capacity experiment](capacity.md) adds a third Rust control
with the same capacity check and checked fallback as the Makoto code.
Its six runs use a separately pinned 1,160-byte linked function.

## Reproduce

The first commands read the original archive. The reader pins the archived
driver, its three helper files, the original executable and the C object by
SHA-256. It never runs an archived executable. The last command times the
same seven distributions again with the [Makoto driver](README.md#reproduce-locally).
Supply a fresh output directory.

All scripts in this directory call the Makoto readers through
[native.sh](native.sh). Set `KAMOTSU` to a package compiler that matches the
checkout. The launcher then builds each reader once per process. To use built
readers, set `MACHO_IMAGE`, `TIMED_CLOSURE`, `BATCH_ADAPTER` and the other
variables that `sh native.sh --help` names.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
base=target/services-02/7f2d9dfc-batch/run
out=DIRECTORY   # the retained trials of these seven distributions
python3 -B "$bench/mixes.py" "$base" --replay "$out"
python3 -B "$bench/mixes_controls.py" "$base" "$out"
sh "$bench/driver/study.sh" --references original "$base/kernel.c" new-mixes
```

For an archived relink of the original run, pass `--rebuilt` to the first two
commands. This accepts differences in whole-file linker metadata. The
original source, C object, driver, flags and linked function must still
match their pins. Replay requires the primary executable used for that
measurement. The default checks the original archived whole-file hash too.

The replay checks the input hashes, linked instructions, exact prefix trace,
measurement log, trial count, run order, positive clocks and recomputed
statistics. The manifest helps detect accidental changes. Authenticating the
host and the original clock readings remains outside the check. The controls
reconstruct every expected prefix in Python with unbounded arithmetic and
exercise malformed records and a mismatched body. The driver test builds a
separate program with an altered [oracle](driver/control.mkt). Crediting a
maintenance waiver as collected must fail before the first timed pair.

## Workloads and checks

Each profile fixes the xorshift64* stream at `0x0123456789abcdef`. Both arms
read the same million rows in 16 **independent** calls, 15 of length 65,535
and one of length 16,975. This keeps the amount of work equal when a call
refuses its last row. The primary benchmark instead carries totals from one
call to the next. Column construction, the sum oracle, correctness checks
and file I/O are outside timing. Each timed arm includes initialization,
the batch calls and returning all 16 results.

| Profile | Accepted maintenance | Accepted payments | Input change |
|---|---:|---:|---|
| retail | 199,782 | 800,218 | Original retail stream |
| balanced | 500,551 | 499,449 | Equal kind probabilities, retail amounts |
| payment95 | 49,945 | 950,055 | 95% payments, retail amounts |
| maintenance95 | 950,114 | 49,886 | 95% maintenance, retail amounts |
| carry | 501,638 | 498,362 | Equal kind probabilities, full-width amounts and payment counts |
| mismatch | 199,779 | 800,205 | Final payment in every retail batch has fee 10, assessment 11 |
| overflow | 199,779 | 800,205 | Final payment adds one to a full 128-bit fee total |

The carry profile makes 999,575 low-limb carries across five accumulators.
To reproduce the count, sum the high 64 bits of scheduled, collected, waived,
qualifying and fees over the 16 carry rows of `prefixes.csv`. In the overflow
profile each starting fee balance is the maximum 128-bit value less that
batch's accepted fees. All other balances start at zero.

Every warmup and measured call must return the expected accepted count, code
and all seven totals. The two late failures must leave 999,984 accepted rows
in total and produce exactly 16 refusals, with code 3 for mismatched fees or
5 for overflow. Before timing each of those batches, both arms also run the
accepted prefix alone and then the refused row alone from the expected state.
The refused row must leave even the earlier counter and payment-count fields
unchanged.

## Measurement

The driver runs one warmup cycle, then 30 measured cycles per profile.
Each cycle orders the arms MR, RM, RM, MR, with M for Makoto and R for Rust.
The same input is reused throughout. `trials.csv` retains elapsed and thread
CPU nanoseconds for every measured arm, including interruptions. Ratios are
medians of the 120 **paired Makoto / Rust** times per profile and clock.
Values below one favor Makoto. Wins count strictly smaller times. Separate
arm medians in ns per examined row use all one million rows, including
refusals. `report.json` also preserves ratio ranges, ties and medians by
order. The fixed workload sequence and repeated inputs limit generalization.

### Require a win on every workload

Add `--require-faster` to a measurement or replay command to apply the
primary elapsed-time rule to each profile separately. The paired
Makoto-to-Rust median must be below one and Makoto must win strictly
more than half the pairs. The command retains all reports and exits
with status 2 if any profile misses either condition. Thread CPU time
remains diagnostic. The original missed this gate on `carry` in both
runs. The wrapping helper missed it on all seven profiles.

## Results on 2026-12-13

The original release had a lower median time than Rust columns in **six
of seven** workloads on both runs. Frequent low-word carries reversed the
result. We also tried a [two-word addition](carry.mkt) that propagates the
carry using wrapping arithmetic. The helper checks for high-word overflow
before returning a value. Its specification and all the callers are unchanged.
Clang emitted five pairs of ADDS and ADCS in the new batch function.

Each cell gives **elapsed / thread CPU** as separate paired time ratios
(Makoto divided by Rust columns). A ratio of 0.89 means Makoto used 11%
less time. Each column contains 120 pairs per row. No samples were removed.

| Profile | Original A | Original B | Wrapping helper |
|---|---:|---:|---:|
| Retail | 0.8931 / 0.8923 | 0.8893 / 0.8899 | 1.0233 / 1.0657 |
| Balanced | 0.9747 / 0.9774 | 0.9753 / 0.9749 | 1.0388 / 1.0602 |
| 95% payment | 0.8113 / 0.8117 | 0.8092 / 0.8094 | 1.0081 / 1.0077 |
| 95% maintenance | 0.7827 / 0.7823 | 0.7845 / 0.7844 | 1.0213 / 1.0062 |
| Full-width carry | 1.9749 / 1.8700 | 1.8677 / 1.8697 | 1.5066 / 1.0714 |
| Late mismatch | 0.8896 / 0.8906 | 0.8906 / 0.8912 | 1.0630 / 1.0629 |
| Late overflow | 0.8922 / 0.8920 | 0.8893 / 0.8890 | 1.0616 / 1.0612 |

All three runs used an Apple M1 Ultra, Apple Clang 21.0.0 and Rust 1.97.1.
The one-minute load averages at the start and end were 348 and 448 for A,
11 and 15 for B, and 504 and 501 for the wrapping helper. In the carry
workload the original had zero CPU wins in either run. The experiment won
33 of 120 CPU comparisons and 49 of 120 elapsed comparisons. Interruptions
affected elapsed times severely. The three runs were separate experiments,
so the ratios against Rust carry more information than cross-run differences
in raw times.

**Keep the original for the retail workload.** In the primary benchmark
that chains the 16 batches, the wrapping version won 35 of 120 elapsed
comparisons against Rust columns. Its median Rust-to-Makoto speedup was
0.9362× elapsed and 0.9415× CPU. The primary speed gate failed. This
experiment remains opt-in. The alternative source does not update the
NiuePay checkout or its lock.

### Reproduce the wrapping experiment

Use the original run as `base` and the matching frozen compiler directory
as `TOOLS`. The rejection driver is from the same NiuePay fixture.
The preparation script adapts the one changed mutation so it still
credits one extra unit on carry.

```sh
fixture=../niue-payments/niue-makoto/money/reconciliation
python3.12 -OB "$bench/carry.py" "$base" carry-package \
  --mutants "$fixture/rejection/mutants.py"
python3.12 -OB "$bench/run.py" carry-package --tools "$TOOLS" --samples 120 \
  --references original --mutations --out new-carry
python3.12 -OB "$bench/mixes.py" carry-run --carry --replay carry-mixes
python3.12 -OB "$bench/mixes_controls.py" carry-run carry-mixes --carry
```

The separate [proof checks](../../../../formal/native/reconciliation/README.md#comparing-the-two-releases)
verify the carry release, compare the two Core programs and check both
machine-code bodies. The two-word helper needs its own release and
machine proof. The seven-profile driver rechecks function identity and
output traces. Its timings and outer loop remain empirical.

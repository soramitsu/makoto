# Fee loads before the count

The [Makoto package generator](collected.py) starts with the
[kind-first kernel](leading.md). On the room-available path the compiler
can start loading both sides of the first payment comparison before
the count. The collected amount stays live for the fee check and the
credit. Each index keeps its bounds check. Argument order, failure
priority and publication are unchanged.

```makoto
let k = kind[i];
let c = collected[i];
let s = scheduled[i];
let n = count[i];
let w = waived[i];
```

The two complete ARM64 text sections each differ from their kind-first
counterpart in 12 bytes across ten words of `record_batch`. Words 762 and
764 exchange the count and collected loads. Words 784, 785, 787, 788,
796 and 894 change the assessment, credit and refusal registers. Words
805 and 806 exchange the mixed path's two fee loads. The payment branch
proves `s == c` before reusing the collected value. The [linked
comparison](../../../../formal/native/reconciliation/payment_verify.sh)
checks every byte of both instruction sections and pins the Rust control.

## Apple M1 Ultra on 2026-12-18

Both builds passed 18/18 elapsed blocks against the
[matched safe Rust loop](valid_first_rust.rs.in). Each row spans four
blocks of 120 paired samples. Each arm processes one million synthetic
receipts. A block passes with a median paired elapsed ratio below one
and at least 61 elapsed wins. The ratios divide Makoto time by Rust
time. CPU time is diagnostic.

| Workload | Elapsed ratio | CPU ratio | Elapsed wins | Passes |
| --- | ---: | ---: | ---: | ---: |
| Retail | 0.9641–0.9910 | 0.9887–0.9923 | 71–88 | 4/4 |
| Balanced | 0.9815–0.9890 | 0.9814–0.9859 | 64–100 | 4/4 |
| 95% payment | 0.9926–0.9992 | 0.9948–0.9965 | 62–70 | 4/4 |
| 95% maintenance | 0.9871–0.9991 | 0.9933–0.9969 | 62–83 | 4/4 |
| Full-width carries | 0.9826–0.9889 | 0.9832–0.9906 | 71–96 | 4/4 |
| Mismatch | 0.9933–0.9973 | 0.9935–0.9969 | 66–87 | 4/4 |
| Overflow | 0.9644–0.9728 | 0.9658–0.9722 | 78–113 | 4/4 |
| Chained first | 0.9903–0.9942 | 0.9899–0.9930 | 72–89 | 4/4 |
| Chained repeat | 0.9901–0.9981 | 0.9880–0.9964 | 66–80 | 4/4 |

Makoto won 2,760 of 4,320 elapsed pairs. The median of the 36 block
medians was 0.99036. The closest block was 0.99920. All 124 pairs where
either arm took over twice its thread CPU time remain in the result.
One-minute load averages ranged from 28.14 to 45.78 on the shared host.

The [order diagnostic](paired_stats.py) gives every position in the
rotation equal weight and reports Rust time divided by Makoto time.
It favored Makoto in 35/36 elapsed blocks and 36/36 CPU blocks. The
first balanced block in the original build favored Rust on elapsed
time, with a speedup of 0.9899. Only four of the 36 elapsed intervals
at 95% excluded a tie, all in Makoto's favor. These intervals assume
stable independent observations within each position and do not
account for tuning across schedules. The 36/36 gate counts the pooled
paired medians and wins shown above.

Development pilots screened seven more orders on these data. The
kind-first study originally passed 34/36, then 35/36 on two new builds
(`niuepay-leading-confirm`). Loading [scheduled before count](scheduled.py)
while leaving collected after count passed 35/36 twice
(`niuepay-scheduled` and `niuepay-scheduled-confirm`). The first missed
a chained repeat and the second missed retail. Each study has a separate
`-rebuild`. All four blocks for each row above come from the same
collected-first schedule. No results were pooled across schedules.
The narrow margins, shared host and tuning on this fixture warrant
independent replication with different inputs and machines. This
benchmark covers the aggregation kernel and excludes service I/O.

A [follow-up with three new studies](order.md) tests repeatability and
gives a joint replay command. The 600-pair study and the most recent
120-pair study passed both tests across all 36 blocks.

## Reproduction

The following checks both retained timed links, inputs, selector
boundaries, integer snapshots and all 36 elapsed blocks. It rejects
a repeated timing block and exits 2 on a performance miss.

Repeat replay uses the [Makoto clock checks](../../../../formal/native/reconciliation/payment_links/src/timing.mkt).
Use a `kamotsu` built from this checkout on `PATH` or set `KAMOTSU` to its path.

```sh
b=crates/makoto-cgen/benchmarks/reconciliation
e=target/services-02
run="$e/niuepay-collected"
python3.12 -OB "$b/collected.py" --replay "$run" \
  --repeat-archive "$run-rebuild" --require-faster
for csv in "$run"/*/*/trials.csv "$run-rebuild"/*/*/trials.csv; do
  echo "$csv"
  python3.12 -OB "$b/paired_stats.py" --csv "$csv" --markdown
done
```

For a fresh pair, follow the [frozen release procedure](residual.md#replay)
with `collected.py` in place of `residual.py`. Run `--measure` twice
into different new directories and replay them together. The driver checks
1,960 selector batches and 2,406 snapshots before collecting samples.
The [machine audit](../../../../formal/native/reconciliation/README.md#collected-first-fees-and-linked-caller)
also binds the repeat's mapped sections to the pinned release.
This experiment does not change compiler defaults or a deployed service.

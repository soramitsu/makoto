# Checking valid receipts before classifying failures

The [adaptive experiment](adaptive.md) lost to the deferred Rust loop on
both skewed mixes. This opt-in follow-up keeps its selector, public
specification, capacity checks and mixed path. It changes only the path
for small batches or samples with few kind changes. The default package
is unchanged.

The [new validation order](valid_first.mkt) checks all conditions for
success before updating the totals. A valid payment has zero waiver, so
the scheduled and collected amounts must be equal. Maintenance checks
that collection does not exceed the scheduled amount before subtracting
it. If a row fails, the code checks conservation first, even for an
unknown kind. It publishes the accepted prefix and leaves the refused
row out of the totals. All state stays local to the call or in the
caller's totals.

Against [safe Rust with the same algorithm](#rust-with-the-same-algorithm),
Makoto led on two of nine workloads. Against the previous Rust control,
Makoto led on all nine. The two comparisons answer different questions.

## Deferred Rust control on 17 December 2026

On an Apple M1 Ultra with Apple Clang 21.0.0 and rustc 1.97.1, Makoto
passed **36 of 36 elapsed-time comparisons** against the same
[deferred Rust implementation](delta.rs.in). Each of two builds ran
the seven input mixes and two chained trials twice. Each comparison
used 120 paired samples, with one million synthetic input rows per
sample. No samples were removed.

Each cell shows the range of the four per-run median Makoto/Rust time
ratios, followed by the range of Makoto wins out of 120. A pass requires
an elapsed ratio below one and more than 60 elapsed wins in that run.
Thread CPU time is diagnostic. The ranges describe observed runs and
carry no statistical confidence level.

| Workload | Elapsed ratio (wins) | Thread CPU ratio (wins) |
| --- | ---: | ---: |
| Retail | 0.9330–0.9349 (100–112) | 0.9331–0.9356 (106–112) |
| Balanced | 0.9103–0.9152 (89–95) | 0.9123–0.9146 (103–106) |
| 95% payment | 0.9504–0.9548 (89–97) | 0.9493–0.9548 (99–103) |
| 95% maintenance | 0.9743–0.9837 (71–95) | 0.9794–0.9906 (69–93) |
| Full-width carries | 0.9151–0.9194 (88–98) | 0.9154–0.9203 (91–109) |
| Mismatch | 0.9323–0.9414 (82–105) | 0.9343–0.9391 (90–106) |
| Overflow | 0.9741–0.9775 (88–110) | 0.9731–0.9780 (94–111) |
| Chained first | 0.9324–0.9366 (91–104) | 0.9326–0.9370 (100–111) |
| Chained repeat | 0.9316–0.9365 (98–108) | 0.9331–0.9369 (100–113) |

The [seven mixes](mixes.rs) start each batch independently and rotate
the two implementations through four positions. The [chain](main.rs)
carries balances across batches and rotates three implementations
through six orders. Its Rust columns arm is the comparison here. The
separate Rust receipts arm also runs in those trials.

The narrowest margin was on 95% maintenance. Across all comparisons
the elapsed medians ranged from 0.9103 to 0.9837 and thread CPU medians
from 0.9123 to 0.9906. The host was busy, with one-minute load averages
around 65–185 at the recorded endpoints. We screened several validation
orders on these synthetic mixes before the full runs. Both studies use
the same input distributions on one host. A quiet-host repeat and
independent workloads remain open. The results compare these two
implementations and do not establish a language-wide advantage.

## Rust with the same algorithm

The [second control](valid_first_rust.rs.in) gives safe Rust both the
same selector and the same order of row checks. This changes the
performance conclusion. **Makoto passed 4 of 18 comparisons**. Both
elapsed time and thread CPU time favored Makoto on 95% maintenance
and overflow. Rust led the other seven workloads in both runs.

These ratios divide Makoto time by Rust time. Each pair of numbers
gives the first and repeat median across 120 paired observations.

| Workload | Elapsed | Thread CPU |
| --- | ---: | ---: |
| Retail | 1.0178 / 1.0145 | 1.0148 / 1.0143 |
| Balanced | 1.0995 / 1.0940 | 1.0993 / 1.0939 |
| 95% payment | 1.0180 / 1.0176 | 1.0175 / 1.0177 |
| 95% maintenance | 0.9406 / 0.9448 | 0.9410 / 0.9447 |
| Full-width carries | 1.0968 / 1.0938 | 1.0957 / 1.0938 |
| Mismatch | 1.0140 / 1.0125 | 1.0126 / 1.0124 |
| Overflow | 0.9689 / 0.9719 | 0.9667 / 0.9708 |
| Chained first | 1.0173 / 1.0191 | 1.0203 / 1.0185 |
| Chained repeat | 1.0168 / 1.0154 | 1.0166 / 1.0172 |

The [matched reader](valid_first_rust.py) checks identical Makoto
instructions, the new Rust loops, selector and boundary cases, and
unchanged call ranges. It reads all 18 timing blocks. The independent
replay exits successfully when the data agree, including losses. A
fresh measurement returns status 2 when any elapsed gate is missed.

```sh
b=crates/makoto-cgen/benchmarks/reconciliation
e=target/services-02
python3.12 -OB "$b/valid_first_rust.py" --replay "$e/niuepay-valid-first-rust"
python3.12 -OB "$b/valid_first_rust.py" --measure "$(mktemp -d)/matched" \
  --base "$e/niuepay-valid-first"
```


The [payment-first follow-up](payment_first.md) reduces the largest
observed deficit to 2.39% against this same control. It also checks the
released fast-row functions and the smaller 989-instruction kernel.

## Evidence and limits

The staged S0 compiler rebuilt the library and independently replayed
all 1,738 native source obligations with no assumptions. The specification
has no review approval. Source replay and measurements alone do not prove
that compiled machine code implements the specification. The selector
may read kind bytes beyond a refusal. There is no timing privacy claim.

The separate [linked machine audit](../../../../formal/native/reconciliation/README.md#adaptive-and-valid-first)
checks 58 local paths through the 1,008-word batch and all 16 chained
calls. Its Lean proof of composition assumes four local equations. The
instruction lift and the translation to those equations remain trusted.

Each archive includes 1,960 selector cases with 8,347,920 accepted rows
and 2,406 snapshots from 453 ledgers checked against integer totals.
Each chained execution checked 17,867,493 observations. The
[archive reader](valid_first_checks.py) checks the C and object hashes,
the full instruction sections of all four drivers, the linked Makoto and
Rust routines, the adapter, the 16 timed calls and the raw clocks. The
repeated runs within each archive used byte-identical timing executables.
The fresh links reproduced all instruction sections. Other executable
metadata can vary between builds.

## Reproduction

From the repository root, replay both saved studies without executing
any archived program. The reader rejects reuse of a complete ordered
block of 120 paired wall and CPU timings, including across archives and
workload labels. Individual clock values can recur. Passing the same
archive twice should fail on the repeated retail block.

```sh
b=crates/makoto-cgen/benchmarks/reconciliation
e=target/services-02
python3.12 -OB "$b/valid_first_checks.py" \
  --replay "$e/niuepay-valid-first" \
  --repeat-archive "$e/niuepay-valid-first-rebuild"
python3.12 -OB "$b/paired_stats_test.py"
```

To generate a new package and repeat the measurements, use the matching
Apple ARM64 compilers, the original delta archive and a trusted matching
Makoto tool pair. Set `tools` to the directory containing that pair.
The measured guarded emitter had build fingerprint `6f6c74ec`. Use a
fresh directory for each study. A measurement exits with status 2 if
any elapsed comparison misses the gate. Keep the resulting data in
either case.

```sh
base="$e/niuepay-range-checks/base"
work=$(mktemp -d)
python3.12 -OB "$b/valid_first.py" "$base" "$work/package"
"$tools/kamotsu" --package "$work/package" build --release --native-proofs --unreviewed
artifact="$work/package/target/release/niue_fee_reconciliation"
"$tools/kamotsu" --package "$work/package" verify --unreviewed "$artifact.ofuda" "$artifact"
"$tools/makotoc" emit-c --library --release "$work/package" > "$work/kernel.c"
python3.12 -OB "$b/valid_first_checks.py" --measure "$work/study" \
  --base "$base" --kernel "$work/kernel.c"
```

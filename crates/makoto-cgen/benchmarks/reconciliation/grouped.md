# Grouping checked maintenance additions

The [grouped variant](grouped.py) changes the implementation of
`record_one` and `record_room` in the [capacity fixture](capacity.md).
The public contracts, the order of refusals, and the payment path stay
the same. This is a disposable NiuePay library on Makoto 0.2.0,
`makoto-linear/4`, unreviewed stage S0.

## Two changes to the row

For a maintenance row, first check that the collected amount fits
within the scheduled amount. Their difference must equal the waiver.

```makoto
if c > s {
    return 1;
}
if s - c != w {
    return 1;
}
```

Checking the borrow matters. With scheduled zero and collected
`2^64 - 1`, a wrapping subtraction could make a waiver of one appear
valid. The revised check rules this out before subtracting.

Near the limit a batch can enter the checked loop even if some or all
of its rows fit. Compute three independent options before inspecting
any of them.

```makoto
let a1 = add_wide(t.maintenance_scheduled, s);
let a2 = add_wide(t.maintenance_collected, c);
let a3 = add_wide(t.maintenance_waived, w);
```

The calls only read their operands. Match the three results in the
original order. A refusal leaves every total at its value before this
row, including when only the last addition overflows. On ARM64 the
compiler can schedule the three carry chains together and test the
waived total first. All three amount overflows have the same outcome.

## Source and machine checks on 14 December 2026

Independent native replay accepted **1,633 of 1,633** proofs. The
assumption, partial and intrinsic lists were empty. Compared with the
1,635-goal capacity package, 857 IDs kept their propositions and 58
changed propositions. All 915 shared IDs received new evidence. The
720 retired and 718 added IDs occur only in the two modified functions.
The 527 batch propositions all survived unchanged. The unmodified
package passed and the checker rejected all 43 source mutations.

A clean locked rebuild reproduced 1,636 files including the lock. The
emitted C and object were identical. Relinking reproduced all 16 Mach-O
sections and the called batch function. Whole-file hashes differed.
The function shrank from 290 to 280 ARM64 instructions and the private
frame grew from 112 to 128 bytes. The [independent audit](../../../../formal/native/reconciliation/README.md#grouped-maintenance)
documents which byte-level interfaces are checked, the 33 loop paths
and the remaining assumptions.

## What the timings measure

Each chained run processes a million synthetic receipts in 16 calls
and carries the record forward. Its three arms rotate through all six
orders in each cycle. The primary run against the original Rust columns
won **114 of 120** elapsed comparisons with a **1.3541×** median paired
speedup. The other runs progressively give Rust the same optimizations.
The Rust receipt port stays in the comparison throughout.

| Rust column control | First elapsed speedup | Repeat | First CPU speedup | Repeat |
| --- | ---: | ---: | ---: | ---: |
| Payment shortcut and capacity check (`headroom`) | 1.0415× | 1.0443× | 1.0425× | 1.0422× |
| Also local totals and one writeback (`local`) | 1.0455× | 1.0465× | 1.0445× | 1.0457× |
| Also the guarded subtraction (`difference`) | 1.0214× | 1.0174× | 1.0205× | 1.0182× |

Speedups are medians of paired Rust/Makoto times. Against `difference`
the chained runs won 93 and 103 of 120 elapsed pairs.

For the [seven distributions](mixes.md), each slice starts from
its designated input record. **Below one favors Makoto** in the next
table. The entries are paired elapsed Makoto/Rust time ratios in the two
runs, with 120 pairs per distribution in each run.

| Input | Headroom | Local | Difference | Difference CPU |
| --- | ---: | ---: | ---: | ---: |
| Retail | 0.9561 / 0.9554 | 0.9572 / 0.9662 | 0.9967 / 0.9700 | 0.9937 / 0.9884 |
| Balanced | 0.9797 / 0.9763 | 0.9711 / 0.9632 | 0.9971 / 0.9983 | 0.9983 / 0.9977 |
| 95% payment | 0.9339 / 0.9347 | 0.9414 / 0.9427 | 0.9511 / 0.9444 | 0.9520 / 0.9550 |
| 95% maintenance | 0.9602 / 0.9515 | 0.9608 / 0.9706 | **1.0744 / 1.0642** | **1.0735 / 1.0649** |
| Full-width carries | 0.9731 / 0.9766 | 0.9712 / 0.9711 | **1.0019 / 1.0087** | 0.9976 / 0.9969 |
| Late mismatch | 0.9540 / 0.9571 | 0.9709 / 0.9679 | 0.9610 / 0.9820 | 0.9759 / 0.9798 |
| Late overflow | 0.9442 / 0.9457 | 0.9312 / 0.9256 | 0.9064 / 0.9100 | 0.9052 / 0.9106 |

Each distribution needs a paired elapsed median below one and more
than 60 wins in **each** trial. The joint check exits 2. With `difference`
the maintenance-heavy case won 25 and 42 pairs. Carry won 59 and 58.
The carry result changes direction on thread CPU time. The elapsed
retail and balanced margins also depend on which arm runs first.
Maintenance is the clearest remaining performance gap.

The Apple M1 Ultra was heavily loaded during the extended comparisons.
The one-minute load averages at distribution run boundaries ranged from
134 to 605. Retain all pairs, both order splits and both clocks.
The two earlier, quieter capacity runs reproduced the late-overflow
loss against `headroom`. Do not use timing differences across those runs
to estimate the gain. Eight exploratory variants informed the choice of
this candidate. The tables use separate 120-pair trials. The corpus is
synthetic and the release covers only this library.

## Reproduce

Use a trusted copy of the pinned NiuePay fixture and the matching
`7f2d9dfc` release tools, with Lean and elan outside the native tool
path. Supply fresh output paths. See [the primary benchmark](README.md)
for the toolchain setup. The comparison also works with the preserved
`grouped-run` from the bundle.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
fixture=../niue-payments/niue-makoto/money/reconciliation
python3.12 -OB "$bench/grouped.py" --checkout "$fixture" grouped-package
python3.12 -OB "$bench/run.py" grouped-package --tools "$TOOLS" \
  --thread-cpu --samples 120 --mutations --archive grouped-run
python3.12 -OB "$bench/grouped_runs.py" grouped-run --out study > study.json
python3.12 -OB "$bench/grouped_runs.py" grouped-run --replay study --markdown
python3.12 -OB "$bench/mixes_controls.py" grouped-run \
  study/comparisons/difference/first --grouped --difference
python3.12 -OB "$bench/grouped_runs.py" grouped-run --replay study --require-faster
```

For a retained bundle, replace `grouped-run` with `"$b/grouped-run"`
and `study` with `"$b"` in the replay commands. To prepare the source
without an external checkout, run
`python3.12 -OB "$bench/grouped.py" "$b/run" grouped-package --mutants "$b/mutants.py"`.

The [comparison driver](grouped_runs.py) requires the three reference
sources, matching compiler versions, the archived C object, the linked
batch and Rust loop bytes, 13 distinct trial files and 4,674 boundary
batches per control. It rechecks the actual first-error offsets and the
seven totals against all 112 pinned prefix states. The independent
Python sum check regenerated those states. The `difference` control
matched the original Rust validator on 9,437,184 decisions. An
intentionally incorrect oracle failed the untimed preflight.

The [service gate](../../../../kotowari/09-services.md#6-performance-gate)
requires native Linux x86-64 timings. The [Linux checks](linux.md)
exercise the compiled functions and ABI without counting guest timings
as native performance evidence. These results leave the service gate open.

# Payment validation on Apple ARM64

The Makoto 0.2 experiment checks the receipt kind before doing the amount
calculation. A payment with no waiver requires equal scheduled and
collected amounts. Maintenance, waived payments and unknown kinds still
need the complete overflow and conservation checks. The
[implementation](pay.mkt) keeps all tentative sums local until every
addition succeeds. The [two-word addition](carry.mkt) uses a wrapping
low word, propagates one carry and refuses high-word overflow.

## Error precedence

Two deliberate changes passed the first 898-goal contract. A waived
payment with inconsistent amounts could report code 3. An unknown kind
with inconsistent amounts could report code 6. Both should report code 1.
The earlier conditions specified what each error implied and allowed
either diagnosis when several rules failed.

The [additional postconditions](pay.spec.mkt) apply to both `record_one`
and `record_batch`. They preserve every earlier clause. The implementation,
generated C, object and linked batch words stayed the same.

| Priority | Required outcome |
|---|---|
| Invalid batch shape | Code 7 with zero accepted rows, unchanged record |
| Collected plus waived differs from scheduled, including overflow | Code 1, even when the kind or coordinates are wrong |
| Invalid coordinates, flags or kind | Code 2 for maintenance, 3 for payment, 6 for unknown kind |
| Relevant receipt counter full | Code 4 before checking amounts |
| Any relevant balance would exceed 128 bits | Code 5 only on a genuine high-word overflow |
| Valid row | Code 0 with exactly the requested credits |

A rejected row leaves the totals at the end of the accepted prefix. A
full high word still permits an addition when the low word has room.
The strengthened release has 1,162 proved obligations, zero open and zero
assumed under `makoto-linear/4`. The rejection suite checks 25 individual
changes, including the two above, a false overflow, the wrong receipt
counter and a false shape error. This is an unreviewed stage S0 library.
The [machine audit](../../../../formal/native/reconciliation/README.md#payment-validation-and-column-bytes)
checks this particular build separately.

## Reproduce

Use Python 3.12 and the matching frozen compiler pair. The first two
commands build and time a release with the [Makoto driver](README.md#reproduce-locally).
The others read the archived `pay-run`. The preparation command reads the pinned NiuePay sources, check
drivers and manifest. It creates a new directory, upgrades toolchain pins
on the copy and leaves the original checkout intact. A different source
tree or Rust reference stops preparation.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
fixture=../niue-payments/niue-makoto/money/reconciliation
python3.12 -OB "$bench/pay.py" --checkout "$fixture" pay-package
python3.12 -OB "$bench/run.py" pay-package --tools "$TOOLS" --samples 120 \
  --references "original matched" --mutations --out new-pay
for name in first repeat; do
  python3.12 -OB "$bench/mixes.py" pay-run --pay --replay "$name"
  python3.12 -OB "$bench/mixes.py" pay-run --pay --matched --replay "matched-$name"
done
python3.12 -OB "$bench/mixes_controls.py" pay-run first --pay
python3.12 -OB "$bench/mixes_controls.py" pay-run matched-first --pay --matched
python3.12 -OB "$bench/compare.py" pay-run --first first --repeat repeat \
  --matched matched-first --matched-repeat matched-repeat --output comparison.json --require-faster
```

For an archived [original run](README.md), replace the preparation step
with `python3.12 -OB "$bench/pay.py" batch-run pay-package --mutants "$fixture/rejection/mutants.py"`.
Both paths produced identical packages. Replay reads the archived
binary and trials without executing the program.

[compare.py](compare.py) checks compiler versions, target, linked batch
bytes, Rust reference identity, trial ordering, distinct trial files and
the recomputed timing summaries. It reports every profile. With
`--require-faster` it exits 2 if the primary gate or any profile fails.
Winning requires both a strict majority of elapsed wins and a lower median
paired time ratio. Thread CPU is reported separately. The original and
matched Rust versions use the same transactional `checked_add` updates.
The matched version also gets the specialized payment check. Its control
compared 9,437,184 validation decisions with the original across all kind
and flag bytes, amount boundaries and assessment combinations. The driver's
`decisions` mode repeats them for each [reference](driver/reference.mkt).

## Results on 13 December 2026

The chained million-row benchmark passed 17,867,493 checks with zero
mismatches. Against optimized Rust columns, Makoto won 81/120 elapsed
pairs with median paired Rust/Makoto speedup **1.1264×**, and 101/120
thread CPU pairs with speedup **1.1235×**. This primary run uses the
original reference.

The [distribution benchmark](mixes.md#workloads-and-checks) resets
the accumulator for each of 16 calls. Every cell below shows **Makoto
time divided by Rust time**, followed by Makoto wins out of 120.
A ratio below one favors Makoto. Each run used the same C object and
the same 748 linked bytes. Measurements used the Apple M1 Ultra,
Apple Clang 21.0.0 and Rust 1.97.1 with the original optimization flags.


### Elapsed time

| Workload | Original A | Original B | Matched A | Matched B |
|---|---:|---:|---:|---:|
| Retail | 0.9104 (104) | 0.9114 (95) | 0.9747 (92) | 0.9696 (77) |
| Balanced | 0.9188 (101) | 0.9233 (90) | 1.0070 (38) | 1.0046 (52) |
| 95% payment | 0.8920 (99) | 0.8939 (110) | 0.9419 (85) | 0.9390 (81) |
| 95% maintenance | 0.9721 (88) | 0.9704 (103) | 1.0711 (27) | 1.0670 (34) |
| Full-width carry | 0.9234 (77) | 0.9209 (105) | 1.0052 (38) | 1.0077 (53) |
| Late mismatch | 0.9079 (91) | 0.9097 (112) | 0.9730 (98) | 0.9677 (73) |
| Late overflow | 0.9085 (93) | 0.9106 (97) | 0.9717 (82) | 0.9688 (69) |

### Thread CPU time

| Workload | Original A | Original B | Matched A | Matched B |
|---|---:|---:|---:|---:|
| Retail | 0.9112 (110) | 0.9102 (113) | 0.9734 (103) | 0.9696 (86) |
| Balanced | 0.9195 (111) | 0.9232 (108) | 1.0073 (34) | 1.0063 (45) |
| 95% payment | 0.8943 (108) | 0.8945 (113) | 0.9484 (98) | 0.9427 (90) |
| 95% maintenance | 0.9719 (94) | 0.9697 (110) | 1.0677 (14) | 1.0672 (26) |
| Full-width carry | 0.9251 (95) | 0.9210 (112) | 1.0058 (32) | 1.0040 (55) |
| Late mismatch | 0.9118 (103) | 0.9094 (117) | 0.9729 (105) | 0.9673 (80) |
| Late overflow | 0.9105 (110) | 0.9107 (108) | 0.9745 (88) | 0.9685 (81) |

Makoto passed all seven profiles in both runs against the original Rust
reference. Against the matched Rust version, it won retail, payment-heavy,
late mismatch and late overflow in each run. The roughly **7% extra time**
on maintenance-heavy inputs is the largest outstanding gap. The balanced
and full-width losses are below 1% in both runs. The joint speed gate
returns 2 on these results.

All 3,360 pairs are included. The one-minute host load averages at the
start and end of the four runs were 175→178, 164→155, 251→432 and
469→506. Load, CPU placement and power were uncontrolled. These are
local measurements of generated code on synthetic inputs. They provide
no guarantee for another machine, a live payment service or other Rust
implementations. Repeating the measurements on an idle host would help
resolve the sub-percent differences.

Both Rust references and the payment release passed the same 17,867,493
functional checks. The matched reference produced the original decisions
on all 9,437,184 additional cases. Both drivers returned all 112 expected
prefix states, checked against independent Python sums. A deliberately
wrong Rust credit failed the retail preflight before timing. The speed
gate rejects duplicate raw trials and substituted reference inputs.

## Linux replay

The 1,162-obligation payment release passed the full suite on Linux
AArch64 and x86-64. The first x86-64 guest stopped after boot. A fresh
QEMU 11.1.4 TCG guest completed both tests with the original Apple Clang
21 executables and a byte-identical RAM filesystem. The payment archive
retains the interrupted transcript. The completed run is stored separately
in `7f2d9dfc-room/x86`.

Both guests passed 17,867,493 checks with zero mismatches. All 16 prefix
states in the million-row batch agreed with both Rust references. The
deliberately altered Rust control reported 8,208 mismatches in 6,664,493
checks and exited 1 as expected. All 35 result lines agreed across
architectures. These are functional tests. They provide no Linux timing
comparison or proof of the Linux machine code.

From the repository root, check the retained evidence offline with
Python 3.12. The [checker](payment_linux.py) verifies the release manifest,
Ofuda, generated C and Rust inputs. It [compares all seven function
bodies](linux_elf.py) in the x86-64 object against both linked programs
and checks the two guest transcripts. This reads the recorded results
without running archived programs or authenticating the host.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
archive=target/services-02/7f2d9dfc-payment
evidence=target/services-02/7f2d9dfc-room/x86
(cd "$evidence" && shasum -a 256 -c SHA256SUMS)
python3.12 -OB "$bench/payment_linux.py" --archive "$archive" --check "$evidence"
```

To repeat execution, install QEMU 11.1.4 and supply the Debian amd64
6.12.117 cloud kernel and static BusyBox matching the hashes in
`inputs.json`. The command creates a new directory and boots one emulated
CPU with no disk or network. Add `--prepare-only` to verify the inputs
and rebuild the RAM filesystem without booting. For a new build or
different guest inputs, use the [Linux build instructions](linux.md).

```sh
python3.12 -OBu "$bench/payment_linux.py" --archive "$archive" \
  --kernel "$KERNEL" --busybox "$BUSYBOX" --out fresh-guest
python3.12 -OB "$bench/payment_linux.py" --archive "$archive" --check fresh-guest
```

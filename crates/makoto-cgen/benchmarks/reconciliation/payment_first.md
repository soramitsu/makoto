# Payment-first reconciliation

This opt-in [Makoto experiment](payment_first.mkt) uses the
[same Rust control](valid_first_rust.rs.in) as the
[algorithm-matched valid-first run](valid_first.md#rust-with-the-same-algorithm).
It keeps the eight columns, the public contract, the 256-comparison
selector, the capacity check and the failure codes.

In the regular loop, a payment with a different scheduled and collected
amount goes straight to failure classification. A successful payment
must have zero waiver. A failed payment still checks conservation before
returning code 3. In the mixed loop, the kernel chooses the validation
result for the actual kind once, after rejecting unknown kinds. Each
successful call credits either maintenance or payment totals.

## Measured result

On an M1 Ultra, Makoto passed **14 of 36** elapsed comparisons against
the Rust implementation with the same selector and validation rules.
The [prior version](valid_first.md) passed 4 of 18 against this control.
The largest observed elapsed deficit fell from 9.95% to 2.39%. The
earlier comparison with deferred Rust uses a different algorithm.

Each build ran two blocks of 120 paired samples per workload. Every
sample processed a million synthetic receipts per implementation. Each
range below covers four median Makoto/Rust ratios. A pass requires a
ratio below one and at least 61 elapsed wins. A lower median alone can
miss this gate. CPU time is diagnostic.

| Workload | Elapsed | Thread CPU | Elapsed wins per block | Passes |
| --- | ---: | ---: | ---: | ---: |
| Retail | 0.9946–1.0094 | 0.9955–1.0089 | 41–70 | 1/4 |
| Balanced | 1.0061–1.0189 | 1.0143–1.0182 | 27–47 | 0/4 |
| 95% payment | 0.9912–0.9973 | 0.9914–0.9983 | 66–78 | 4/4 |
| 95% maintenance | 0.9911–0.9973 | 0.9927–0.9954 | 67–76 | 4/4 |
| Full-width carries | 1.0184–1.0239 | 1.0177–1.0232 | 13–37 | 0/4 |
| Mismatch | 1.0019–1.0058 | 1.0010–1.0087 | 48–58 | 0/4 |
| Overflow | 0.9560–0.9725 | 0.9590–0.9729 | 94–107 | 4/4 |
| Chained first | 0.9995–1.0041 | 1.0004–1.0038 | 49–60 | 0/4 |
| Chained repeat | 0.9982–1.0044 | 1.0002–1.0049 | 45–63 | 1/4 |

We screened alternative predicate orders and a single mixed-row decision
in short development runs before these measurements. The same workloads
were used for screening. The computer was shared and host load varied.
These data do not establish a general speed advantage. High-variation
inputs and full-width carries are the largest remaining costs.

Both builds agreed with the original boundary results on 1,960 selector
batches and 2,406 snapshots. The C object and the linked batch code are
pinned. The Rust loop and both drivers come from the matched comparison.
Only eight outgoing panic calls in each Rust control body changed their
displacements when the Makoto function shrank by 19 instructions.

## Reproduce

Run the [reader](payment_first.py) with both retained archives. It
recomputes each summary, checks the build inputs and instruction sections,
and rejects duplicated timing blocks. An intact archive can include
performance losses.

Repeat replay uses the [Makoto clock checks](../../../../formal/native/reconciliation/payment_links/src/timing.mkt).
Use a `kamotsu` built from this checkout on `PATH` or set `KAMOTSU` to its path.

```sh
b=crates/makoto-cgen/benchmarks/reconciliation
e=target/services-02
python3.12 -OB "$b/payment_first.py" --replay "$e/niuepay-payment-first" \
  --repeat-archive "$e/niuepay-payment-first-rebuild"
```

To build and measure another copy, set `TOOLS` to the trusted frozen
`6f6c74ec` tool directory. Use Apple Clang 21.0.0 and rustc 1.97.1.
A measurement exits with status 2 when the performance gate misses.
Keep the evidence in either case.

```sh
work=$(mktemp -d)
pkg="$work/package"
python3.12 -OB "$b/payment_first.py" --prepare "$pkg" --base "$e/niuepay-range-checks/base"
"$TOOLS/kamotsu" --package "$pkg" build --release --native-proofs --unreviewed
artifact="$pkg/target/release/niue_fee_reconciliation"
"$TOOLS/kamotsu" --package "$pkg" verify --unreviewed "$artifact.ofuda" "$artifact"
"$TOOLS/makotoc" emit-c --library --release "$pkg" > "$work/kernel.c"
python3.12 -OB "$b/payment_first.py" --measure "$work/measure" \
  --kernel "$work/kernel.c" --base "$e/niuepay-valid-first"
```

The [machine qualification](../../../../docs/native-proof-tasks.md#payment-first-reconciliation-on-2026-12-17)
rebuilds the first measured links, checks the callers and replays 60
local instruction paths and a separate Core row proof. It uses the
same trusted translation and memory assumptions as the earlier
[adaptive audit](../../../../formal/native/reconciliation/README.md#adaptive-and-valid-first).
The source release is unreviewed S0.

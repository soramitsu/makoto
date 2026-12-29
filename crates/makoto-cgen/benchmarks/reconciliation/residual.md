# Residual credit in fee reconciliation

This [opt-in Makoto kernel](residual.py) changes one expression in
[payment-first](payment_first.md). A valid mixed row already assigns
the collected amount to a payment or assigns zero. The maintenance
credit can use the remainder.

```makoto
let paid: u64 = if payment { c } else { 0 };
let held: u64 = c - paid;
```

The subtraction is checked. For a payment, `paid` equals `c` and
`held` is zero. For maintenance, `paid` is zero and `held` equals
`c`. Both statements hold at zero and at the largest unsigned word.
Validation, refusal order, the checked fallback, the sample threshold
and the public interface are unchanged.

In the two timed ARM64 links, the only instruction changes from
payment-first are the seven words at indices 837 through 843 of
`record_batch`. The compiler replaced one conditional select with a
subtraction and rescheduled the additions. The function remains 989
words. The regular and checked loops were not optimized in this change.
Both matched Rust control bodies are byte-identical to payment-first.

## M1 Ultra results on 2026-12-17

The first build passed 9/18 comparisons. The rebuild passed 11/18.
The total was **20/36** against [the same safe Rust control](valid_first_rust.rs.in).
The prior build passed 14/36 in a separate study. Both balanced and
full-width carry inputs improved from zero to four passes. The
largest observed median deficit in the new runs was 1.12% on the
repeated chained call.

Each block contains 120 paired samples of one million synthetic receipts.
The ranges cover four blocks per workload. A block passes if the paired
median of Makoto time divided by Rust time is below one and Makoto wins
at least 61 elapsed pairs. Thread CPU is diagnostic.

| Workload | Elapsed | Thread CPU | Elapsed wins per block | Passes |
| --- | ---: | ---: | ---: | ---: |
| Retail | 0.9906–1.0061 | 1.0015–1.0121 | 44–63 | 1/4 |
| Balanced | 0.9811–0.9845 | 0.9828–0.9849 | 73–101 | 4/4 |
| 95% payment | 0.9748–1.0058 | 0.9925–1.0012 | 52–80 | 3/4 |
| 95% maintenance | 0.9893–0.9965 | 0.9893–0.9965 | 64–68 | 4/4 |
| Full-width carries | 0.9786–0.9890 | 0.9779–0.9890 | 74–94 | 4/4 |
| Mismatch | 1.0014–1.0074 | 1.0047–1.0063 | 41–57 | 0/4 |
| Overflow | 0.9380–0.9711 | 0.9654–0.9719 | 74–103 | 4/4 |
| Chained first | 1.0001–1.0036 | 0.9995–1.0055 | 51–60 | 0/4 |
| Chained repeat | 1.0037–1.0112 | 1.0034–1.0111 | 44–57 | 0/4 |

The shared host was unusually busy. Recorded one-minute load averages
ranged from 100.5 to 283.1. In 1,707 of the 4,320 pairs, at least one
implementation took over twice its thread CPU time. The previous
payment-first study had just 13 such pairs. Every pair is included.
Both clocks favor the residual kernel over Rust on balanced and carry data
in all four blocks. The small differences elsewhere are sensitive to
noise. Short development trials screened the same workloads before
these two builds. This is a local comparison with one Rust implementation.

## Replay

The reader verifies the pinned inputs, both Rust bodies, the full
instruction sections, 1,960 selector batches and 2,406 boundary
snapshots per build. It rejects repeated timing blocks and recomputes
the summaries. Reading a valid archive succeeds even if timing missed.

Repeat replay uses the [Makoto clock checks](../../../../formal/native/reconciliation/payment_links/src/timing.mkt).
Use a `kamotsu` built from this checkout on `PATH` or set `KAMOTSU` to its path.

```sh
b=crates/makoto-cgen/benchmarks/reconciliation
e=target/services-02
run="$e/niuepay-residual"
python3.12 -OB "$b/residual.py" --replay "$run" --repeat-archive "$run-rebuild"
```

To build another copy, use the frozen `6f6c74ec` Makoto tool directory,
Apple Clang 21.0.0 and rustc 1.97.1. Keep Lean and elan off the Makoto
tool path. A new measurement exits with status 2 on a missed timing block.

```sh
work=$(mktemp -d)
pkg="$work/package"
python3.12 -OB "$b/residual.py" --prepare "$pkg" --base "$e/niuepay-range-checks/base"
(
  export PATH=/usr/bin:/bin ELAN_HOME="$work/no-lean" KAMOTSU_EVIDENCE_CACHE="$work/cache"
  "$TOOLS/kamotsu" --package "$pkg" build --release --native-proofs --unreviewed
  art="$pkg/target/release/niue_fee_reconciliation"
  "$TOOLS/kamotsu" --package "$pkg" verify --unreviewed "$art.ofuda" "$art"
  "$TOOLS/makotoc" emit-c --release --library "$pkg" >"$work/kernel.c"
)
python3.12 -OB "$b/residual.py" --measure "$work/measure" \
  --kernel "$work/kernel.c" --base "$e/niuepay-valid-first"
```

The [machine checks](../../../../formal/native/reconciliation/README.md#residual-credit)
replay this unreviewed release and check the linked batch against the
typed Core. They assume a specific machine model and memory contract.
They provide no timing or general language-security guarantee.

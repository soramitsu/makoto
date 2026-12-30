# Read the receipt kind before the count

The regular loop dispatches on `kind[i]`. The [generator](leading.py)
moves that byte load ahead of `count[i]`, so the processor can start the
load feeding the branch earlier. The loop already proves the bounds of
both reads. Each read keeps its own bounds check and uses the same
cursor. The new source order is

```makoto
let k = kind[i];
let n = count[i];
let s = scheduled[i];
let c = collected[i];
let w = waived[i];
```

Compared with [residual credit](residual.md), both linked instruction
sections change at exactly words 761 and 762 of `record_batch`.
`LDRB W3,[X13,X8]` now precedes `LDR X11,[X23,X8,LSL #3]`. The two
instructions have separate destinations. The selector, the mixed
and overflow paths, and the matched safe Rust reference are unchanged.
The [comparison](../../../../formal/native/reconciliation/payment_verify.sh)
checks this permutation against the complete instruction sections.

## M1 Ultra results on 2026-12-18

Each build passed 17/18 elapsed comparisons against the
[matched Rust control](valid_first_rust.rs.in). Across both builds,
**34 of 36** passed. The preceding residual study passed 20/36 on
a different day. This is a comparison against a particular program
on this machine. It does not isolate the causal effect of scheduling.

Each cell spans four blocks of 120 pairs, with one million synthetic
receipts per arm. The ratios are the medians of paired Makoto time
divided by Rust time. A pass requires both an elapsed median below 1
and at least 61 elapsed wins in the same block.

| Workload | Elapsed ratio | CPU ratio | Elapsed wins | Passes |
| --- | ---: | ---: | ---: | ---: |
| Retail | 0.9920–1.0016 | 0.9917–0.9960 | 58–72 | 3/4 |
| Balanced | 0.9819–0.9889 | 0.9829–0.9885 | 74–87 | 4/4 |
| 95% payment | 0.9893–0.9953 | 0.9903–0.9958 | 66–80 | 4/4 |
| 95% maintenance | 0.9790–0.9901 | 0.9782–0.9925 | 63–88 | 4/4 |
| Full-width carries | 0.9662–0.9829 | 0.9801–0.9836 | 76–109 | 4/4 |
| Mismatch | 0.9898–0.9952 | 0.9880–0.9955 | 63–80 | 4/4 |
| Overflow | 0.9650–0.9749 | 0.9657–0.9717 | 82–90 | 4/4 |
| Chained first | 0.9930–0.9995 | 0.9936–0.9966 | 60–77 | 3/4 |
| Chained repeat | 0.9805–0.9944 | 0.9931–0.9957 | 64–73 | 4/4 |

The repeat retail block on the first build missed with 58 wins and
a 1.0016 ratio. The rebuild split one chained block 60–60. Its paired
median still favored Makoto. All 36 CPU medians favored Makoto.
The elapsed gate remains open.

The host was heavily contended. The one-minute load at recorded
boundaries ranged from 118.4 to 761.5. In 2,326 of 4,320 pairs at
least one arm took more than twice its thread CPU time. All samples
are included. Short development runs screened column orders on the
same data. These sub-percent results need independent replication
on an idle machine and on different data before promotion.

## Reproduce the study

Use the [residual release procedure](residual.md#replay) with
`leading.py` in place of `residual.py`, the same frozen Makoto tools
and a fresh work directory for each measurement. Both builds check
1,960 selector batches and 2,406 boundary snapshots before timing.
The reader recomputes all results, verifies both text sections and
rejects duplicate timing blocks. Run from the repository root.

Repeat replay uses the [Makoto clock checks](../../../../formal/native/reconciliation/payment_links/src/timing.mkt).
Use a `kamotsu` built from this checkout on `PATH` or set `KAMOTSU` to its path.

```sh
b=crates/makoto-cgen/benchmarks/reconciliation
run=target/services-02/niuepay-leading
python3.12 -OB "$b/leading.py" --replay "$run" --repeat-archive "$run-rebuild"
```

Add `--require-faster` to fail with status 2 on either miss. The
[linked verification](../../../../formal/native/reconciliation/README.md#kind-first-loads-and-byte-level-calls)
checks the separate source and machine claims. This opt-in benchmark
does not alter compiler defaults or a deployed payment service.

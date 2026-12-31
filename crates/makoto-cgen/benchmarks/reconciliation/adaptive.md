# Checking column bounds once per batch

This opt-in NiuePay experiment uses the [deferred maintenance package](delta.md)
and the same public contract. It is an unreviewed S0 benchmark. The default
package is unchanged.

The [selector](adaptive.mkt) runs after column lengths and capacity have
been checked. For batches of at least 1,024 rows it counts kind changes
over the first 256 adjacent pairs. At 96 changes it selects a combined
validator. That path credits the active totals and adds zero to the
others. Both paths check every reached receipt in the same order and
stop before applying a refused row. The sample can read kind bytes beyond
the first refusal. It is a performance heuristic and gives no timing
privacy. The other columns and the outcome never depend on the sample
for validity.

The old compiler gave up on the whole loop when the refusal branch
called a helper. The [range analysis](../../src/range_checks.rs)
now splits both arms at every call. It drops temporary index facts and
requires that the call cannot change the cursor. The guarded loop reads
eight columns directly. Its fallback retains all eight per-row checks.
Cursor changes, nested branches and bodies over the analysis budget
remain ineligible.

## Results on 16 December 2026

Apple M1 Ultra, Apple Clang 21.0.0 and rustc 1.97.1. Each cell gives the
median paired elapsed time ratio (Makoto/Rust) and Makoto wins out of
120. A pass requires a ratio below one and more than 60 wins. Each
pair processes one million synthetic rows. The last two rows carry the
balances between batches. The other seven start each batch independently.
All rows use the same [deferred Rust control](delta.rs.in). The adaptive
algorithm is specific to the Makoto candidate. These are comparisons
of implementations.

| Workload | Original algorithm, updated compiler | Adaptive before fix | Adaptive after fix |
| --- | ---: | ---: | ---: |
| Retail | 0.9679 (84) | 1.5048 (40) | 0.9876 (67) |
| Balanced | 0.9811 (78) | 1.6378 (35) | 0.8838 (83) |
| 95% payment | 0.9718 (88) | 1.6396 (24) | 1.0197 (23) |
| 95% maintenance | 0.9940 (67) | 1.8554 (27) | 1.0509 (15) |
| Full-width carries | 1.5472 (50) | 1.1529 (50) | 0.8883 (91) |
| Mismatch | 0.9666 (73) | 1.5021 (25) | 0.9882 (67) |
| Overflow | 0.9566 (90) | 0.9519 (76) | 0.9537 (78) |
| Chained first | 0.9791 (63) | 1.4985 (24) | 0.9819 (105) |
| Chained repeat | 0.9747 (73) | 1.4991 (24) | 0.9103 (69) |
| Passing comparisons | 8/9 | 1/9 | 7/9 |

Host load was high and fluctuated. No pairs were removed. Thread CPU
ratios on the two adaptive chains changed from 1.4963 and 1.4988 to
0.9837 and 0.9815. The two skewed mixes still lost on CPU time (1.0212
and 1.0517). The original algorithm's object was byte-identical before
and after the fix. Its carry CPU ratio was 0.9945 with 62 wins, despite
the elapsed miss. A quiet-host repeat remains open. Keep the candidates
separate when counting passes.

The [valid-first follow-up](valid_first.md) kept this selector and the
same deferred Rust control. It changed the validation order on the path
for batches with few kind changes and repeated all nine comparisons on
two builds. Both skewed mixes passed in all four runs.

## Scope of the evidence

The frozen `7f2d9dfc` tool pair built and independently verified the
adaptive package. The locked rebuild matched 1,962 files including the
lock, artifact, certificate and 1,959 evidence objects. Every goal was
proved and the assumption ledger was empty. Relative to the 1,796-goal
package, 1,305 IDs persisted, 491 disappeared and 654 were new. A common
ID alone does not establish an unchanged formula. The compiler rejected
edits to credit assignment, fee equality, the sample index and conservation.
A separate two-loop variant left seven of 2,153 goals open on recursive
sum equations and was rejected. Its pilot is excluded from this table.

The updated emitter used the same source. The pre-change unit matched
the frozen C file byte for byte. The updated object was tested separately
from the frozen release. Both objects agreed with the original and deferred
Rust loops on 1,960 selector cases and 8,347,920 accepted rows. The cases
vary lengths, change counts, starting offsets, the distribution after the
sample, invalid rows, retries and splits. A separate check against integer
totals covered 453 ledgers and 2,406 snapshots. Both chained executions
per image passed 17,867,493 checks each.

The [archive reader](adaptive_checks.py) checks input and object digests,
the linked batch and Rust loop, adapter and 16 timing calls, the raw clocks
and the exact reference totals. The Rust links differ only at eight call
offsets to the same slice failure routine. All 27 timing blocks must be
distinct. The [stack reader](../../../../formal/native/reconciliation/timed_closure/README.md)
pins the complete adaptive routines for the caller's stack requirement.
The private bounds are 672 and 560 bytes. Changing one bit in each
instruction rejected 1,083 and 1,001 variants. The stack bounds do not
establish the meaning of the batch instructions. The correspondence from
Core through C to these two machine-code loops remains open.

## Reproduction

Use a fresh directory for each generated package and check. Set `study`
to the `niuepay-range-checks` evidence directory, `tools` to the matching
trusted compiler pair and `work` to an empty directory. The replay reads
files as data and executes no archived programs. Compiling the selector
requires the matching Apple ARM64 compilers. The C input must match the
measured digest.

```sh
b=crates/makoto-cgen/benchmarks/reconciliation
python3.12 -OB "$b/adaptive.py" "$study/base" "$work/package"
python3.12 -OB "$b/run.py" "$work/package" --tools "$tools" \
  --samples 120 --thread-cpu --archive "$work/primary"
python3.12 -OB "$b/adaptive_checks.py" "$study/adaptive-run" --replay "$study"
python3.12 -OB "$b/adaptive_checks.py" "$study/adaptive-run" --selector "$work/original"
python3.12 -OB "$b/adaptive_checks.py" "$study/adaptive-run" --selector "$work/guarded" \
  --guarded-c "$study/faster-slices/kernel.c"
cargo test --locked --offline -p makoto-cgen --lib emission_tests::window_guards
```

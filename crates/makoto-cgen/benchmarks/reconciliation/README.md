# Fee reconciliation on one million synthetic receipts

The primary comparison is Makoto against optimized Rust reading the same eight
columns. A second Rust implementation reads the fixture's simplified receipt
structs, which use a `u64` account identifier and retain only fields read by
the kernel. This
measures the aggregation kernel of [P4](../../../../kotowari/09-services.md#6-performance-gate).
It excludes constructing the columns, network traffic, storage and proof time.

## Reproduce locally

Use a trusted local checkout of the NiuePay reconciliation package, including
its Rust self-check. The benchmark compiles those sources. The optional
`--mutations` flag also runs its Python rejection tests. These inputs live
outside the Makoto repository. The commands below run offline once Cargo's
dependencies are available. They write locks, releases and test evidence in a
temporary directory and leave the input package alone.

```sh
cargo build --locked --offline --release -p kamotsu -p makotoc
bench=crates/makoto-cgen/benchmarks/reconciliation/run.py
pkg=../niue-payments/niue-makoto/money/reconciliation
python3 "$bench" "$pkg"
python3 "$bench" "$pkg" --services --mutations --samples 120 --trials-csv trials.csv --require-faster
```

The first invocation uses the fixture's own Makoto 0.1.0 and
`makoto-linear/3` pins. The second changes only those two manifest pins to
0.2.0 and `makoto-linear/4` on the copy. The fee algorithm uses the same
source syntax in both. To compare another compiler, pass `--tools DIR` with
its matching `kamotsu` and `makotoc` binaries. The pre-services compiler
requires the first invocation. Use `--samples N` for any positive multiple of
six. Add `--require-faster` to fail unless Makoto wins more than half the
paired trials against Rust reading the identical columns and its unrounded
paired median speedup exceeds 1.0. The receipt-struct comparison remains
informational. With review-aware tools this disposable benchmark uses
`--unreviewed` and provides no specification approval.

The driver copies both tools, builds a native-proof library release, runs a
fresh verifier and emits C in release mode. The library Ofuda certifies the
source and reproduced Core at stage S0. The separately compiled C and Rust
benchmark executable is outside that certificate. The driver prints input
hashes and tool versions.

Clang uses C11, `-O3 -fwrapv -fno-strict-aliasing -fno-builtin`. Rust uses
`-C opt-level=3 -C codegen-units=1 -C lto=fat` and permits inlining the Rust
port. Each arm starts with zero totals and processes the same seeded retail
ledger in chunks of at most 65,535 rows. All timed receipts are valid, and
each trial reuses the same ledger. Overflow and rejection checks run outside
the timer. Each chunk checks its accepted count
and result code. Every repetition compares all seven final totals with the
independent prefix sums. Six warm-up trials precede timing. Each group of six
timed trials uses all permutations of the three arms. Speedup is the median
of the paired Rust time divided by Makoto time. A value above one favors
Makoto. The driver also counts how many six-trial groups have a paired
median above one. This group count is informational.

`--trials-csv FILE` saves the measured trials after timing finishes. Use
a new file in an existing directory. Each row includes the trial number,
execution order, number of receipts and total wall nanoseconds per arm.
The order codes are M for Makoto, C for Rust columns and R for Rust
receipts. Divide each row's `rust_columns_ns` by `makoto_ns`, then take
the median of those ratios. Keep the slow trials in the sample.

On macOS and Linux, add `--thread-cpu` to measure how much CPU time
the benchmark thread used during each of those same calls. The driver
reads the fixture's thread clock just outside the elapsed timer and
appends `makoto_cpu_ns`, `rust_columns_cpu_ns` and `rust_receipts_cpu_ns`
to the CSV. The original columns and the `--require-faster` decision
still use elapsed time. A gap between the two measurements can help
explain a busy machine's results. Keep the two sets of ratios separate.

## Local measurement on 2026-12-12

Apple M1 Ultra, macOS 27.2.1 arm64, Apple Clang 21.0.0 and rustc 1.97.1.
Times are median elapsed nanoseconds per receipt across the indicated trials.
Parentheses give the trials in which Makoto was faster.

| Compiler build and profile | Makoto | Rust columns | Rust receipts | Paired speedup vs columns | Paired speedup vs receipts |
| --- | ---: | ---: | ---: | ---: | ---: |
| Previous build `d5507daa`, /3 | 3.716 | 4.193 | 4.794 | 1.126× (51/60) | 1.249× (57/60) |
| Guarded loop build `ef0f6130`, /3 | 3.646 | 4.103 | 4.344 | 1.127× (53/60) | 1.191× (53/60) |
| Guarded loop build `ef0f6130`, /4 | 3.668 | 4.128 | 4.381 | 1.129× (59/60) | 1.182× (59/60) |
| Services build `1c00b529`, /4 | 3.776 | 4.247 | 4.730 | 1.114× (48/60) | 1.224× (54/60) |
| Services build `6c845bf1`, /4 | 3.834 | 4.276 | 4.677 | 1.121× (49/60) | 1.211× (51/60) |
| Services build `9f53de3c`, /4, heavy contention | 27.931 | 138.410 | 48.857 | 1.117× (35/60) | 1.207× (37/60) |
| Services build `d17f9627`, /4 | 3.724 | 4.148 | 4.509 | 1.117× (90/120) | 1.188× (94/120) |
| Services build `002da40a`, /4 | 3.703 | 4.144 | 4.375 | 1.121× (111/120) | 1.173× (112/120) |
| Services build `e2ec7d29`, /4, heavy contention | 3.693 | 4.132 | 4.353 | 1.125× (97/120) | 1.170× (96/120) |
| Services build `deed7c6f`, /4 | 3.663 | 4.123 | 4.374 | 1.125× (113/120) | 1.190× (114/120) |

All ten runs verified 816/816 obligations, reproduced Core artifact
`c7b1f48b17bed92d01f68ca52aa4d2a1cfe19577696934aee1945c9a58c8933d`
and passed 15,134,632 boundary and randomized self-checks. These checks
include cases where the fixture expects the implementations to differ. For
example, the Rust receipt port accepts some overflowing window totals that
Makoto refuses. The nine runs with the loop guard emitted identical C with SHA-256
`3796e9c767b0fd813b1be6d2558822048300912886caa47d868e5c9d5c6c9232`.
On all eight /4 builds the rejection suite accepted the unchanged source and
rejected all 17 mutations at the expected proof obligations.

The 120-trial runs favored Makoto in 16 of 20 balanced groups on
`d17f9627`, 19 of 20 on `002da40a`, 17 of 20 on `e2ec7d29` and all
20 on `deed7c6f` for each Rust comparison. On `deed7c6f`, the six
execution orders gave median paired speedups between 1.120× and
1.129× against Rust columns. On `e2ec7d29` the six execution orders gave
median paired speedups of 1.114× to 1.128× against Rust columns.
We retained all trials, including 21 Makoto and 20 Rust column batches
that took over 20 ms each. This run measures a single kernel on a busy
host. The identical generated C provides no evidence of a code generation
speedup between these builds. On
`002da40a`, the median speedup over Rust columns was between 1.114×
and 1.127× for each of the six possible execution orders. The 60
trials on `9f53de3c` were particularly noisy. The
individual wall-time medians in that row correspond to different trials,
so dividing those medians would overstate the paired speedup.

Build `6c845bf1` passed `--services --require-faster` on a busy shared host.
It used a local unreviewed release. The independent verifier replayed all
816 obligations with no cache or proof search. Timing covered only the C and
Rust kernels. It excluded constructing the columns and running the verifier.

The new emitter checks the eight column lengths once before the fast loop and
preserves the scalar fallback. Clang already optimized away the old per-row
remainder expressions for this particular fixture. The observed change from
3.716 to 3.646 ns under /3 was about 1.9%, while the Rust column control also
changed by about 2.1%. These separate runs cannot attribute that small change
to the emitter. The speed advantage over Rust was already present.

This shared Mac was running other builds. CPU placement, system load and power
state were uncontrolled. The experiment measured elapsed time only. The
Linux x86-64 service gate, energy use and other workloads require separate
measurements.

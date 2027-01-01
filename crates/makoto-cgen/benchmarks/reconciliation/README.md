# Fee reconciliation on one million synthetic receipts

The [ARM64 grouped study](blocked.md) specializes one pinned Makoto
release. It passed 36/36 blocks in each of four studies with 120 pairs
per block against the optimized Rust column loop. The independent
[machine qualification](../../../../formal/native/reconciliation/grouped-arm64.md#uninterrupted-retail-execution)
includes one continuous Sail run through the caller, grouped code
and scalar tails.
The pass is opt-in and does not change default compiler output.

The primary comparison is Makoto against optimized Rust reading the same eight
columns. A second Rust implementation reads the fixture's simplified receipt
structs, which use a `u64` account identifier and retain only fields read by
the kernel. This
measures the aggregation kernel of [P4](../../../../kotowari/09-services.md#6-performance-gate).
It excludes constructing the columns, network traffic, storage and proof time.

[Seven receipt distributions](mixes.md#results-on-2026-12-13) test how
sensitive the comparison is to receipt kinds, high-word carries and late
refusals. The original kernel led Rust columns on six workloads and lost
on full-width amounts. A separately verified [carry experiment](carry.mkt)
reduced the CPU penalty on full-width amounts but slowed the retail case.

The [payment experiment](payment.md) adds precise rejection conditions and
a direct amount comparison for payments without waivers. It beat the original
Rust reference on all seven distributions in two runs. Giving Rust the same
validation order narrows the lead and reverses it on some workloads.
[Compare both references](compare.py) before drawing a performance conclusion.

The [batch capacity experiment](capacity.md) checks room for the entire
slice once. It led on seven workloads against the original Rust loop,
six against the Rust payment shortcut and five with both shortcuts in
Rust. The combined speed gate remains open on maintenance and overflow.

The [grouped experiment](grouped.md) validates maintenance amounts by
guarded subtraction and computes three independent checked additions.
It led on late overflow and both chained million-row trials against
the strongest Rust control. The maintenance-heavy and carry-heavy
elapsed comparisons remain open, as does [native Linux P4](linux.md#native-x86-64-measurement).

The [count-first experiment](count.md) makes the successful ARM64
maintenance path three instructions shorter. It led matched Rust on
full-width carries in all four runs and trailed on 95% maintenance.
A direct comparison against grouped shows where the change helps
and where it costs time. Both versions remain opt-in.

The [caller audit](../../../../formal/native/reconciliation/README.md#rust-caller-and-returned-tuple)
checks all 16 calls and the returned tuple for the count-first ARM64
binary. Two [additional timing runs](count.md#two-additional-runs)
again favored Makoto on the full chain. The separate slices passed
six and three of seven elapsed gates respectively. The
[Linux kit](linux.md#count-first-linux-x86-64-measurement) is ready
for native measurement.

The [deferred maintenance variant](delta.md) reconstructs scheduled
amounts from the new collected and waived amounts on exit. It keeps the
checked fallback. Against Rust with the same optimization, it passed
30 of 31 elapsed comparisons in each of [two campaigns](delta.md#repeat-campaign).
The [third study](delta.md#third-measurement) covered 16 comparisons
per control. In the [fourth study](delta.md#fourth-measurement) Makoto
passed all 16 against matched Rust and 28 of 31 including additional
seeds. It passed 13 of the same 16 every time, including all eight
chain runs. This variant remains opt-in. The [stack proof](../../../../formal/native/reconciliation/README.md#deferred-stack-bytes)
covers the returned tuple and first invalid row with a shared byte
memory for all three frames of the measured Apple ARM64 image.
The [driver proof](../../../../formal/native/reconciliation/README.md#receipt-array-to-closure)
derives the columns and selected closure call from a million seeded
receipts. For any seed it proves the returned sums and, with a single
benchmark defect, the exact location and code of the first refusal.
A separate probe checks every live column byte and exercises retry
across chunk boundaries. The [linked generator](../../../../formal/native/reconciliation/README.md#linked-receipt-generator)
checks the fixed seed through the seven sums. Old scratch can survive
in inactive fields even when it has no effect on the result.

The [adaptive variant](adaptive.md) samples kind changes before choosing
between two fast paths. The [valid-first follow-up](valid_first.md) also
changes the order of checks on the regular path. On the measured M1 Ultra
it passed all 36 elapsed comparisons against the deferred Rust control,
including both skewed workloads. With the [same changes in Rust](valid_first.md#rust-with-the-same-algorithm),
Makoto passed 4 of 18. The [machine audit](../../../../formal/native/reconciliation/README.md#adaptive-and-valid-first)
checks these exact linked kernels with a separate interpreter and
conditional induction. Both variants remain opt-in.

The [payment-first follow-up](payment_first.md) passed 14 of 36 comparisons
against the Rust control with the same selector. It passed on both
skewed workloads and overflow in every run. Full-width carries had the
largest remaining deficit at 2.39%.

The [residual-credit experiment](residual.md) changes seven ARM64 words
in the mixed loop. It passed 20 of 36 comparisons against the unchanged
Rust control. Balanced and carry inputs each passed four times. Mismatch
and both chained workloads still missed all four times. The shared host
was heavily loaded. The [linked proof](../../../../formal/native/reconciliation/README.md#residual-credit)
checks all four projected path equations for this build.

The [kind-first load schedule](leading.md) moves the load feeding the
receipt-kind branch one instruction earlier. It passed 34/36 elapsed
blocks against the same Rust control. Mismatch passed all four. One
retail and one chained block missed. All paired CPU medians favored
Makoto. More than half the pairs had scheduling delays on this host,
so the remaining elapsed gate matters.

The [collected-first fee loads](collected.md) passed **36/36** against
the same matched safe Rust control on the M1 Ultra. The median of
the 36 paired block medians was 0.99036. The narrowest lead was 0.08%.
The [linked proof](../../../../formal/native/reconciliation/README.md#collected-first-fees-and-linked-caller)
connects the measured batch to typed Core and the caller's result checks.
This workload-specific result leaves the Linux and service gates open.

The [repeatability check](order.md) passed **18/36** on both elapsed
checks with 120 pairs per block after a 36/36 run of the same binaries.
The four short studies passed 123/144 blocks together. The separate
600-pair run passed 36/36. The [independent ARM64 replay](../../../../formal/native/reconciliation/README.md#independent-arm64-qualification)
checks all eight links for each driver and binds the paired clocks to
the verified kernel.

The [bounded projection caller](projection.md) accepts owned or
borrowed receipts. It processes one batch at a time and exposes the
global retry index. On the million-row generator, reserved vector
payload fell by 98.46%. Both matched implementations benefited. The
new timings include generation and allocation.

## Reproduce locally

The checks and timings run in a Makoto [driver](driver/main.mkt) linked to
one emitted kernel. It holds the kernel against four separate programs:

* the [column references](driver/reference.mkt), one per comparison
  control, each with its own validation order and way of keeping totals
* the [receipt rules](driver/port.mkt), which read whole receipts and
  credit each total as they go
* an [oracle](driver/oracle.mkt) of plain sums
* the [bounded caller](driver/caller.mkt) described in [projection.md](projection.md)

None of them imports the kernel's sources. A small [C host](driver/host.c)
supplies the foreign call, the clocks and the allocation hooks.

The archived results on these pages used Rust controls that ran the same
algorithms. Those programs are retired. The archives keep their sources,
executables and clocks, and the readers here still check them as data. A
new run compares two programs compiled from Makoto, so its ratios cannot
be set against the archived ones.

Build the toolchain with `sh toolchain/bootstrap.sh --snapshot`. Then check
and time one emitted kernel. `KERNEL` is the output of
`makotoc emit-c --library --release`.

```sh
driver=crates/makoto-cgen/benchmarks/reconciliation/driver
sh "$driver/test.sh" "$KERNEL"
sh "$driver/study.sh" --boundaries "$KERNEL" boundary-checks
sh "$driver/study.sh" --samples 120 "$KERNEL" new-study
```

`test.sh` runs every mode, compares each result with the archived digest
and requires the altered oracle, the six altered callers and the malformed
requests to fail. `study.sh` repeats the boundary checks before timing.
It writes the trials, the expected totals, the host load and a digest of
every input. `--references "delta valid-first"` selects the controls to
time. `--against OTHER.c` adds a direct comparison with a second kernel
in both link orders.

To start from a reconciliation package, let [run.py](run.py) build the
release first. The package lives outside this repository. The script
works on a temporary copy and leaves the package alone.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation/run.py
pkg=../niue-payments/niue-makoto/money/reconciliation
python3 "$bench" "$pkg" --tools "$TOOLS" --out new-run
python3 "$bench" "$pkg" --tools "$TOOLS" --services --mutations --samples 120 \
  --out services-run --require-faster
```

The first invocation uses the fixture's own Makoto 0.1.0 and
`makoto-linear/3` pins. The second changes only those two manifest pins to
0.2.0 and `makoto-linear/4` on the copy. The fee algorithm uses the same
source syntax in both. `--tools DIR` names the directory with matching
`kamotsu` and `makotoc` programs. The pre-services compiler requires the
first invocation. Use `--samples N` for any positive multiple of twelve.
Add `--require-faster` to fail unless Makoto wins more than half the pairs
and has a paired median speedup above 1.0 in every trial set. With
review-aware tools this disposable benchmark uses `--unreviewed` and
provides no specification approval.

The script copies both tools, builds a native-proof library release, runs a
fresh verifier and emits C in release mode. The library Ofuda certifies the
source and reproduced Core at stage S0. The separately compiled C and the
driver are outside that certificate.

The C compiler uses C11, `-O3 -fwrapv -fno-strict-aliasing -fno-builtin`
for the kernel. Each arm starts with zero totals and processes the same
seeded retail ledger in chunks of at most 65,535 rows. All timed receipts
are valid, and each trial reuses the same ledger. Overflow and rejection
checks run outside the timer. Each chunk checks its accepted count
and result code. Every repetition compares all seven final totals with the
independent prefix sums. The chain rotates its three arms through all six
orders. Speedup is the median of the paired reference time divided by
Makoto time. A value above one favors Makoto.

Each trial row records the elapsed and thread CPU time of every arm. The
decision uses elapsed time. A gap between the two clocks can help explain
a busy machine's results. Keep the two sets of ratios separate, and keep
the slow trials in the sample.

## Check an archived run

An archived run holds the linked `measure`, its four driver sources, the
emitted C and its object, the package and release, `trials.csv`,
`measurement.log` and a SHA-256 inventory. The readers identify the
retired sources by digest and never compile or run them.

For the 844-goal services fixture on Darwin ARM64, the
[linked batch audit](../../../../formal/native/reconciliation/README.md)
replays the release, rebuilds the executable, checks the loop and
recomputes both clocks' reported statistics. The
[Linux driver](linux.md) runs correctness checks in diskless guests.
To check the timing arithmetic alone, use a Kamotsu built from this
checkout on PATH or pass its path with `--kamotsu`.

```sh
formal/native/reconciliation/timing.sh --archive DIR
```

The retained Apple M1 Ultra run of `7f2d9dfc` used 120 trials on
2026-12-13. All 17,867,493 correctness checks passed. The primary
comparison against Rust columns measured a **1.137× paired elapsed
median**, with 96 wins and 18 of 20 balanced cycles above 1.0.
The paired thread CPU result was **1.129×**, with 108 wins and
20 of 20 cycles above 1.0. The host was heavily loaded. Makoto's
elapsed times for one million rows ranged from 3.6 to 845.6 ms,
with a 3.77 ms median. All samples count. These data describe one
workload and cannot establish a language-wide performance ordering.

One repeat used an identical copy of the measured executable. It passed
17,867,493 checks again. Across another 120 trials, Makoto won 101 on
elapsed time and 110 on thread CPU time against Rust columns. Both
paired medians rounded to 1.128×. The host remained busy. Pooling all
240 pairs without filtering gave 1.131× elapsed and 1.128× CPU.

In the seeded overflow test, 12,366 rows were refused. Makoto and the
column reference kept the prior totals on every refusal. The fixture's
receipt-based Rust port left a partial update in 6,534 cases. This
difference concerns how each implementation commits its changes.

## Revised reconciliation library on 2026-12-13

The revised fixture exposes `record_one` as a public function and has
844 obligations. Both local releases verified the same Core
`sha256:bdc78ba91d5510bbc145efbe2d310919f59f361be107365c20a22fe8093545cb`.
The two runs used the same unmodified source, Rust oracles, driver and
compiler flags on Apple M1 Ultra with Apple Clang 21.0.0 and rustc 1.97.1.
Each run passed 17,867,493 checks, rejected all 19 source mutations and
compared the same seven totals after every trial. Each time column gives
the median nanoseconds per receipt.
The ratios use pairs within the same trial.

| Build | Clock | Makoto | Rust columns | Rust receipts | Paired speedup vs columns | Wins vs columns |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `7e367121` | Elapsed | 4.233 | 4.149 | 4.438 | 0.978× | 31/120 |
| `7f2d9dfc` | Elapsed | 3.641 | 4.098 | 4.214 | 1.126× | 100/120 |
| `7e367121` | Thread CPU | 4.226 | 4.146 | 4.373 | 0.980× | 33/120 |
| `7f2d9dfc` | Thread CPU | 3.642 | 4.100 | 4.205 | 1.125× | 111/120 |

The first build missed the elapsed speed gate. In the second, the
[inlining rule](../../../../toolchain/cgen/cg_hints.mkt) changed just the declaration
and definition of the private record update in the generated C.
The ARM64 assembly retained the public entry point and removed the call
inside `record_batch`. The paired elapsed median exceeded 1.0 in 16 of
20 balanced cycles. The CPU measurement exceeded 1.0 in all 20.
Both runs shared the machine with other builds. The result applies to the
aggregation loop on this host and excludes column construction.

```sh
python3 "$bench" "$pkg" --services --mutations --samples 120 --thread-cpu \
    --trials-csv measured.csv --require-faster
```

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

# Retiring Rust from Makoto

Makoto is built, tested, verified and released from this checkout without
Rust source, generated Rust, Cargo or rustc. The last Rust file was removed
in January 2027. This page records what replaced each part and how it was
checked. The [repository rules](../AGENTS.md) keep it that way.

## Verified removals

| Removed Rust driver | Current implementation | Checks |
| --- | --- | --- |
| Settlement `control.rs` | [Payment width](../crates/makoto-cgen/benchmarks/settlement/control.mkt) | Checked and wrapping multiplication at both widths, ordinary and maximum inputs, invalid arguments |
| Norito `utf8.rs` | [Range differential](../examples/norito/conformance/utf8.mkt) | Independent scalar decoder, 62,967,555 comparisons per kernel selection and direct Makoto examples |
| `utf8_kernel.rs` | [Allocation cases](../crates/makoto-cgen/tests/utf8_kernel.mkt) | 95 suffix cases at 16 offsets and lengths 0 through 144, with identical ordered inputs and expected results to the prior probe |
| `crc16_kernel.rs` and `crc64_kernel.rs` | [Kernel tests](../crates/makoto-cgen/tests/kernel_tests.mkt) | Original independent bitwise C references, native and portable, optimized and sanitized |
| Codecs `reference.rs` | [Independent Makoto reference](../toolchain/maintainer/codecs.mkt) and [consumer](../libraries/conformance/codecs/src/main.mkt) | All six records match the original 6,026 bytes |
| Hashes `reference.rs` | [Makoto drivers](../toolchain/maintainer/hashes) and [independent vectors](../libraries/conformance/hashes/reference.txt) | All 88 records match the original 28,814 bytes |
| Host study `blake3_reference.rs` | [Independent Makoto generator](../libraries/studies/host-callers/diagnostics/blake3_reference.mkt) and [runner](../libraries/studies/host-callers/diagnostics/blake3-reference.sh) | All 48 prefixes matched the [pinned 18,867 bytes](../libraries/studies/host-callers/diagnostics/blake3_vectors.txt) and the independent [streaming equations](../libraries/studies/host-callers/contracts/blake3_equations.mkt). Runs in both compiler modes agreed, also under sanitizers and with a rebuilt seed. A changed message and changed, missing, duplicate and relabeled records failed before output. |
| 23 host study drivers, `blocks.rs` through `transfer.rs`, with 21 Python launchers and `test_transfer.py` | [Comparison programs](../libraries/studies/host-callers/diagnostics/README.md#comparison-programs) with [pinned call counts](../libraries/studies/host-callers/diagnostics/comparisons.tsv) | Every function matched the same number of calls as before, with contracts checked. Generated cases match the Python output byte for byte. Damaged cases and changed answers were refused. |
| BLS study `generate.py` | [Archived vectors](../libraries/studies/host-callers/fields/blst/fixtures.json) with their [sources](../libraries/studies/host-callers/fields/blst/README.md#reference-fixtures) | The vectors are unchanged. `compare.mkt` verifies their SHA-256 before use. |
| Host study `blake3.rs`, `lookup.rs`, `schema.rs`, `trial.rs` and `models.rs`, configuration `diagnostics.rs` and 23 Python runners and references | [Proof tools](../libraries/studies/proofs.mkt) with [controls.sh](../libraries/studies/controls.sh) and its [tables](../libraries/studies/host-callers/diagnostics/controls), [Core tools](../libraries/studies/core.sh), [keyed.sh](../libraries/studies/host-callers/diagnostics/keyed.sh) and [equations.sh](../libraries/studies/host-callers/contracts/equations.sh) | The interpreter gives the archived counts of the Rust one: 43,529,383 steps and 8,013,433 checks for the configuration program. The keyed vectors have the three pinned digests of the Rust fixtures. Every source edit reopens its recorded goals. The row for `write_int_word` was updated, because the pinned library has a newer version of that function. The proof measurements still call the Kamotsu prover. |
| Host study commands `report.py` and `diagnostics/check.py`, `diagnostics/remaining.py` and its test | [report.sh](../libraries/studies/host-callers/report.sh), [check.sh](../libraries/studies/host-callers/diagnostics/check.sh) and [remaining.sh](../libraries/studies/host-callers/diagnostics/remaining.sh) with one [Makoto program](../libraries/studies/host-callers/trials.mkt) and its [test](../libraries/studies/host-callers/trials-test.sh) | Same output as the Python for 17 reports, 49 checks of four exports and five pages of remaining goals. `report.py` keeps what the exporter and `checkout.py` import. |
| Host study comparisons of the block, peer, version, row and wire readers, signers, decimals, signatures, writers and operator settings: 12 Python and 2 C files | [Comparison programs](../libraries/studies/host-callers/diagnostics/README.md#comparison-programs) and [release.sh](../libraries/studies/host-callers/diagnostics/release.sh) for the five isolated libraries | The same call counts, among them 14,135,232 bitmap checks. The Makoto case generators write the bytes of the Python ones. Changed answers and malformed cases are refused. The five releases have the same source digests, obligations and cases. Three programs build some modules without their contracts. |
| Configuration study `vectors.py` and `test_check.py` | [vectors.sh](../libraries/studies/configuration/vectors.sh) with a [Makoto program](../libraries/studies/configuration/vector_cases.mkt), [its test](../libraries/studies/configuration/vectors-test.sh) and the [test of the inventory](../libraries/studies/configuration/check-test.sh) | The 2,016 queries are the bytes of the Python version, and the same 1,403 answers, 157 limits and 456 path boundaries pass. Both versions gave the same verdict and output on 300 randomly changed pairs of answers. Changed queries, answers, documents and libraries are refused. |
| Service JSON launchers `check-services-json.py`, `check-services-json-receipt.py` and their two test files | [Generic](../scripts/check-services-json.sh) and [typed](../scripts/check-services-json-receipt.sh) scripts with a [comparison program](../scripts/services-json/compare.mkt) and a [test](../scripts/services-json/test.sh) | Same documents, pinned digests, output and report bytes as the Python version. 3,000 damaged reply streams gave the same verdict and message. The typed comparison ran on made-up receipts only, because the historical one is not on this Mac. |
| Benchmark `wide_division.rs` | [Makoto driver](../crates/makoto-cgen/benchmarks/wide_division.mkt) and [launcher](../crates/makoto-cgen/benchmarks/wide_division.py) | 28,672 operand pairs, both result sums, 378 timed samples, 5,652,480 signed and unsigned sanitizer cases |
| Windows `byte_order.rs` | [Makoto control](../formal/native/windows/byte_order.mkt) and [instruction shim](../formal/native/windows/byte_order.c) | 196,608 cases per architecture, high-bit clearing and refusal of the unbound identity function |
| Service JSON `reference.rs` | [Generic reference](../scripts/services-json/reference.mkt) and [client](../scripts/services-json/client.mkt) | 1,259 documents, 806 parser acceptances and 453 refusals, all 266 historical writer differences preserved |
| Service JSON `receipt.rs` | [Typed reference](../scripts/services-json/typed_reference.mkt) and [adapter](../scripts/services-json/receipt.mkt) | 18 identical payloads, 122 reader and 10 writer refusals |
| Norito `reference.rs` | [Frame and literal reference](../examples/norito/conformance/reference.mkt) and [client](../examples/norito/conformance/driver.mkt) | All 142 archived cases, byte agreement both ways on 102 frames and ten literals, 18 binary and 13 literal rejections |
| Norito `strict_scalar.rs` and its generated wrapper | [Scalar driver](../examples/norito/benchmark/strict_scalar.mkt), [reference](../examples/norito/benchmark/crc_reference.mkt) and [timing](../examples/norito/benchmark/timing.mkt) | 8,272 slices, scalar machine code audit, optimized and sanitized samples and timing controls |
| Norito `driver.rs` and `read.rs` | [Dense benchmark](../examples/norito/benchmark/dense.mkt) and [fixed-layout reference](../examples/norito/benchmark/dense_reference.mkt) | 48 frame controls, borrowed offsets, malformed inputs, four reader and writer configurations |
| Norito `literal.rs` | [Literal benchmark](../examples/norito/benchmark/literal_workload.mkt), [public API](../examples/norito/benchmark/literal.mkt) and [independent reference](../examples/norito/conformance/reference_literals.mkt) | 64 wire encodings and borrowed ranges, short outputs, invalid inputs, both checksum modes |
| Norito `typed_batch.rs` | [Receipt batches](../examples/norito/benchmark/batch_workload.mkt) and [compact reference](../examples/norito/benchmark/typed_reference.mkt) | 1,088 prefix and boundary checks, counter wrap, empty batches, short outputs, 12 timed cases |
| Norito `typed.rs`, `prepared.rs` and `timing.rs` | [String workload](../examples/norito/benchmark/string_workload.mkt), [retained values](../examples/norito/benchmark/typed_api.mkt) and [timer](../examples/norito/benchmark/timing.mkt) | 16 ordinary cases, 704 sweep inputs, archived sums, saved binaries, both UTF-8 modes and both clocks |
| Inline Rust reference generated by `parallel.py` | [Independent serial map](../examples/norito/benchmark/map_reference.mkt) | Fixed shifts and all 64 runtime shifts with scalar and slice keys, serial and dispatched results |
| Norito `public_frame_reader.rs` | [Public reader](../examples/norito/conformance/public_frame_reader.mkt) and [aligned String codec](../examples/norito/conformance/aligned_string.mkt) | All 744 archived observations on checked and release images, including padding, refusal and mutation controls |
| Norito `public_string_abi.rs` | [Public writer](../examples/norito/conformance/public_string_abi.mkt) and [ABI hooks](../examples/norito/conformance/writer_api.mkt) | 7,044 exact rows per image, 14,088 successful writes, 7,044 short buffers and 14 mutation controls |
| Norito `public_prevalidated.rs` and `fixed_prevalidated.rs` | [Shared timing driver](../examples/norito/benchmark/prevalidated.mkt) and [measurement verifier](../formal/native/release/prepared_timings/src/main.mkt) | 3,042 archived samples matched on order, capacity, length, operations and guard sum. Both report formats verified against the archived image |
| Learn example `minimize.rs`, `ranges.rs` and `landscapes.rs` | [Benchmark](../crates/makoto-learn/examples/minimize.mkt), [solver](../toolchain/learn/minimize.mkt) and [previous policy](../examples/learn-minimize/scaling/regions/previous.mkt) | Both policies match their own 14,976 integer rows, 9,344 landscape rows through column 12 and 3,666 timed case identities and call counts |
| Learn example `minimize_big.rs`, `families.rs` and `legacy.rs` | [Benchmark](../crates/makoto-learn/examples/minimize_big.mkt), [16 families](../crates/makoto-learn/examples/minimize_big/families.mkt), [previous search](../crates/makoto-learn/examples/minimize_big/legacy.mkt) and [current search](../toolchain/learn/big/joint.mkt) | All six methods checked against archived results. See [coverage and commands](#arbitrary-precision-benchmark) |
| Learn `Surrogate::predict`, its private nearest-neighbor wrapper and `big::minimize_pool` | [History](../toolchain/learn/history.mkt), [finite pools](../toolchain/learn/pool.mkt), [exact candidates](../toolchain/learn/big/candidates.mkt) and [API guide](learn-minimize.md#reuse-the-makoto-solvers) | The [machine checks](../toolchain/learn/check.sh) recovered full-width targets, 37 observations in each of three wide boxes and all 150 observations across the proposal window. Exact `tests` and `replay-tests` checked index collisions, 131,072-bit distances, ragged rows and a 3,000-candidate search. Both suites passed with the seed and sanitized checked build. The installed minimizer uses the [Makoto search session](../toolchain/learn/big/session.mkt). The [native tuner](../toolchain/learn/benchmark_command/lbench_tune.mkt) uses the Makoto pool selector. |
| Learn `regions/timing.rs` | [Paired timer](../examples/learn-minimize/scaling/regions/timing.mkt) | 3,402 cases match on version, order, workload and calls. Wall, thread CPU and objective replay times are measured anew |
| Learn `big::minimize` and the remaining 19 cases in `minimize/big/tests.rs` | [Fresh box search](../toolchain/learn/big/boxes.mkt), [finite products](../toolchain/learn/big/finite_tests.mkt), [wide integers](../toolchain/learn/big/width_tests.mkt) and [joint moves](../toolchain/learn/big/interaction_tests.mkt) | [Box tests](learn-minimize.md#checking-a-fresh-box-search) passed with the pinned seed and the checked compiler with address and undefined behavior sanitizers. Direct enumeration agreed on 60 boxes at two budgets. Tests retained 16,384-bit widths, signed targets, descent bounds, misleading guides and a failed measurement's diagnostic. |
| Learn eleven fixed-width box and pool tests in `minimize/tests.rs` | [Adapter checks](../toolchain/learn/big/fixed_tests.mkt), [wide histories](../toolchain/learn/big/fixed_width_tests.mkt), [objectives](../toolchain/learn/big/fixed_score.mkt) and [observation reader](../toolchain/learn/big/fixed_checks.mkt) | [Fixed-width checks](learn-minimize.md#checking-fixed-width-searches) passed with the seed and with address and undefined behavior sanitizers. Thirty small boxes exhausted without repeats. Budgets 7 and 19 matched the 37-call prefix on three wide boxes. The nineteenth measurement stopped on a target, lower bound or failure. Pool ordering preserved original row identities. |
| Learn final 79 cases and module in `minimize/tests.rs` | [Sweeps](../toolchain/learn/sweep_tests.mkt), [projections](../toolchain/learn/projection_tests.mkt), [observation log](../toolchain/learn/probe_log.mkt) and [recovery suites](learn-minimize.md#checking-search-recovery) | The seed and the checked compiler with address and undefined behavior sanitizers passed `tests`, `recovery-tests` and `fixed-tests`. All 256 binary points were distinct. The 640-axis search reached its target. Packed and ordinary probes matched for 165 and 256 calls. The live adapter preserved `probe failed` on call 75. |
| Learn all eight unit tests in `minimize/block.rs` | [Block orders and index](../toolchain/learn/block_checks.mkt), [rounding](../toolchain/learn/rounding_tests.mkt) and [projection rows](../toolchain/learn/projection_checks.mkt) | [Block checks](learn-minimize.md#checking-block-searches) passed with the seed and with address and undefined behavior sanitizers. Direct draws matched cache hits, misses and advanced streams. The default optimizer overhead suite passed, including grouped and full-width keys. |
| Learn both Kamotsu unit tests in `minimize/trace.rs` | [Checkpoint writer](../toolchain/learn/big/checkpoint_cases.mkt), [two readers](../examples/learn-minimize/scaling/big/checkpoint-cases.sh) and [typed replay](../toolchain/learn/big/saved_tests.mkt) | Four disk snapshots round-tripped. Both inspectors matched the complete table and JSON for a tied minimum of −3 × 2⁵⁰⁰⁰. Resume distinguished invalid saved bounds from out-of-range measurements, including excluded rows. The checked build passed the writer, replay and primary inspector checks with address and undefined behavior sanitizers. |
| Learn six history and guide tests in `minimize/big/tests.rs` | [Box replay](../toolchain/learn/big/replay.mkt), [candidate replay](../toolchain/learn/big/candidate_tests.mkt) and [checked histories](../toolchain/learn/big/checked_candidate_tests.mkt) | The sanitized `replay-tests` and `checked-tests` passed. Six interruptions preserved the full 150-call search and each axis's descent count. Guided and unguided pools of 200 rows resumed after 1, 13 and 59 calls. A new target reused four observations without another measurement. |
| Learn tests in `minimize/regions.rs`, `minimize/tests.rs` and `minimize/big/{curve,solve,planes}.rs` | [Regional profiles](../toolchain/learn/regions.mkt), [search controls](../toolchain/learn/region_tests.mkt), [curve](../toolchain/learn/big/curve.mkt), [systems](../toolchain/learn/big/solve.mkt) and [envelopes](../toolchain/learn/big/planes.mkt) | Sixteen cases moved, including the 5,000-bit system and 200 exhaustive grids. The grid minimum is independent of the proposal and both coordinates must be in bounds. The seed and sanitized checked build passed the focused suites. |
| Learn `reconsider/path.rs` | [Comparator](../examples/learn-minimize/scaling/reconsider/path.mkt) and [trace reader](../examples/learn-minimize/scaling/reconsider/traces.mkt) | Six reference digests cover 41,600 rows. All 46 changed paths and 12 unchanged controls matched the archived cost hashes and first differing calls |
| Learn `bend8/isolate.rs` | [Timed replay](../examples/learn-minimize/scaling/bend8/isolate.mkt) and [scheduler](../examples/learn-minimize/scaling/studies/layout.mkt) | Two isolated reports, all six archived load orders and live 1,440-group and 8,640-group runs |
| Learn `check_inputs.rs` | [Proposal checker](../examples/learn-minimize/scaling/check_inputs.mkt) and [early study controls](../examples/learn-minimize/scaling/studies/early-check.sh) | 869,120 matching proposals for each of ten adjacent policies, 721,920 for regional search with the 288-axis cutoff, and 11 first differences confirmed in both directions |
| Learn `overhead.rs` | [Paired timer](../examples/learn-minimize/scaling/overhead/measure.mkt) and [solver profiles](../examples/learn-minimize/scaling/overhead/slot.mkt) | All 39 profiles for 43 pairs matched the general solver on five dimension patterns. Both normal and reversed runs matched 5,760 archived workload rows each. |
| Learn `plateau/target.rs` | [Makoto callback](../examples/learn-minimize/scaling/coco/solver.mkt), [target scheduler and verifier](../examples/learn-minimize/scaling/timing/src/main.mkt) | Live first hits, budget misses, Q48 ceilings and alternating order matched all 98 cases in 16 studies. All 32 archived reports matched byte for byte. |
| Learn `recovery/bridge.rs` | [Grid callback](../examples/learn-minimize/scaling/coco/solver.mkt) and [independent caller](../examples/learn-minimize/scaling/coco/abi.mkt) | Integer and binary64 coordinates at four widths, exact signed Q48 limits, rejected measurements, and live regional pairs on both callback paths |
| Learn `scaling/bridge.rs` | [Makoto box callback](../examples/learn-minimize/scaling/coco/solver.mkt), [solver policies](../toolchain/learn/schedule.mkt) and [trace reader](../examples/learn-minimize/scaling/trace/src/main.mkt) | Six-solver run, 164 archived comparisons, 519 screening rows, 552 pilot runs and wrong-policy rejection |
| Learn `radial_cover.rs` and `radial_first.rs` | [Ring cover](../toolchain/learn/radial/cover.mkt) and [first probe ranking](../toolchain/learn/radial/first.mkt) | All 741 plan integers and both 4,096-entry probe orders match the tables the Rust library embedded. The [check](../toolchain/learn/radial/check.sh) regenerates all three and refuses ten invalid command lines |
| Learn example `radial.rs` and `radial/fresh.rs` | [Panels](../toolchain/learn/radial/panel.mkt), [sampler](../toolchain/learn/radial/probe.mkt), [audit](../toolchain/learn/radial/audit.mkt) and the shared [conic sampler](../toolchain/learn/conic/curve.mkt) | Published probe paths, holdout and fresh panels match. All 1,815 rows and 1,632 probes of the small panel match an independent brute-force reference |
| Learn `extrema.rs`, `extrema_transits.rs`, `extrema_search.rs`, `extrema_windows.rs` and their shared `recordings.rs` | [Search panel](../toolchain/learn/extrema/panel.mkt), [transits](../toolchain/learn/extrema/transits.mkt), [policy](../toolchain/learn/extrema/policies.mkt) and [window](../toolchain/learn/extrema/windows.mkt) benchmarks | The published 65-trial table and both bounded call counts match. The panel, transit report and 20,480 exported counts match an independent exact calculation. The [check](../toolchain/learn/extrema/check.sh) repeats every comparison except that calculation |
| Learn `extrema_open.rs`, its benchmark of the same name and `open_data.rs` | [Held-out thresholds](../toolchain/learn/extrema/open.mkt), [policy benchmark](../toolchain/learn/extrema/open_policies.mkt) and [strict reader](../toolchain/learn/extrema/recorded.mkt) | All 252 benchmark rows match an independent binary64 reference on 14 columns. The published recovery rates, training cutoff, hit counts and 51 of 54 comparisons match. Malformed recordings are refused |
| Learn benchmarks `extrema_transfer.rs`, `extrema_multiscale.rs`, `extrema_earthquakes.rs`, `extrema_cross_domain.rs`, their `search.rs` and the transfer test | [Transfer](../toolchain/learn/extrema/transfer.mkt), [multiscale](../toolchain/learn/extrema/multiscale.mkt), [earthquakes](../toolchain/learn/extrema/earthquakes.mkt) and [cross-domain](../toolchain/learn/extrema/cross_domain.mkt) studies with [region](../toolchain/learn/extrema/region.mkt), [lag](../toolchain/learn/extrema/lag.mkt) and [staged](../toolchain/learn/extrema/staged.mkt) models | Every published table matches across 34,644 rows, and the separate report scripts accept them all. The [check](../toolchain/learn/extrema/studies-check.sh) repeats the averages and refuses mixed folds |
| Learn benchmarks `extrema_pilot.rs` and `extrema_online.rs`, example `extrema_pilot_lengths.rs`, their options and the five shared benchmark modules | [Pilot](../toolchain/learn/extrema/pilot.mkt), [online](../toolchain/learn/extrema/online.mkt) and [length](../toolchain/learn/extrema/lengths.mkt) studies with [prefix](../toolchain/learn/extrema/prefix.mkt), [ridge](../toolchain/learn/extrema/ridge.mkt), [feedback](../toolchain/learn/extrema/feedback.mkt) and [elementary function](../toolchain/learn/extrema/elementary.mkt) modules | 498 published table entries match, and the separate report scripts accept every row and every pilot decision. The [check](../toolchain/learn/extrema/pilot-check.sh) repeats the 64-read tasks, or all of them with `--all`. The unit tests cover values from an independent program. |
| Learn library module `extrema` with its tests | [Searches](../toolchain/learn/extrema/search.mkt) and [certified bounds](../toolchain/learn/extrema/bounded.mkt) that run in memory or one device reading at a time, learned searches of [counts](../toolchain/learn/extrema/counts.mkt), [budgeted regions](../toolchain/learn/extrema/budgeted.mkt) and [packed 256-bit readings](../toolchain/learn/extrema/packed.mkt) with [tuned plans](../toolchain/learn/extrema/tuned.mkt) and [phase pilots](../toolchain/learn/extrema/phases.mkt) | The unit tests keep the probe orders and plans fixed by the Rust tests. A separate Python program computed the same plans for the [sensor example](../toolchain/learn/extrema/sensors.mkt) at five budgets, and minima mirror maxima. All earlier study results still match. An invalid argument stops the program where the library returned an error. `tell` refuses an impossible count and lets the caller read again. In the staged [walk](../toolchain/learn/extrema/walk.mkt) scores must be below 2³². |
| Learn library module `conic` with its tests, example `conic.rs` and `kamotsu learn --architecture conic` | [Fitter and sampler](../toolchain/learn/conic/curve.mkt), [study](../toolchain/learn/conic/study.mkt) and an end-to-end [learner](../toolchain/learn/conic/learn.sh) with its [linker](../toolchain/learn/plane/link.mkt) and [table reader](../toolchain/learn/plane/rows.mkt) | The four published models, probe counts and cutoffs match. All 3,036 rows for the 32 by 32 grids match an independent brute-force search. The learned function runs on every input with contract checks, and the [benchmark](../examples/learn-conic/benchmark.sh) compares all byte pairs with expanded polynomials. The Rust command also issued a native proof of the contract. The Makoto learner does not, because the [source prover](../toolchain/tools/body.mkt) cannot translate signed 64-bit bodies yet. It also has no `--max-error`, sampling or cost ranking, creates a table's function only in a new library, and accepts `i8` features only as separate values |
| Learn library module `radial` with its tests, the last input check of `conic` and `kamotsu learn --architecture radial` | [Fitter](../toolchain/learn/radial/rings.mkt), [sampler](../toolchain/learn/radial/probe.mkt), [thin-band search](../toolchain/learn/radial/band.mkt) and an end-to-end [learner](../toolchain/learn/radial/learn.sh) that shares its [launcher](../toolchain/learn/plane/learn.sh) with conic | The four published models, probe counts and first exact prefixes match, and one probe fewer is refused. A separate Python implementation chose the same probes in 76 default searches and 24 searches for thin bands. The learned function runs on every input with contract checks, and the [benchmark](../examples/learn-radial/benchmark.sh) compares all byte pairs with expanded formulas. The [shared checks](../toolchain/learn/plane/check.sh) cover tables, linking and 36 refused launches. The Rust command also issued a native proof of the contract, and the Makoto learner does not, for the same reason as conic. It always draws probes from the whole input box, so it has no `--inputs`, `--samples`, `--max-error` or cost ranking |
| Learn library module `oblique` with its tests, examples `geometry.rs` and `projected.rs`, and `kamotsu learn --architecture geometry` | [Coordinates](../toolchain/learn/geometry/forms.mkt), [cut sampler](../toolchain/learn/geometry/cuts.mkt), [interpolation](../toolchain/learn/geometry/views.mkt), [fitter](../toolchain/learn/geometry/tree.mkt), [study](../toolchain/learn/geometry/study.mkt) and an end-to-end [learner](../toolchain/learn/geometry/learn.sh) that shares its [launcher](../toolchain/learn/plane/learn.sh) with conic and radial | The five published models, their probe counts at both caps and both published study tables match. A separate Python implementation gave the same scores for 1,023 functions in 13 families, the same 148 search prefixes, the same tree or refusal for 600 random tables, and the same queries for eight functions with one to 16 inputs. The learned function runs on every input with contract checks, and the [benchmark](../examples/learn-geometry/benchmark.sh) compares all byte pairs with separate formulas. The Rust command also issued a native proof of the contract, and the Makoto learner does not, for the same reason as conic. It takes at most 65,536 different inputs and one output, and has no `--inputs`, `--samples`, `--max-error` or cost ranking. The [default sampler](../toolchain/learn/geometry/views.mkt) also supplies the numeric learner and warm starts. |
| Learn default sampler tests in `geometry/tests.rs` and their registration | [Probe tests](../toolchain/learn/geometry/probe_tests.mkt), [pool and budget checks](../toolchain/learn/geometry/study.mkt) and [runner](../toolchain/learn/geometry/check.sh) | All five cases passed with the seed and the sanitized checked compiler. They cover adaptive prefixes, a hidden spike, shared outputs, signed projection, coincident inputs, refused pools and failed measurements. The tests detected a change that discarded a pending request on a width error. |
| Small-integer mode of `kamotsu learn --examples` (`examples_data.rs`) and its tests | An end-to-end [learner](../toolchain/learn/general/learn.sh) for scalars, arrays and records with [linear and ReLU](../toolchain/learn/general/fit.mkt), [deep](../toolchain/learn/general/network.mkt), [greedy](../toolchain/learn/general/tree.mkt), [bounded](../toolchain/learn/general/bounded.mkt) and [boosted](../toolchain/learn/general/boosted.mkt) fitters, [ranking](../toolchain/learn/general/general_search.mkt), [adaptive probes](../toolchain/learn/general/general_pool.mkt) and a [code writer](../toolchain/learn/general/write.mkt) | The [check](../toolchain/learn/general/check.sh) repeats 360 fits, 38 unit tests, the learned packages and the refusals. A separate Python implementation chose the same models in those fits and in 560 random ones. 764 generated functions gave the model's answers in 7,640 comparisons. The learned function runs on every input with contract checks. The standalone learner runs contract checks. For package proofs, native selection, `--keys` and `--prove-equivalent`, use the [installed dispatcher](../toolchain/learn/training/ltrain_dispatch.mkt). It sends tables to the [exact command](../toolchain/learn/exact_command/lexisting_command.mkt) and ordinary teachers to the [training loop](../toolchain/learn/training/ltrain_command.mkt). |
| Learn examples `hidden_graph.rs` and `tree_outputs.rs` | [Graph fitting](../toolchain/learn/hidden_graph/search.mkt), [postorder tree fitting](../toolchain/learn/hidden_fold/train.mkt) and [shared readouts](../toolchain/learn/readout.mkt) | The [benchmark checks](../toolchain/learn/hidden-check.sh) compare 4,792 graph predictions with independent labels, plus root and per-node tree outputs on balanced trees and alternating chains of depth 262,144. All 30 timings and the module tests passed under both sanitizers in a tree without Rust or Cargo files. |
| Learn `hidden_fold::MultiNetwork::predict_root` and its direct checks | [Root prediction](../toolchain/learn/hidden_fold/forest.mkt), [examples](../toolchain/learn/hidden_fold/study.mkt) and [sequence caller](../toolchain/learn/sequence/dense.mkt) | The [full-history reference](../toolchain/learn/hidden_fold/root_tests.mkt) matched 17,028 roots and 51,084 output bytes. The original example, signed held-out inputs, invalid models, cyclic and empty inputs and a 65,536-node chain passed. |
| Learn `hidden_fold::MultiNetwork::predict` and its grouped row checks | [Postorder prediction](../toolchain/learn/hidden_fold/forest.mkt), [worked examples](../toolchain/learn/hidden_fold/study.mkt) and [independent equations](../toolchain/learn/hidden_fold/root_tests.mkt) | The seed and sanitized checked build matched 17,028 rows and 51,084 bytes. Tests cover separately owned rows, up to eight heads, signed inputs, empty forests, cycles and malformed models. [Fold fitting](../toolchain/learn/structured_command/lstr_fold.mkt) connects the package command to the predictors. |
| Learn example `structured_outputs.rs` | [Joint graph and tree study](../toolchain/learn/structured_outputs.mkt) | All ten workloads passed. Reusing dot products and stopping losing trials early preserved all 2,020 model words. Across six alternating runs of each Makoto build on ARM64 macOS at `-O2`, the median fit for all vertices of 32 rings with three outputs fell from 105.45 to 90.16 ms. |
| Learn example `learned_length.rs` | [Count rules](../toolchain/learn/length/gate.mkt), [graph](../toolchain/learn/length/graph.mkt) and [tree](../toolchain/learn/length/tree.mkt) | Candidate order matched independent enumeration for 169 length pairs. Tests cover silent senders, repeated rows, invalid graphs, cross-tree links and empty results. All 14 workloads checked the bytes against independent labels, up to 524,284 rows. |
| Learn `length` grouped graph and tree prediction | [Owned rows](../toolchain/learn/emissions.mkt) and [graph checks](../toolchain/learn/length/graph_tests.mkt) | All 96 graph configurations matched dense propagation and independent equations. Tests include repeated rows, silent children, invalid links and all eight channel counts. The [graph](../toolchain/learn/structured_command/lstr_outputs.mkt) and [tree](../toolchain/learn/structured_command/lstr_fold.mkt) adapters handle package fits. |
| Learn `length/tests.rs` and its registration | [Graph](../toolchain/learn/length/graph_tests.mkt), [tree](../toolchain/learn/length/tree.mkt) and [gate](../toolchain/learn/length/gate.mkt) checks | The seed and sanitized checked build passed the seven ported cases and 14 study rows. Checks include two graph layers, silent senders, 169 independently enumerated gate targets and a tree of depth 262,144. The installed command uses the [structured fitters](../toolchain/learn/structured_command/lstr_fits.mkt). |
| Learn fold emitter test in `structured/fold/vector.rs` | [Channel dependencies](../toolchain/learn/writers/fold_plan.mkt), [fold writer](../toolchain/learn/writers/fold_writer.mkt) and [replay](../toolchain/learn/writers/fold_replay.mkt) | The original cross-child test and all 4,096 combinations of three-channel dependencies and root sets passed. Full and pruned folds agreed with independent signed and clipped examples. The [vector emitter](../toolchain/learn/structured_command/lstr_vector.mkt) computes the live channels. |
| Learn `hidden_emit/tests.rs` and its registration in Kamotsu | [Graph writer](../toolchain/learn/writers/graph_writer.mkt), [scalar cases](../toolchain/learn/writers/graph_cases.mkt), [records](../toolchain/learn/writers/graph_records.mkt) and [replay](../toolchain/learn/writers/graph_replay.mkt) | All eight scenarios moved to Makoto. The seed and sanitized checked build replayed 72 scalar comparisons on 33 graphs, signed record outputs and the 16-edge gather boundary. The package writers cover [scalar](../toolchain/learn/graph_command/lgra_hidden.mkt) and [multi-output](../toolchain/learn/graph_command/lgra_outputs.mkt) graphs. |
| Learn `hidden_graph/tests.rs` and its registration | [Fits](../toolchain/learn/hidden_graph/fit_checks.mkt), [refusals](../toolchain/learn/hidden_graph/refusals.mkt), [predictor](../toolchain/learn/hidden_graph/network.mkt) and [search](../toolchain/learn/hidden_graph/search.mkt) | The graph section of `hidden-check.sh` passed on both builds, including all eleven scenarios and five study rows. Tests check exact learned coefficients, two-layer early stopping, eight hops on 1,024 vertices, held-out predictions, malformed packed records and 4,096 parallel messages. |
| Learn tests in `rows.rs` and `structured/outputs.rs`, examples in `length.rs` and `hidden_graph.rs` | [Interpreter labels](../toolchain/learn/writers/labels.mkt), [vertex output](../toolchain/learn/writers/vertices.mkt), [filter example](../toolchain/learn/writers/vertex_cases.mkt) and [one-hop fit](../toolchain/learn/hidden_graph/fit_checks.mkt) | Four cases check result identity, row shape, lengths through 256, active columns, padding and record order. The fitted filter recovered threshold 5 and returned `[2]`. The one-hop fit returned 33. The installed command uses the [row writer](../toolchain/learn/structured_command/lstr_rows.mkt) and [output reader](../toolchain/learn/structured_command/lstr_outputs.mkt). |
| Learn tests in `fold.rs` and `hidden_fold.rs` | [Affine folds](../toolchain/learn/structured/fold.mkt), [clipped chain](../toolchain/learn/structured/study.mkt) and [hidden fits](../toolchain/learn/hidden_fold/train.mkt) | All eleven cases moved. Both compilers passed 59 hidden-state workloads. Tests compare every depth through 10,000 and every row of both 65,536-node chains, exchange child matrices and check eight shared outputs. |
| Learn `graph/tests.rs`, `feature_graph/tests.rs`, their registrations and both module examples | [Scalar checks](../toolchain/learn/structured/scalar_checks.mkt), [feature checks](../toolchain/learn/structured/attribute_checks.mkt), [projections](../toolchain/learn/structured/attributes.mkt) and [bounded readout](../toolchain/learn/structured/affine.mkt) | Both builds passed the 14 ported cases and five structured workloads. A separate full-graph calculation checks every prefix through eight layers. The signed fit reproduces all three weights, bias, divisor and the held-out −169. Clipping to a byte or reversing the root edge test broke replay. |
| Learn `sequence::stream` grouped prediction and `collect_rows` | [Stream collector](../toolchain/learn/stream/stream.mkt) and [tests](../toolchain/learn/stream/stream_tests.mkt) | Graph and tree rows matched independent alternating formulas through 65,537 and 513 rows respectively. Both refused `usize::MAX` collections. The lazy iterator still served requests at that horizon. |
| Learn grouped graph and tree prediction in `sequence::{stop,predicate,function}` and `stop::rows` | [Thresholds](../toolchain/learn/stop/stop.mkt), [predicates](../toolchain/learn/predicate/predicate.mkt) and [full-position rules](../toolchain/learn/function/function.mkt) | Seed and sanitized checked builds passed the threshold, predicate, full-position and generalization studies. Tests cover zero and truncated output, malformed rules, loops, forests and held-out inputs. |
| Learn example `structured.rs` | [Scalar graph search](../toolchain/learn/structured/scalar.mkt), [node and edge projections](../toolchain/learn/structured/attributes.mkt) and [affine tree rule](../toolchain/learn/structured/fold.mkt) | Checked 144 sparse graphs, 80 unseen chains, 32 unseen threshold examples and 262,144 linked nodes. Restricting each trial to reachable features preserved all 344 model words and another 2,752 across all 16 channel subsets. Across six alternating runs of each Makoto build on ARM64 macOS at `-O2`, the median attributed fit fell from 267.72 to 64.56 ms. |
| Learn example `sequence.rs` | [Study](../toolchain/learn/sequence/study.mkt), [fitting](../toolchain/learn/sequence/fit.mkt), [fast decoder](../toolchain/learn/sequence/decoder.mkt) and [independent dense loop](../toolchain/learn/sequence/dense.mkt) | [Checks](../toolchain/learn/sequence/check.sh) passed all 28 sequence tests and 16 workloads in text and JSON Lines modes, normally and with both sanitizers. Both decoders matched the teachers. A separate 3,840-case comparison matched all 1,157,760 bytes. |
| Learn `sequence` grouped graph and tree prediction | [Byte-length sequences](../toolchain/learn/sequence/sequence.mkt) and [tests](../toolchain/learn/sequence/training_tests.mkt) | Both builds checked row boundaries, signed clipping, saturation, invalid graphs and forests, malformed models and cross-channel transitions. The [sequence check](../toolchain/learn/sequence/check.sh) also fits a tree model and predicts a 100,000-node chain with a 64 KiB stack in the ordinary build. |
| Single-tree `predict_flat` for byte-length, streamed and full-position sequences | [Leaf example](../toolchain/learn/sequence/training_tests.mkt), [stream tests](../toolchain/learn/stream/stream_tests.mkt) and [full-position tests](../toolchain/learn/function/trajectory_tests.mkt) | The leaf countdown, a 262,144-node stream on a 64 KiB stack, refusal of an oversized stream, all 65,536 full-position pairs and 512 held-out pairs passed. |
| Single-tree `predict_flat` for threshold stopping | [Stopping rules](../toolchain/learn/stop/stop.mkt) and [tests](../toolchain/learn/stop/stop_tests.mkt) | Original and capped training sets each passed all 65,536 byte pairs. The initial and reverse thresholds, invalid operands and 262,144-node chain passed. The ordinary build ran the chain on a 64 KiB stack. |
| Single-tree `predict_flat` for predicate stopping | [Predicate decoder](../toolchain/learn/predicate/predicate.mkt) and [tests](../toolchain/learn/predicate/predicate_tests.mkt) | Bulk and row-by-row output matched independent equations for all 65,536 byte pairs and 11,265 emitted rows. The tests include caps of zero and one, empty input, cycles and restarting across trees. |
| Learn single-tree `stream` in four modules, predicate `stream_until`, three context methods and `tree_context` | [Counted streams](../toolchain/learn/stream/stream_tests.mkt), [thresholds](../toolchain/learn/stop/stop_tests.mkt), [predicates](../toolchain/learn/predicate/predicate_tests.mkt) and [full positions](../toolchain/learn/function/trajectory_tests.mkt) | Seed and sanitized checked builds passed 79 workloads across five studies. Checks cover partial reads through exhaustion, collecting the tail of a 70,000-row stream, seeks at `usize::MAX`, failed reopens and callbacks through position 1,025. Lazy predicate collection matched the independent rule on all 65,536 byte pairs. |
| Learn graph `stream` in `stop`, `predicate` and `function`, predicate `stream_until` and `custom` | [Threshold reader](../toolchain/learn/stop/stop.mkt), [caller decisions](../toolchain/learn/predicate/predicate.mkt) and [full-position reader](../toolchain/learn/function/function.mkt) | Both builds passed the 63 affected workloads, graph countdowns for all 256 inputs, the stop at position 510 and a partial read before a table hit at 65,537. Tests rejected separate changes that wrapped callback indices at 256 or emitted a stopped row. |
| Learn `Predicate::evaluate`, `Function::evaluate`, `Function::fit`, `Function::fit_generalizing` and their standalone full-position fitting helper | [Byte decisions](../toolchain/learn/predicate/predicate_tests.mkt), [function fitting](../toolchain/learn/function/rules.mkt) and [direct tests](../toolchain/learn/function/function_tests.mkt) | Seed and sanitized checked builds passed all 46 predicate, function and generalization workloads. The tests cover all 256 three-input truth tables, byte parity, 2,048 full positions and 1,027 table keys, reversed samples, conflicting labels, unseen affine deadlines and invalid programs. Both compilers emitted identical C for all five reader studies. |
| Learn rule writer test modules in Kamotsu `sequence/predicate.rs` and `sequence/function.rs` | [Records](../toolchain/learn/writers/record.mkt), [first-hit plans](../toolchain/learn/writers/plan.mkt), [source](../toolchain/learn/writers/source.mkt), [tables](../toolchain/learn/writers/lookup.mkt) and [independent replay](../toolchain/learn/writers/replay.mkt) | Both builds produced identical Makoto and seven JSON records. All 192 comparisons with the evaluators and the ten original table cases passed. Independent tests rejected the last matching key, the wrong position bit and inverted branch polarity. |
| Learn translation and period-two tests in Kamotsu `sequence.rs` and `sequence/stream.rs` | [Planner](../toolchain/learn/writers/rollout.mkt), [loops](../toolchain/learn/writers/loops.mkt) and [replay](../toolchain/learn/writers/loop_replay.mkt) | The planner rejects clipping, drift and other-channel or position inputs to a translation. The seed ran 23 generated comparisons plus independent tests. Replay rejected a scan that stopped at 1,024, a wrong position byte and a missing odd-row increment. |
| Learn counted stream `count`, `nth` and `last` overrides and two unused stopping iterator size hints | [Reader](../toolchain/learn/stream/rows.mkt), [stream tests](../toolchain/learn/stream/stream_tests.mkt) and [guarded readers](learn.md#learn-when-to-stop) | Both builds passed 16 stream workloads, including partial reads, exhausted readers and machine-sized skips in the unit tests. The guarded readers report upper bounds and stop before emission. |
| Learn library `sequence/function/tests.rs` and its registration | [Trajectory tests](../toolchain/learn/function/trajectory_tests.mkt) and [program tests](../toolchain/learn/function/program.mkt) | All nine cases moved. The fitted graph accepts a single key at position 66,001, rejects duplicate keys and distinguishes an uncollectable machine-sized horizon from an invalid rule. Tests compare every byte of the drifting two-channel output. |
| Learn library `sequence/stop/tests.rs`, `sequence/stream/tests.rs` and their registrations | [Threshold tests](../toolchain/learn/stop/stop_tests.mkt) and [stream tests](../toolchain/learn/stream/stream_tests.mkt) | The eight threshold and nine stream cases cover bulk and lazy countdowns, invalid counts, all byte pairs, periodic trajectories, a 70,000-row seek and 76,500 outputs from the raw feature sum. The count overflow check uses a horizon to reach the machine boundary without exceeding the graph size limit. |
| Learn library `sequence/predicate/tests.rs` and its registration | [Training callbacks](../toolchain/learn/predicate/feedback.mkt), [fit and replay](../toolchain/learn/predicate/predicate_tests.mkt) and [additional horizons](../toolchain/learn/predicate/coverage.mkt) | All nine cases moved. The trace captures 262 graph calls during fitting, six tree calls at positions 0, 1, 0, 1, 2, 3 and no calls at zero limits. A joint row and position test first fires at 273. An unreachable equality after a channel swap yields all 65,537 rows. |
| Learn `sequence/tests.rs`, standalone `Decoder::predict_flat` and the Kamotsu `sequence/handoff.rs` tests | [Decoder](../toolchain/learn/sequence/decoder.mkt), [training checks](../toolchain/learn/sequence/training_tests.mkt) and [handoff planner](../toolchain/learn/sequence/handoff.mkt) | The 13 library cases include conflicting labels, all seven step sizes, one through eight output channels and a signed projection through the forest API. The two handoff cases compare 1,280 contexts against the recurrent decoder and independent formulas, then reject invalid dependencies and malformed heads. |
| Learn example `stream.rs` | [Study](../toolchain/learn/stream/study.mkt), [machine-sized counts](../toolchain/learn/stream/count.mkt), [iterator](../toolchain/learn/stream/rows.mkt) and [teacher formulas](../toolchain/learn/stream/cases.mkt) | [Checks](../toolchain/learn/stream/check.sh) passed 15 stream tests and 16 workloads in text and JSON Lines modes, normally and with both sanitizers. Checked both collection paths through 1,048,577 rows, forests with independent counts and last-row seeks at `usize::MAX` length. |
| Learn example `stop.rs` | [Study](../toolchain/learn/stop/study.mkt), [terminal observations](../toolchain/learn/stop/terminal.mkt), [guarded decoding](../toolchain/learn/stop/guard.mkt) and [teacher formulas](../toolchain/learn/stop/teachers.mkt) | [Checks](../toolchain/learn/stop/check.sh) passed 17 stopping tests and 17 workloads in text and JSON Lines modes, normally and with both sanitizers. Checked every pair of input bytes for the learned crossing, censored observations, independent limits per root and cycles on unseen inputs. |
| Learn example `predicate.rs` | [Boolean study](../toolchain/learn/predicate/study.mkt), [decision trees](../toolchain/learn/predicate/split.mkt) and [supplied functions](../toolchain/learn/predicate/feedback.mkt) | [Checks](../toolchain/learn/predicate/check.sh) passed all 19 workloads. Tests cover byte parity, repeated states and callbacks that distinguish positions 1, 257 and 1,025. |
| Learn example `function.rs` | [Full-position study](../toolchain/learn/function/study.mkt), [rule fitting](../toolchain/learn/function/rules.mkt) and [iteration](../toolchain/learn/function/program.mkt) | [Checks](../toolchain/learn/function/check.sh) passed 12 workloads, all 65,536 tree byte pairs and 4,096 bit and parity decisions. Conflicting labels are refused. Reversed and duplicated observations give the same exact table. |
| Learn example `generalize.rs` | [Generalization study](../toolchain/learn/function/generalize.mkt), [expression search](../toolchain/learn/function/expressions.mkt) and [independent formulas](../toolchain/learn/function/holdouts.mkt) | [Checks](../toolchain/learn/function/generalize-check.sh) passed all 15 workloads. Models trained on even inputs matched all 128 odd graph values and 16,384 odd tree pairs. The symbolic search refused a rule requiring a 16-key table. |
| Learn example `tree_budget.rs` | [Shallow tree survey](../toolchain/learn/trees/survey.mkt), [greedy](../toolchain/learn/trees/greedy.mkt) and [bounded](../toolchain/learn/trees/bounded.mkt) fitters and [automatic comparison](../toolchain/learn/trees/ranking.mkt) | The [check](../toolchain/learn/trees/check.sh) passed 29 tests and matched every [published count](learn-algorithms.md#comparison-with-the-greedy-fitter) across 66,027 datasets. An independent partition search confirmed all 62,464 feasible eight-point tables. Normal, sanitized and rebuilt-seed runs gave identical CSV bytes. |
| Learn example `boosted.rs` | [Sensor grids](../toolchain/learn/boosted/sensors.mkt), [ensemble](../toolchain/learn/boosted/ensemble.mkt) and [size ranking](../toolchain/learn/boosted/trials.mkt) | The [check](../toolchain/learn/boosted/check.sh) passed 40 tests. All 80 rows matched across normal, sanitized and rebuilt-seed runs, including the [published held-out results](learn-boosted.md#held-out-combinations). A [separate learner](../toolchain/learn/boosted/reference.mkt) matched 2,304 biases and 36,864 raw predictions. |
| Learn `boosted/tests.rs`, `tree/bounded/tests.rs` and their registrations | [Wide-integer study](../toolchain/learn/general/study.mkt) and [boosted snapshots](../toolchain/learn/general/boosted.mkt) | The five boosted cases cover half steps, interactions, joint refitting, wide corrections and contradictory labels. Six bounded-tree cases include independent enumeration of 3,072 partition problems, a full 4,097-row refit and the exact emitted split on all 256 byte inputs. Both builds matched the published 360-search checksum. The [general check](../toolchain/learn/general/check.sh) and [package check](../toolchain/learn/general/package-check.sh) passed. The example reader and `seed.qualification` both require compiler input `d91738fb…`. Keep both checks enabled. |
| Learn first ten ranking and intervention cases in `induction/tests.rs` and their `fit` helper | [External teachers](learn-ranking.md#supplying-teacher-answers), [size order](../toolchain/learn/induction/size_tests.mkt), [field projection](../toolchain/learn/induction/field_tests.mkt), [retries](../toolchain/learn/induction/retry_tests.mkt) and [pilots](../toolchain/learn/induction/pilot_tests.mkt) | Checked all 65,536 byte pairs for wrapping addition, minimum and guarded division. One four-field run retained three fields after 265 requests and matched all 512 held-out predictions. All four witnessed fields together caused a refusal. The three orders used identical teacher requests at 2,048 work units. |
| Learn seven checked-learning and composite-operand cases in `induction/tests.rs` | [Teacher sessions](learn-ranking.md#checking-a-fit-with-an-external-teacher), [grids](../toolchain/learn/induction/grid_tests.mkt), [refusals and options](../toolchain/learn/induction/checked_tests.mkt) and [Gray codes](../toolchain/learn/induction/join_tests.mkt) | Three distinct training pairs and 65,533 new labels covered all 65,536 byte pairs. Two corrections sufficed. Optional inputs used 257 canonical records. The wide grid missed a point outside its bounds. A one-unit budget refused the refit for adjacent discrepancies. |
| Learn six probe tests in `induction/probes.rs` and four exploration tests in `induction/explore.rs` | [Typed panels](../toolchain/learn/induction/panels.mkt), [neighbor checks](../toolchain/learn/induction/hints.mkt), [exploration](../toolchain/learn/induction/exploration.mkt) and [mixed-width tests](../toolchain/learn/induction/exploration_tests.mkt) | Every byte appeared 16 times across 4,096 stratified requests. Both wide axes reached every bin. Exact prefixes, teacher refusals, shift directions, the 4,096-value product and all 728 neighbors of a six-field point were checked. |
| Learn two operator-priority tests in `induction/costs.rs` | [Corpus](../toolchain/learn/induction/corpus.mkt) and [canonical table](../toolchain/learn/induction/costs.mkt) | Reversing the 46 size solutions preserved all 600 cells and the published SHA-256 digest. Frequencies 7, 3, 1 and 0 gave costs 1 through 4. Empty training was refused. |
| Learn two comparison-collector tests in `induction/comparisons.rs` | [Stored Core reader](../toolchain/learn/induction/operands.mkt), [scope and order tests](../toolchain/learn/induction/operand_tests.mkt) and [reproduction](learn-ranking.md#reading-comparison-values-from-stored-core) | The collector kept the first 32 of 128 values and followed wrapped constants without leaking branch-local values. The ordinary and sanitized checks matched ten values from Norito’s `simdutf8::valid_utf8` and refused a missing function body. |
| Learn guided and nine opaque cases in `induction/tests.rs` and the `makoto-front` dev dependency | [Checked source fixture](../toolchain/learn/induction/suggestions/src/main.mkt), [guided check](../toolchain/learn/induction/guided_tests.mkt) and [opaque checks](../toolchain/learn/induction/opaque_tests.mkt) | The caller supplied 222 where the inspected teacher returned 111. All eight neighbors kept XOR. The 64-value product used 4,096 pairs and 16 neighbors. Both shift directions and interval endpoints passed. Incomplete guards, malformed vocabularies and out-of-range labels failed closed. |
| Learn parity, eight feedback and two additional opaque cases in `induction/tests.rs` and their shared point checks | [Trace reduction](../toolchain/learn/induction/comparisons.mkt), [ordered sweep](../toolchain/learn/induction/ordered.mkt) and [external teacher checks](../toolchain/learn/induction/ordered_tests.mkt) | The first 32 comparisons determine parity. A reversed comparison located a nested exception across 32-, 64- and 16-bit fields. A 33rd comparison could not supply a label. Five misses exhausted the one-unit budget without publishing a partial repair. |
| Learn final 58 one-bit cases in `induction/tests.rs` and its module registration | [Direct probes](../toolchain/learn/induction/bit_probe_tests.mkt), [checked teachers](../toolchain/learn/induction/bit_teacher_tests.mkt) and [boundary cases](../toolchain/learn/induction/bit_teacher_cases.mkt) | The [ranking check](../toolchain/learn/induction/check.sh) passed 18 direct and 40 checked cases in ordinary and sanitized builds. The [paired check](../toolchain/learn/induction/multiple-check.sh) reproduced the 29-line report. Both suites rejected a one-unit shift in the reflected gap at each of 16, 32 and 64 bits. |
| Learn example `induction_ranking.rs` | [Ranking study](../toolchain/learn/induction/study.mkt), [operator corpus](../toolchain/learn/induction/corpus.mkt), [search](../toolchain/learn/induction/search.mkt) and [scheduler](../toolchain/learn/induction/schedule.mkt) | The [check](../toolchain/learn/induction/check.sh) passed all 195 module tests and the checked source fixture in both ordinary and sanitized builds. All 126 rows matched on deterministic fields with and without sanitizers and with the rebuilt seed. The 109 fits and 17 work-limit refusals reproduced all ten [original](learn-ranking.md#equal-budget-search) and [expanded](learn-adaptive.md#search-at-equal-budgets) summary rows for the current policies and 24 individual work totals. |
| Learn example `counterexamples/labels.rs` and its audit dispatch | [Paired teachers](../toolchain/learn/induction/pairs.mkt), [query cache](../toolchain/learn/induction/queries.mkt), [point repair](../toolchain/learn/induction/opaque.mkt) and [transcript comparison](../toolchain/learn/induction/labels.mkt) | The [check](../toolchain/learn/induction/labels-check.sh) passed 58 tests. All 64 rows matched with and without sanitizers and with the rebuilt seed. Both budgets reproduced the [published query totals, 72 hidden errors and eight positive controls](learn-adaptive.md#what-the-24-label-only-failures-reveal). |
| Learn example `counterexamples.rs` modes `--multiple`, `--multiple --bit`, `--fresh` and `--parity-case` | [Study](../toolchain/learn/induction/multiple.mkt), [refit](../toolchain/learn/induction/refit.mkt), [checked teachers](../toolchain/learn/induction/comparisons.mkt), [full orderings](../toolchain/learn/induction/feedback.mkt) and [bit search](../toolchain/learn/induction/bit.mkt) | The [check](../toolchain/learn/induction/multiple-check.sh) passed 81 tests and six argument refusals. All 1,611 report rows matched across ordinary, sanitized and rebuilt-seed runs. |
| Learn example `counterexamples.rs` sweeps from `--paired` through `--twenty-two-validation` | [Fixture streams](../toolchain/learn/induction/sweeps.mkt), [archived coordinates and filters](../toolchain/learn/induction/archive.mkt) and [reports](../toolchain/learn/induction/archive.txt) | The [80 options](learn-adaptive.md#replaying-the-archived-panels-in-makoto) cover 139,776 original rows and 123 focused replays, for 141,705 rows across all policies. The twenty-second sets have seven parity misses. |
| Learn example `counterexamples.rs`, default and `--bit` | [Wide fixtures](../toolchain/learn/induction/wide.mkt), [interval and shift repairs](../toolchain/learn/induction/guards.mkt) and [reports](../toolchain/learn/induction/wide.txt) | All 960 shared rows matched. Full feedback and parity each passed all 539,072 checks on 96 panels. The [check](../toolchain/learn/induction/multiple-check.sh) passed with the pinned seed, sanitizers and a two-stage rebuilt seed. This removes the last Rust example in the crate. |
| Learn integration target `tests/memory.rs` | [Public client](../toolchain/learn/memory/study.mkt), [fitter](../toolchain/learn/memory/memory.mkt), [predictor](../toolchain/learn/memory/model.mkt) and [refusals](../toolchain/learn/memory/refusals.mkt) | The [check](../toolchain/learn/memory/check.sh) reproduced all 4,096 arbitrary labels on twelve inputs, rejected conflicting labels and invalid teacher answers, and passed with the pinned seed, sanitizers and a two-stage rebuilt seed. |
| Learn `memory/tests.rs` and its registration | [Memory tests](../toolchain/learn/memory/study.mkt) and [input streams](../toolchain/learn/memory/fixtures.mkt) | All four cases passed in the seed and sanitized builds. They check the exact split at 1,000,003, a complete 256-entry table, a hidden exception at 197 and both operand orders of a guarded mask with 1,024 fresh rows each. The history of teacher calls and predictions matched the stored checksums. |
| Learn `discover/tests.rs`, its registration and the tests in `discover/support.rs` | [Support inference](../toolchain/learn/discover/support.mkt), [graph tests](../toolchain/learn/discover/tests.mkt), [emission](../toolchain/learn/discover/render.mkt) and [package tests](../toolchain/learn/discover/check.sh) | All six cases passed. Independent replay checked 256 emitted truth tables on every byte. The tests cover shared nodes, alignment, incomplete tables, conflicting labels, the scan limit and source budgets. |
| Learn `representation/tests.rs`, its registration and the tests in `representation/places.rs` | [Numeric expansion](../toolchain/learn/representation/expansion.mkt), [place inference](../toolchain/learn/representation/places.mkt), [fit tests](../toolchain/learn/representation/tests.mkt) and [signed probes](../toolchain/learn/representation/place_checks.mkt) | Both compilers passed the nine original cases, including the 24-field product and mixed radices. The checks also cover the 65,536-query limit, failed calls, trace mismatch and checked arithmetic. |
| Learn tests in `bit_tree.rs` and `bit_tree/emit.rs` | [Public fit checks](../toolchain/learn/bit_tree/tests.mkt), [emission tests](../toolchain/learn/bit_tree/render.mkt) and the [independent scalar reference](../toolchain/learn/bit_tree/reference.mkt) | All six cases passed with the seed and the checked compiler under address and undefined behavior sanitizers. The [wide fitter](../toolchain/learn/wide_command/lwide_fit.mkt) selects the Makoto bit-tree model. |
| Learn unit tests in `ordered.rs` | [Nine ordered reductions](../toolchain/learn/general/ordered.mkt), [column search](../toolchain/learn/general/general_search.mkt) and [trace checks](../toolchain/learn/general/ordered_tests.mkt) | Fifteen short binary traces trained each readout. All 2,304 predictions on longer traces matched. Signed extrema and 1,093 short signed traces passed. The 360 ordinary searches retained their reference checksum. |
| Learn `dynamic/tests.rs` and its registration | [Typed rows](../toolchain/learn/dynamic/inputs.mkt), [loop emitter](../toolchain/learn/dynamic/columns.mkt) and [interpreter checks](../toolchain/learn/dynamic/check.sh) | The Makoto frontend compiled seven original signatures. All feature values matched across 96 sequences and 96 graphs. Both example tables also passed. Changed output, a failed contract, a mistyped empty input and malformed tables were rejected. |
| Learn teacher eligibility and publication tests in `cases.rs` | [Package launcher](../toolchain/learn/plane/learn.sh), [publisher](../toolchain/learn/plane/publish.mkt) and [publication tests](../toolchain/learn/general/publication-check.sh) | Same-name and cross-module targets, ineligible lookups, protected package paths and occupied destinations were refused. The valid tone candidate passed all 65,536 inputs and left the original source intact. |
| Learn `feature_use_includes_hidden_units_and_tree_children` in `cases/numeric.rs` | [Numeric model parameters](../toolchain/learn/general/parameters.mkt), [active columns](../toolchain/learn/general/model.mkt) and [report tests](../toolchain/learn/general/parameter_tests.mkt) | The sanitized fitter matched the expected columns and parameter bytes for constants, affine fits, ReLU, deep networks, trees and boosted trees. It refused incomplete branches and layers and a zero divisor. |
| Learn `malformed_dynamic_inputs_do_not_publish_a_model` in `shapes.rs` | [Static package learner](../toolchain/learn/dynamic/learn.mkt), [checked measurements](../toolchain/learn/dynamic/measure.mkt) and [publication tests](../toolchain/learn/dynamic/package-check.sh) | A byte overflow, 4,097 readings, an unknown vertex, an invalid root, an incomplete edge and an empty nested record each produced one `K0603` diagnostic and no output package. |
| Learn four `recursive.rs` unit tests | [Typed record rows](../toolchain/learn/records/panel.mkt), [guarded field access](../toolchain/learn/records/emit.mkt) and [independent Core replay](../toolchain/learn/records/check.sh) | Optional nodes returned 0, 1, 2 and 700. Boxed trees returned 4, 10, 23, 33 and 900. The last input in each set reached the teacher. The tests retain the malformed inputs and the 16-coordinate diagnostic for the union of two valid paths. |
| Learn five tests in `wide.rs` and `wide/numeric.rs` | [Column screen](../toolchain/learn/wide/numeric.mkt), [selector](../toolchain/learn/wide/selection.mkt) and [tests](learn-library-tests.md#cratesmakoto-learnsrcwiders) | Ordinary and sanitized checks selected constant, affine and bit-tree models on the same 256 inputs. They checked both boosted depth limits, 64-bit results, out-of-range cells and conflicting labels. |
| Learn five fitting and scoring tests in `exact/tests.rs` | [Features](../toolchain/learn/exact/features.mkt), [interpolation](../toolchain/learn/exact/basis.mkt), [rounded coefficients](../toolchain/learn/exact/compact.mkt) and [fits](../toolchain/learn/exact/fit_tests.mkt) | Ordinary and sanitized runs checked 33 models against 160 training and 200 fresh inputs each. They recovered 16,384-bit slopes, sixth powers and divisors 2, 3 and 2³⁰⁰. The separate score test clamps 300-bit inputs to bytes. |
| Learn minimax test in `exact/tests.rs` | [Fraction-free solve](../toolchain/learn/exact/linear.mkt), [dual simplex](../toolchain/learn/exact/minimax.mkt) and [independent oracle](../toolchain/learn/exact/minimax_tests.mkt) | Ordinary and sanitized checks matched the exact error on 60 seeded panels against all 5,040 triples. All 540 residuals met their bounds. A zero pivot budget returned a lower bound without claiming optimality. |
| Learn two tests in `exact/tests.rs` | [Rational intervals](../toolchain/learn/exact/interval.mkt), [sampler](../toolchain/learn/exact/sampler.mkt) and [tests](learn-library-tests.md#cratesmakoto-learnsrcexacttestsrs) | Ordinary and sanitized checks agreed with a scan of 13,920 intervals. Two seeded streams produced the same 400 distinct rows including corners. |
| Learn last seven tests and module in `exact/tests.rs` | [Search](../toolchain/learn/exact/search.mkt), [plane selection](../toolchain/learn/exact/planes.mkt), [segments](../toolchain/learn/exact/segments.mkt), [refinement](../toolchain/learn/exact/refine.mkt) and [test map](learn-library-tests.md#cratesmakoto-learnsrcexacttestsrs) | Ordinary and sanitized builds passed all 15 original tests. The checks include 900 fresh two-dimensional predictions, a 4,096-bit corner, a 500-bit jump, bounded noise, a translated quartic, an explicit table and malformed data. |
| Learn four command tests in `exact/request.rs` and `exact/emit.rs` | [Requests](../toolchain/learn/exact/lex_request.mkt), [declarations](../toolchain/learn/exact/lex_decl.mkt), [formula printer](../toolchain/learn/exact/lex_formula.mkt), [coordinate emitter](../toolchain/learn/exact/lex_render.mkt) and [checks](../toolchain/learn/exact/command-check.sh) | The seed and sanitized checked build handled a 4,000-digit budget, inferred names, invalid options, clause selection, examples and signed terms. Both ran 257 polynomial and 514 signed division checks. Makoto Kamotsu replayed all 35 native proof obligations on each run. |
| Learn seven inline tests in `learn/mod.rs` and `learn/options.rs` | [Snapshots](../toolchain/learn/package/lpkg_snapshot.mkt) and [parser cases](../toolchain/learn/package/lpkg_options_tests.mkt) | The self-hosted unit tests checked sharing, dropped locks, three invalid paths and all six option groups. The [package suite](../toolchain/learn/package/check.sh) also matched 282 option lines, 78 destinations and 16 publications and exercised six races. Training uses the Makoto [options](../toolchain/learn/package/lpkg_options.mkt) and [snapshots](../toolchain/learn/package/lpkg_snapshot.mkt). |
| Learn seven standalone table tests in `tests/learn/exact.rs` | [Installed driver](../toolchain/learn/exact/standalone-check.sh) and [report checks](../toolchain/learn/exact/standalone_test.mkt) | All seven passed with an immutable complete Makoto Kamotsu, including 11 malformed tables, native tests and an unreviewed release. The remaining seven cases are covered by the [existing-package checks](../toolchain/learn/exact_command/command_check.sh) and [walkthrough](../toolchain/learn/exact_command/walkthrough_check.sh). |
| Learn six unit tests in `exact/data.rs` and `exact/evaluate.rs`, one comparison in `tests/learn/exact.rs` | [Typed tables](../toolchain/learn/evaluate_command/table_check.sh) and [evaluation](../toolchain/learn/evaluate_command/command_check.sh) | The table suite covered 200 inputs. For 55 refusals the reference gave only a status, so the tests use diagnostics from the original source. Build `q` matched 18 option cases and 38 comparisons, including signed and absolute errors and the missed limit. |
| Learn guarded lookup in `cases.rs` and five tests in `tests/learn.rs` | [Training loop](../toolchain/learn/training/ltrain_attempt.mkt), [command checks](../toolchain/learn/training/lookup-check.sh) and [stage checks](../toolchain/learn/training/stage-check.sh) | Kamotsu passed static and native lookup, including tone composition and a refusal that preserves an existing report. The two models kept the same review pin and the second input matched the first output. The final package replayed 98 obligations without its report. Changes to the prover, arithmetic checker or interpreter each stopped publication with status 3. |
| Learn benchmark tests in `benchmark/paired.rs`, `benchmark/state.rs` and `benchmark/tests.rs` | [Timing and fixture checks](../toolchain/learn/benchmark_command/check.sh), [paired selector](../toolchain/learn/benchmark_command/lbench_bands.mkt) and [state checks](../toolchain/learn/benchmark_command/lbench_state.mkt) | All 13 tests have replacements. The benchmark worker reported 27 series, 39 wide and 34 transition checks with seed-9 on macOS. These include 16 positive timing pairs, both signed and unsigned results, mismatches after allocation and three external runs with more than two calls per batch. |
| Learn warm-start tests in `exact/warm.rs` and `warm_start/rewrite.rs` | [Coordinate bounds](../toolchain/learn/warm_command/lwarm_domain.mkt), [loop rewrites](../toolchain/learn/warm_command/lwarm_loop_tests.mkt) and [recorded searches](../toolchain/learn/warm_command/check.sh) | The six tests cover both words of a U256, all four strategies, arithmetic guards, returns, projections, qualified calls and invalid loops. The unit suite passed alongside 44 loop comparisons, seven affine predictors and 11 runs. |
| Learn two warm-start refusals in `tests/learn/warm_start.rs` and `warm_wide.rs` | [Warm-start package checks](../toolchain/learn/warm_command/command-check.sh) | The linked driver passed seven cases across `easy`, `general`, `bounded` and `wide-refused`. The refusals distinguish an unsupported loop, an unimproved prediction, three out-of-range arguments and an exceeded seed error budget. |
| Learn four numeric command tests in `cases/numeric.rs` | [Single-module packages](../toolchain/learn/training/cases-check.sh) and [report checks](../toolchain/learn/training/ltrain_cases_test.mkt) | The linked driver passed all 13 requests. Exposure, contrast, the signed pair and the window replayed 44, 31, 30 and 31 obligations. Each published source matched the reference. A fresh load without the report produced the recorded source digest. |
| Learn numeric packages in `kamotsu/tests/learn.rs` and `learn/automatic.rs` | [Full package check](../toolchain/learn/training/numeric-check.sh) and [report assertions](../toolchain/learn/training/ltrain_numeric_test.mkt) | All 12 tests passed through the installed command with `NUMERIC_TESTS=all`. They cover proof-driven retries, appended declarations, protected paths, native examples, two objectives, four chained fits, signed arrays and Boolean outputs. |
| Learn three adaptive sampling tests in `cases/probes.rs` | [Probe runs](../toolchain/learn/training/cases-check.sh) and [digest and path checks](../toolchain/learn/training/ltrain_cases_test.mkt) | All six probe requests and the 13 numeric requests passed in one run. The probes cover four bands, reconstruct the 12 measured rows of a shuffled grid and keep the sequence endpoints in order. Two labels, a budget above the pool size and an invalid unmeasured row each failed without publishing. |
| Learn panel and model selection tests in `data.rs` and `structured.rs` | [Numeric checks](../toolchain/learn/numeric_command/check.sh) and [structured checks](../toolchain/learn/structured_command/check.sh) | Both Makoto unit programs passed. They cover the 256-index sample, all 12 native shortlist ranks after 20 reducers, and the two subtree errors at the same exact root. |
| Learn five signature and input tests in `shape.rs` | [Layout package](../toolchain/learn/structured_command/cases/layouts/src/layouts.mkt) and [shape checks](../toolchain/learn/structured_command/shape_check.sh) | The complete compiler replayed eight obligations for the fixture and 16 after replacing the nested function body with its emitted expression. The interpreter rejected an inverted Boolean result. The harness checks all 256 signed ranges, mixed and borrowed endpoints, the unsigned 128-bit maximum, four valid and ten invalid pool rows and the signature and channel limits. |
| Learn five proof-selection tests in `tests/learn/equivalence_modes.rs` | [Mode replay](../toolchain/learn/equivalence/modes-check.sh) and [49 recorded invocations](../toolchain/learn/compare_command/recorded/modes.txt) | The complete command matched all 49 results, including the exact method, amended claims and replay refusals. All 20 rejected requests with an output path left it absent, including empty directories and dangling links. |
| Learn four package tests in `outputs.rs`, `owned_outputs.rs` and `shapes.rs` | [Family replay](../toolchain/learn/training/families-check.sh) and [report checks](../toolchain/learn/training/ltrain_families_test.mkt) | The focused driver fitted the 16-field tree with zero subtree error and replayed 81 obligations. Three malformed graph rows, a wrong teacher length and four incompatible options left no workspace or output in the destination parent. |
| Learn eight wide-record tests in `tests/learn/bit_tree.rs` | [Family replay](../toolchain/learn/training/families-check.sh) and [model checks](../toolchain/learn/training/ltrain_families_test.mkt) | All eight fitted packages proved the direct field read and ran five examples each. The 31-coordinate input matched across 512 training, 4,096 random and 512 boundary observations. Missing samples, explicit native and tree overrides and exhaustive induction all failed before publication. |
| Learn `cases/structured.rs`, its registration and shared trial helpers | [Family replay](../toolchain/learn/training/families-check.sh) and [structured emitter checks](../toolchain/learn/structured_command/check.sh) | All four tests passed. The two-hop model fit 25 rows and the affine trial fit 24. The postorder fold validated 32 roots after training on 108 nodes. Both attributed graph bodies matched 128 observations with 64 benchmark inputs. Four bad rows failed at index 1. |
| Learn two package tests in `tests/learn/exact.rs` | [Exact command recordings](../toolchain/learn/exact_command/command_check.sh) | All seven `first` and 33 `contract` runs matched on the integrated driver with the stages from `q`. They cover mixed-width layouts, native execution, the bytes of a declared target contract, saved predictions and an occupied default name. |
| Learn remaining seven tests in `equivalence/lean/tests.rs` and their registration | [Core pair checks](../toolchain/learn/equivalence/pair_checks/check.sh) and [refinement answers](../toolchain/learn/compare_command/pairs.txt) | The seed-10 engine passed the unit suite and 80 comparisons. Six generated Lean questions kept pending status. Repeated generation, the first projected call and four negative controls passed. Kernel replay remains a separate gate. |
| Learn tests in `feature_emit.rs` and `graph_emit.rs` | [Emitter units and recorded forms](../toolchain/learn/graph_command/text_check.sh) and [network replay](../toolchain/learn/graph_command/network_check.sh) | The seed-10 generators matched 76 forms. The focused front end and `core-run` executed 163 tests on 25 networks and rejected the altered answer. These are interpreter checks. The packaged compiler left the first network’s runtime assertions open with `K0201`. |
| Learn two package tests in `tests/learn/shapes.rs` | [Shape package checks](../toolchain/learn/training/shapes-check.sh) and [timing reader](../toolchain/learn/training/ltrain_timings.mkt) | `static` refused native selection with no tools, left no output and published a static fit. `window` compared two implementations at one rank over 16 paired batches, matched 256 generated inputs and ran four unseen vectors through the published code. |
| Learn remaining nine tests in `tests/learn/bit_tree.rs` and their registration | [Induction package checks](../toolchain/learn/training/induction-check.sh) and [report reader](../toolchain/learn/training/ltrain_induction_test.mkt) | The focused joint training driver refused two invalid requests and published eight proved packages. The complete driver ran 42 examples added after fitting. The checks include the query budgets, the probe digest, cross-pair negatives and both edges of the opaque interval. |
| Learn six tests in `structured/cases.rs` and their registration | [Structured replay](../toolchain/learn/structured_command/cases_check.sh) and [independent assertions](../toolchain/learn/structured_command/rows_test.mkt) | The seed-10 trainer replayed 15 fits and 28 generated sources in the interpreter. Every source digest and validation report matched. The reader checked the trial ranks and both benchmark endpoints. Swapping lengths zero and one and changing a prediction failed separately. Package proof replay remains in `structured_command/check.sh`. |
| Learn last five tests in `tests/learn/exact.rs` and their registration | [Exact command recordings](../toolchain/learn/exact_command/command_check.sh), [independent arithmetic](../toolchain/learn/exact_command/answers_check.sh) and [walkthrough](../toolchain/learn/exact_command/walkthrough_check.sh) | Driver `s` matched 25 large, 36 private and 75 refusal runs. The affine fixture reproduced the historical replay base before rebinding the same 12 goals to the current build. The independent checks verified six recorded answers and the private precondition. All shell blocks and displayed counts in the BigInt example passed. |
| Learn `tests/learn/warm_start.rs`, `warm_wide.rs`, their registrations and three tests in `cases/published.rs` | [Warm-start command](../toolchain/learn/warm_command/command-check.sh) and [independent report reader](../toolchain/learn/warm_command/report_main.mkt) | The complete driver passed 15 cases for the 12 remaining tests. These check mean latency, full-loop steps, the bounds of generated seeds, adjacent signed targets, U256 and a fractional slope above machine precision. The report reader also rejected 17 altered answers. |
| Learn ordered fold test in `tests/learn/shapes.rs` | [Shape package checks](../toolchain/learn/training/shapes-check.sh) | The joint seed-10 driver fit 32 rows, retained the original contract, and handled two permutations and alternating vectors of lengths 4,096 and 4,098. |
| Learn native selection test in `tests/learn/shapes.rs` and pool validation test in `cases/published.rs` | [Shape checks](../toolchain/learn/training/shapes-check.sh), [search prefixes](../toolchain/learn/big/prefix-check.sh) and [package recordings](../toolchain/learn/minimize_command/check.sh) | The complete driver passed the 256-row tone selection and native tests. The seed-10 build matched 15 pool cases and the independent three- and four-query prefixes. Invalid or repeated second candidates blocked publication even with the optimum first. |
| Learn five tests in `tests/learn/refine_contracts.rs` and their registration | [Contract cases](../toolchain/learn/compare_command/recorded/contracts.txt) and [package replay](../toolchain/learn/compare_command/command_check.sh) | The seed-10 driver matched all 20 runs, including status, both streams and every published byte. Replay rejected a substituted digest. Changed arguments, stale state, omitted contracts, a lost increment and an early loop exit failed. |
| Learn five sequence tests in `cases/published.rs` | [Publication and replay](../toolchain/learn/training/finite_checks/check.sh) | The seed-10 driver published five packages with zero assumptions. Each proof replayed after deletion of the training package. Changing only the domain, digest or execution count gave status 1 and `K0603`. |
| Learn two tests in `tests/learn/stream.rs`, one each in `stop.rs` and `shapes.rs` | [Sequence checks](../toolchain/learn/training/sequence_checks/check.sh) and [two-hop case](../toolchain/learn/training/shapes-check.sh) | The complete driver passed native graph and tree selection, independent proof replay and four count mutations. Both scopes refused the wrong leaf value. Two hops passed native testing and ten additional graphs after one hop failed. |
| Learn three tests in `tests/learn/sequence.rs` and one in `stop.rs` | [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) and [allocation replay](../toolchain/learn/training/sequence_checks/allocation_test.mkt) | Both scalar proofs replayed and refused a forged region count. Both proof scopes rejected a changed saturation threshold and a fault in the second loop copy. The fallible decoder learned from isolated vertices, replayed its proof and returned the error variant on the first failed allocation. |
| Learn three tests in `tests/learn/shapes.rs` | [Composition](../toolchain/learn/training/composition/check.sh) and [fold](../toolchain/learn/training/fold-check.sh) | The three-model package passed 18 native examples and 18 additional interpreter cases. The fold handled a depth of 16,384 and both branches. The explicit fold accepted 33 trees after the fixed affine path refused them. |
| Learn three tests in `tests/learn/predicate.rs` and two in `stop.rs` | [Decoder checks](../toolchain/learn/training/sequence_checks/check.sh) and [allocation replay](../toolchain/learn/training/sequence_checks/allocation_test.mkt) | Both models replayed the successful-allocation claim and refused its promotion to a strict claim. An injected second failure distinguished the graph results. A wrong guard, uncovered push and capped-only inputs failed. The rising-byte rule replayed without a steps argument. |
| Learn last test in `tests/learn/stream.rs`, its registration and the cyclic decoder test in `stop.rs` | [Held-out stream proofs](../toolchain/learn/training/sequence_checks/check.sh) and [allocation replay](../toolchain/learn/training/sequence_checks/allocation_test.mkt) | Both finite proofs replayed and rejected a one-step reduction of the horizon. The cyclic rule replayed 60 inputs. Neither an initial stop nor a zero limit allocated. The first required allocation propagated the injected failure. |
| Learn `tests/learn/minimize.rs` and registration | [Package recordings](../toolchain/learn/minimize_command/check.sh) and [prefix checks](../toolchain/learn/big/prefix-check.sh) | The first seed-10 installation matched 389 cases in 22 groups. A separate test of the helper matched 307 cases in 20 groups. The complete optimized build matched all 394 cases after the pool and memory suites grew. The joint driver also passed all 15 pool cases, four-call and three-call boundaries, missing history and obsolete schema cases. |
| Learn last test and registration of `tests/learn/stop.rs` and the bit test in `predicate.rs` | [Decoder checks](../toolchain/learn/training/sequence_checks/check.sh) | Both native implementations passed on each panel. The two finite stopping proofs replayed on 2,628 inputs and rejected shorter horizons. The changed graph learned the second-bit predicate and replayed its proof. |
| Learn `tests/learn/custom_stop.rs` and its registration | [Guard checks](../toolchain/learn/training/sequence_checks/guards-check.sh) | Both native packages replayed after removing access to their source packages. The interpreter rejected missing arguments and checked all five positions. Six invalid predicates failed before publication. |
| Learn last test and registration of `tests/learn/sequence.rs` | [Decoder checks](../toolchain/learn/training/sequence_checks/check.sh) | The graph, tree and three-channel decoders replayed all 1,010 held-out inputs and 6,026 output rows. Both native attempts passed for each package. The handoff weights preserve simultaneous updates. |
| Learn `bit_tree/cases.rs` and its test module registration | [Wide fit checks](../toolchain/learn/wide_command/check.sh) and [family replay](../toolchain/learn/training/families-check.sh) | All six learners selected the same coordinate and used identical panels. Optional padding, changed layouts, budgets and native refusal passed. Across the suite 17 published packages were exact and six incorrect models failed validation. |
| Learn last test and registration of `tests/learn/predicate.rs` | [Decoder checks](../toolchain/learn/training/sequence_checks/check.sh) | The graph and tree packages retained their manifests and contracts. The replay covered 3,204 inputs and 4,820 output rows at horizons 0, 2 and 17. Both native attempts passed on each package. |
| Learn two tests in `tests/learn/shapes.rs` and the horizon test in `counts.rs` | [Shape checks](../toolchain/learn/training/shapes-check.sh) and [count checks](../toolchain/learn/training/sequence_checks/counts-check.sh) | The linked history and four-hop relay passed native tests. The relay also passed both additional graphs. Three hops and all five invalid horizons failed before publication. |
| Learn four tests in `tests/learn/semantic_state.rs` and one in `independent.rs` | [State recordings](../toolchain/learn/compare_command/recorded/state.txt), [native state tests](../toolchain/learn/training/state_checks/check.sh) and [sequence checks](../toolchain/learn/training/sequence_checks/claims-check.sh) | Installation `s` matched 28 state runs. A complete driver with the record reader reproduced the plain proof under six flag choices with and without a tie panel. The independent reader rejected all six changes to the reported statistics or winner. Both proof scopes refused the untrained exception at 77. |
| Learn two tests in `tests/learn/function.rs` and one each in `generalize.rs`, `semantic_state.rs` and `counts.rs` | [Sequence proofs](../toolchain/learn/training/sequence_checks/claims-check.sh), [count checks](../toolchain/learn/training/sequence_checks/counts-check.sh) and [joint synthesis](../toolchain/learn/training/state_checks/check.sh) | The two nested proofs and 264 allocation paths replayed and rejected modified counts. The learned raw sum passed static and native replay. One observation was insufficient to publish a joint update. Four observations produced a replayable proof including both writes. |
| Learn `tests/learn/refine_loops.rs` | [Refinement cases](../toolchain/learn/compare_command/refinements.txt) and [checks](../toolchain/learn/compare_command/check.sh) | All 66 comparisons matched. The 21 former tests include a 59-step maximum, the exact 118 ns deadline, a 42-byte I/O ceiling and the one-short refusals. The extra unsigned witness uses bit 63. Units and changed expectations passed. |
| Learn `tests/learn/independent.rs`, `fusion.rs` and the edge count in `counts.rs` | [Sequence proofs](../toolchain/learn/training/sequence_checks/claims-check.sh) and [counts](../toolchain/learn/training/sequence_checks/counts-check.sh) | Both all-input identities and finite proofs for 728 graphs and 356 trees replayed. Changed source, input counts and fusion records were rejected. An extra reservation failed strict comparison. Static and native edge counts clipped at zero. |
| Learn `commands/learn/minimize.rs` and its four submodules, `makoto-learn/src/minimize/big.rs` and its eight submodules | [Command](../toolchain/learn/minimize_command/lmin_command.mkt), [typed worker](../toolchain/learn/minimize_command/main.mkt) and [exact search](../toolchain/learn/big/run.mkt) | The default optimized installation matched 394 cases including the help text, review pins, guide and save errors, memory checks and interruption. The old option parser, search signature, dispatcher arm and library exports are gone. The [native tuner](../toolchain/learn/benchmark_command/lbench_tune.mkt) replaced the last Rust caller of `minimize_pool`. |
| Learn `cases/published.rs`, its test registration in `cases.rs`, two measurements in `refine_search/native.rs` and the binary tree test in `tests/learn/shapes.rs` | [Refinement publication](../toolchain/learn/training/state_checks/refine-check.sh), [measurement tests](../toolchain/learn/refine_command/lref_measure.mkt) and [shape checks](../toolchain/learn/training/shapes-check.sh) | The repaired claim matched a direct comparison, replayed with its policy pin and refused three substitutions. Both timing orders and the maximum batch average passed. Direct fields and the guarded candidate shared ranks and distinguished left and right children on 16 trees. |
| Learn `tests/learn/counts.rs`, `fold_extra.rs` and their registrations | [Raw counts](../toolchain/learn/training/sequence_checks/counts-check.sh) and [linked lists](../toolchain/learn/training/shapes-check.sh) | Both selections replayed. Internal C had two tree traversals. At depth 8,193 the interpreter returned the expected 16,387 bytes. The list distinguished an absent tail from a zero result and passed its native example. |
| Learn six command tests in `refine_search/native.rs`, `synthesis/fit.rs`, `synthesis/superopt.rs` and `synthesis/schedules/guards.rs` | [Transitions](../toolchain/learn/training/state_checks/transitions-check.sh) and [search controls](../toolchain/learn/refine_command/check.sh) | The four observations reproduced the recorded source. Core proved both writebacks. A missing writeback, contradictory results, each reduced resource limit and a missing row failed. The search respected the admission budget, both confidence thresholds and an effectful match input. |
| Learn `tests/learn/refine_search.rs` and its registration | [Refinement search](../toolchain/learn/training/state_checks/refine-check.sh) and [report checks](../toolchain/learn/training/state_checks/state_refine.mkt) | Real native runs checked each implementation’s own answers, a strict timeout repair and fresh mutable transitions. Replay kept the claim separate from timing and refused substituted policy inputs. |
| Learn `tests/learn/refinement.rs`, `refine_policy.rs` and their registrations | [Recorded commands](../toolchain/learn/compare_command/command_check.sh) and [JSON assertions](../toolchain/learn/training/refinement_checks/check.sh) | The complete seed-10 program matched all 161 reference runs, including file contents, status and diagnostics with cache counters normalized. A separate run checked 77 refusals and 60 absent destinations. The [package map](learn-package-tests.md) identifies each recording. |
| Learn two tests in `synthesis/neighbors.rs` | [Neighbour generation](../toolchain/learn/refine_command/lref_neighbors.mkt) and [Core checks](../toolchain/learn/refine_command/check.sh) | The joined exit and both legal reorderings proved equivalent. The same two reorderings failed when a write changed an opaque input. Prefix limits, duplicate suppression and malformed source controls passed. |
| Learn `tests/learn/outputs.rs` and its registration | [Output packages](../toolchain/learn/training/output_checks/check.sh), [report checks](../toolchain/learn/training/output_checks/report_test.mkt) and [Core execution](../toolchain/learn/training/output_checks/core_test.mkt) | The three graph shapes preserved every channel and padding byte. The hidden fold refused width one, matched 40 trees and passed at depth 16,384. Changing one saturation byte broke the preview check. |
| Learn `tests/learn/function.rs`, `generalize.rs` and their registrations | [Native deadline checks](../toolchain/learn/training/sequence_checks/claims-check.sh) and [proof reader](../toolchain/learn/training/sequence_checks/sequence_claims.mkt) | Graph and tree models preserved deadlines above 255. All six function proofs and four symbolic proofs replayed. An edited teacher still fit the training totals but failed on the held-out graph domain. |
| Learn `tests/learn/owned_outputs.rs` and its registration | [Native output checks](../toolchain/learn/training/output_checks/check.sh) and [Core interpreter](../toolchain/learn/training/output_checks/core_test.mkt) | Both variable-size graph outputs preserved vertex order through 4,096 vertices. Postorder traversals passed at depth 8,193. An injected first allocation failure returned an error after one attempt. The width-four record preserved both named fields. |
| Learn two tests in `synthesis/schedules/guards.rs` and the filter test in `synthesis.rs` | [Guard order](../toolchain/learn/refine_command/lref_cases.mkt), [filter tests](../toolchain/learn/refine_command/lref_search.mkt) and [installed command](../toolchain/learn/training/state_checks/check.sh) | All 33 guarded bodies parsed with two reads and a reset before the write. The larger payload had all 18 arms. All 45 family recordings matched. Reversing two selectors preserved the ordinal labels and the original proposal order. A changed ordinal failed the report check. |
| Learn `tests/learn/feature_graphs.rs`, the remaining helpers in `shapes.rs` and both registrations | [Feature checks](../toolchain/learn/training/feature_checks/check.sh), [held-out examples](../toolchain/learn/training/feature_checks/unseen) and [native comparison](../toolchain/learn/training/ltrain_timings.mkt) | The seed-10 driver passed all seven cases, six together and automatic selection separately. Four packages passed native tests and five passed 22 independent examples. Ten invalid requests and four smaller depths were refused without publication. |
| Learn remaining tests in `tests/learn/semantic_state.rs` | [Synthesis and focused search](../toolchain/learn/training/state_checks/check.sh), [timing observer](../toolchain/learn/training/state_checks/state_panels.mkt) and [assumption controls](../toolchain/learn/training/state_checks/assumption-check.sh) | The complete seed-10 driver replaced the incorrect body. Independent selection from the batches agreed. The direct proof report matched byte for byte. A missing family failed before publication and an invert-exit search used only that family. Both winners replayed without the timing files. The audited assumption blocked synthesis and superoptimization before measurement. |
| Learn 22 tests and the shared test helper in `synthesis/schedules.rs` and its submodules | [Schedule recordings](../toolchain/learn/refine_command/schedules.txt), [replay](../toolchain/learn/refine_command/check.sh) and [full-state judge](../toolchain/learn/refine_command/lref_judge.mkt) | The Makoto front end compiled 44,269 proposals on 35 complete and 45 family-filtered inputs. All 33,958 approvals and 10,311 refusals agreed in order. The replay also checked the family names and accepted source bytes, rejected an altered verdict and checked reset order and delayed reads directly. |
| Learn `commands/learn/exact/evaluate.rs`, dispatcher branch, export and single-row parser | [Package evaluation](../toolchain/learn/evaluate_command/leval_command.mkt), [recorded answers](../toolchain/learn/evaluate_command/command_check.sh) and [linked dependency](../toolchain/learn/evaluate_command/linked-check.sh) | All 199 recorded cases passed on the complete seed-10 driver. A linked package passed local verification and reproduced its locked build. Changes to the dependency failed both the teacher and model checks. Training and evaluation share the [typed table reader](../toolchain/learn/evaluate_command/leval_table.mkt). |
| Learn 41 proof tests in `proof/tests.rs`, `proof/schedules.rs` and `proof/lean.rs` | [Proof checks](learn-command-tests.md#running-the-proof-checks), [loops](../toolchain/learn/proof_command/loops-check.sh) and [allocation schedules](../toolchain/learn/proof_command/schedules-check.sh) | The bound claims matched 62 proofs and 176 refusals. Independent checks ran 130 loop calls and 48 allocation calls. They rejected three loop changes, two changed allocation candidates and truncated Core. The report parser checked all three sorted Lean axioms. |
| Learn `--inspect` dispatch, report methods and inspection-only assertions | [Command](../toolchain/learn/learn_command.mkt) and [independent comparison](../toolchain/learn/command-check.sh) | Linked Makoto Kamotsu matched human and JSON output on four saved domains. Invalid files produced `K0603` without a partial report. The installed driver records and resumes through its [minimization helper](../toolchain/learn/minimize_command/check.sh). |
| Learn signed and unsigned ranking test in `equivalence/lean/tests.rs` | [Layout](../toolchain/learn/equivalence/lean_layout.mkt), [measure](../toolchain/learn/equivalence/lean_rank.mkt) and [kernel checks](learn-equivalence-tests.md#lean-values-and-projections) | Ordinary and sanitized builds passed. Lean 4.30.0 accepted three comparisons, rejected a constant measure and the generator refused a two-unit step. |
| Learn four tests in `makoto-learn/src/regression/deep.rs` | [Layer layout and prediction](../toolchain/learn/general/model.mkt), [emission](../toolchain/learn/general/write.mkt) and [tests](learn-library-tests.md#cratesmakoto-learnsrcregressiondeeprs) | Ordinary and sanitized studies passed. Both searches produced identical trials, ranks and weights. Missing or extra weights and unsafe output arithmetic prevent emission. All 360 search reports matched the prior output byte for byte. |
| Learn five tests in `makoto-learn/src/regression.rs` | [Affine and shallow fits](../toolchain/learn/general/network.mkt), [study](../toolchain/learn/general/study.mkt) and [test map](learn-library-tests.md#cratesmakoto-learnsrcregressionrs) | Ordinary and sanitized tests checked every signed and unsigned byte pair, 32-bit boundaries, empty and constant data and two complete fits at four widths. All 360 searches reproduced the independent checksum `4264634229 355291`. |
| Learn three tests in `equivalence/lean/values.rs` and the long-array test in `equivalence/lean/tests.rs` | [Types and literals](../toolchain/learn/equivalence/lean_terms.mkt), [expressions](../toolchain/learn/equivalence/lean_expr.mkt), [projections](../toolchain/learn/equivalence/lean_places.mkt) and [checks](learn-equivalence-tests.md#lean-values-and-projections) | Ordinary and sanitized builds passed. Lean 4.30.0 checked three equalities from real Core and rejected reversed mutable arguments. Literal arrays switch to vectors at 17 cells and balanced appends at 129. |
| Learn four Core contract tests in `equivalence/semantic/contracts.rs` and their last use of the test evaluator in `equivalence/bdd.rs` | [Interface equations](../toolchain/learn/equivalence/contracts.mkt), [symbolic calls](../toolchain/learn/equivalence/contract_calls.mkt), [digest](../toolchain/learn/equivalence/contract_id.mkt) and [tests](learn-equivalence-tests.md#helper-contracts) | The [check](../toolchain/learn/equivalence/contract-check.sh) passed in ordinary and sanitized builds. Both equation orders produced the correct two outputs over every byte. Conditional, circular, incomplete and overflowing equations left calls unresolved. |
| Learn Core `makoto-core/src/equivalence/tests.rs`, its registration and six tests in `equivalence/bdd.rs` | [Decision diagrams](../toolchain/learn/equivalence/bdd.mkt), [checked words](../toolchain/learn/equivalence/word.mkt) and [differential tests](learn-equivalence-tests.md#decision-diagrams-and-checked-arithmetic) | All 15 [checks](../toolchain/learn/equivalence/diagram-check.sh) passed in ordinary and sanitized builds. They include all 65,536 byte pairs for both signs, 256 three-bit truth tables, the 65,536-node limit and the 262,144-application limit. |
| Learn Kamotsu `commands/learn/equivalence/tests.rs` and its registration | [Makoto package](../toolchain/learn/writers/equivalence/src/main.mkt), [input listing](../toolchain/learn/writers/case_text.mkt) and [nine checks](../toolchain/learn/writers/equivalence/check.sh) | The self-hosted frontend and replay tool checked 306 graphs, 356 trees and 612 shared allocation paths. The tests also check row differences, contracts, malformed domains, step counts, and allocation errors. |
| Learn unit test in `equivalence/failures.rs` | [Allocation prefixes and independent stream enumeration](../toolchain/learn/writers/prefixes.mkt) | The seed and sanitized checked compiler reproduced the five retry paths and the 91 paths with 90 queries. All 16,384 pairs of depth-three decision trees agreed with exhaustive streams. The installed command checks [allocation prefixes](../toolchain/learn/compare_command/lcmp_domain.mkt). |
| Learn `makoto-learn/src/tests.rs` and its registration | [General model tests](../toolchain/learn/general/study.mkt), [rank sweep](../toolchain/learn/lookup/stride.mkt), [guard writer](../toolchain/learn/lookup/guard.mkt) and [package checks](../toolchain/learn/general/check.sh) | All 18 Rust cases now run in Makoto. Independent checks enumerate channel divisors, compare 6,434 sorted tables and check both signs of a one-unit network on every pair of bytes. Changing a tree split, comparison or clamp failed the corresponding test. |
| Learn refusal and inferred-name tests in `kamotsu/tests/learn/automatic.rs` | [Package checks](../toolchain/learn/general/package-check.sh), [messages](../toolchain/learn/general/messages.mkt) and [review checks](../toolchain/learn/review/reference-check.sh) | Eight incompatible option pairs and four invalid or unfit tables produced no package. The inferred name cannot overwrite a body. Adding a public function under the previous review pin failed. The remaining two tests moved to the full numeric package check. |
| Learn module `action.rs` and its export | [Action learner](../toolchain/learn/action/action.mkt), [support inference](../toolchain/learn/action/support.mkt) and [tree selection](../toolchain/learn/action/selection.mkt) | The [check](../toolchain/learn/action/check.sh) preserves the four original controls. All 65,792 three-bit and four-bit tree shapes matched independent references. All 1,050,624 predictions matched their labels. |
| Reconciliation `seed_probe.rs` | [Seed interpreter](../formal/native/reconciliation/seed_probe.mkt) and [independent receipt model](../formal/native/reconciliation/seed_words/src/model.mkt) | Checked one million physical receipts and states, all 60,340,253 instruction visits, 17 execution edits and 19 changed report fields. |
| Reconciliation `refill_probe.rs` | [Refill interpreter](../formal/native/reconciliation/refill_probe.mkt) and [trace reader](../formal/native/reconciliation/refill_words/src/trace.mkt) | Replayed 452,322,028 bytes across five input lengths and two scratch patterns. All 25 execution edits, 18 report edits and 11 comparisons passed. |
| Reconciliation `push_probe.rs` | [Column writer interpreter](../formal/native/reconciliation/push_probe.mkt) and [column reader](../formal/native/reconciliation/refill_words/src/push.mkt) | Matched all 59,830,300 live column bytes and 715 visit counters. Checked 160 returns, 80 growth stops, 42 execution edits, 22 report changes, 55 comparisons and 286 visit edits. |
| Stored Core `golden_core.rs` (S2-22) | [Typed program reader and writer](../toolchain/core/program.mkt) and [fixture check](../toolchain/core/check.sh) | Both compilers reproduced all eight 0.1 images and published digests. The host independently hashed the stored bytes. Checked key order, invalid records, variants, integer widths, trailing LF, missing and transposed pins and a changed program. |
| Core 0.2 `serde_02.rs` | [Extended schema](../toolchain/core/execution.mkt), [effect operations](../toolchain/core/effects.mkt), [value tests](../toolchain/core/main.mkt) and [wire checks](../toolchain/core/services-check.sh) | Both compilers matched 255 canonical cases, eight alternate spellings, 143 classifications and 20 refusals. The S1 inventories supply all 52 host, 19 heap and 18 synchronization operations. Both profiles reproduced all eight stored program digests. |
| Checksum audit `emit_lean_defs.rs` | [Definition printer](../formal/lean/audit/Norito/checksum/definitions/main.mkt) | The Lean definitions of ten packages have the digests that the reference reports, and six invalid calls are refused without output |
| S1 `production.rs` | [Generator observer](../formal/lean/audit/S1/observers/production.mkt) | 38 programs and 284 goals equal, six digests, six refusals and 52 host calls. The reference refuses two programs itself, and nine lie outside the observed fragment |
| S1 `loan_counter.rs` | [Trace observer](../formal/lean/audit/S1/observers/runs.mkt) | The traces of the nested and the canonical program have the recorded SHA-256 |
| S1 `validator_bridge.rs` and `validator_join.rs` | [Validator observer](../formal/lean/audit/S1/observers/validator.mkt) and [flow rows](../formal/lean/audit/S1/observers/s1_flow.mkt) | The [validator package test](../formal/native/s1_validator/README.md) compares 3,798 function pairs and the join rows with the Lean model and detects changed edges |
| S1 `cooperative_probe.rs` | [Scheduler observer](../formal/native/cooperative/observer) and [launcher](../formal/lean/audit/S1/cooperative_tasks.sh) | The Makoto interpreter and Lean both give the 9,363 rows of the [December record](../formal/lean/audit/S1/COOPERATIVE-TASKS.md) with its SHA-256. Changed transcripts, counts and proof sources are refused |
| NativeProof `countdown_guard_keys.rs`, `countdown_occurrences.rs` and `countdown_accessor.rs.inc` | [Launcher](../formal/lean/audit/NativeProof/runner/countdown.sh) and [observers](../formal/lean/audit/NativeProof/runner/src) | The production walk over a countdown is compiled from `toolchain/obligations`. `runner/test.sh` passed with both programs from the package compiler |
| NativeProof `context_implication_probe.rs` | [Lifts of the production source](../formal/lean/audit/NativeProof/lowering) | The context implications hold in Lean for the Makoto source, and all six changes of it are refused |
| S1 `raw_observe.rs`, `raw_data.rs` and `data_full.rs` | [Run observer](../formal/native/raw_runs/observe) and [launcher](../formal/native/raw_runs/run.sh) | Lean gives the runs of the Makoto interpreter for the control, data and scalar programs. The records pass from their archives, and a changed observation, report or parent is refused. [Stored digests](../formal/native/raw_runs/generated.txt) name the bytes of every generated and every changed file, and a build of the present generator gives the same ones |
| NativeProof `countdown_projection.rs` and `countdown_emitted.rs` | [Launcher](../formal/lean/audit/NativeProof/lowering.sh) | The compiled readers agree with the lifted production source, and ten and seven changed copies are refused |
| NativeProof `direct_let.rs`, `direct_let_matrices.rs` and `mixed_integer.rs.in` | [Observer](../formal/lean/audit/NativeProof/observer.sh) with the keys `direct_let` and `mixed_integer` | The production matrices of the Makoto checker pass the published comparisons. Eleven and seven changed programs are refused |
| NativeProof `scalar_dag.rs`, `scalar_runtime.rs` and `observer/insert.rs.in` | [Observer](../formal/lean/audit/NativeProof/observer.sh) with the keys `scalar_dag` and `scalar_runtime` | 540 dispatches and 100 valuations agree, and nine changes are refused |
| NativeProof `host_matrix.rs` and its check, `ground_eval` fragments and `Bounds.rs.in` | [Host matrix](../formal/lean/audit/NativeProof/host_matrix.sh), [ground evaluation](../formal/lean/audit/NativeProof/ground_eval) and [bounds route](../formal/lean/audit/NativeProof/scalar_sources) | The packages build with every obligation proved. The complete runs are repeated since their shell checks count on macOS |
| Configuration study `diagnostics.rs` | [Configuration study](../libraries/studies/configuration/README.md) | The stored inputs give the published table. The comparison with a second TOML reader uses recorded answers of Python's standard library, because the output of the Rust reader was never kept |
| NativeProof `observer/mixed_partial_cases.rs.in`, `scoped_visits.rs` and `mixed_visit_limits.rs` | [Observer](../formal/lean/audit/NativeProof/observer.sh) with the keys `mixed_partial_cases`, `scoped_visits` and `mixed_visit_limits` | Ten compound hypothesis runs agree on errors, roots, graphs, ordered slots, cached values and length facts. 66 scoped calls agree, ten whole goals pass production, search and replay, and six compiled changes are detected. Eight goals agree on every attempted depth and on the shared counter: 4,096 visits and depth 128 pass, visit 4,097 and depth 129 are refused. |
| NativeProof `carrier_defaults.rs` | [Launcher](../formal/lean/audit/NativeProof/lowering.sh) with the key `carrier_defaults` and [declaration observer](../formal/lean/audit/NativeProof/production/declarations.mkt) | Lean replays nine defaults of rules 1 and six of rules 2 against the emitted declarations. Nine changes of the meaning and 119 changed shapes are refused. |
| NativeProof `assumption_ledger.rs` | [Launcher](../formal/lean/audit/NativeProof/lowering.sh) with the key `assumption_ledger`, its [compiled run](../formal/lean/audit/NativeProof/runner/ledger.sh) and [ledger cases](../formal/lean/audit/NativeProof/production/ledger_cases.mkt) | Seven packages give their exact ledger entries or refusal, and the 11 host records have no body. 24 unexpected Core texts, ledgers and spellings and three added places are refused. 27 changed implementations of the ledger, the record rules and the gate are detected, and 18 changed Lean rules. |
| NativeProof `runner/writer.rs` | [String writer check](../formal/lean/audit/NativeProof/canonical_strings.sh) with [its observer](../formal/lean/audit/NativeProof/production/canonical_strings.mkt) | All 1,112,064 Unicode scalars, a digest field and a canonical value agree with the independent encoder. An integer above 64 bits and nine changed writers are refused |
| Goal search `emitted.rs` | [Native search check](../formal/search/native.sh) | 517 programs give 1,895 recorded texts. A defect planted in the grouped sum changes the 22 texts of that width and no other. Five changed digits and four changed refusals are noticed |
| NativeProof `mixed_declarations.rs` and `probes/direct_formula.rs.in` | [Declaration check](../formal/lean/audit/NativeProof/mixed_declarations.sh), [formula check](../formal/lean/audit/NativeProof/direct_formula.sh) and [their probes](../formal/lean/audit/NativeProof/production/lower/probes.mkt.in) | 13 declaration tables and limits agree and six changed lowerers are noticed. 42 logical terms agree with their tags, root numbers and graphs, six malformed terms are refused, and four changed lowerers give other graphs |
| S1 `frame_slots.rs.in`, `frame_passes.rs.in` and `frame_events.rs` | [Slot check](../formal/lean/audit/S1/frame_slots.sh), [pass check](../formal/lean/audit/S1/frame_passes.sh) and [event check](../formal/lean/audit/S1/frame_events.sh) on the sources of the Makoto interpreter | 94 slot and 192 ownership cases agree with Lean. A missing holder changes 18 rows, a write in place 54, and a separate copy 189 of the 192. All 2,162 control passes and 20,517 passes of the driver agree, and 39,840 edited rows are refused. Separate copies keep the answers but change 276 rows, and replay rejects them. Eight calls agree on result, count and mutable referent, twelve limits and four refusals hold |
| Goal search `native_claims.rs` | [Native search check](../formal/search/native.sh) with `--controls` and [its checker](../formal/search/compiler_checks) | 208 programs with 461 functions give 23,715 returned calls and 770 faults, and compiled C and interpreter agree on all. Each of the 21 planted defects is found |
| Goal search `goal_claims.rs` and `goal_checks/templates` | [Goal search](../formal/search/goals.sh) with [its observers](../formal/search/observers) and [checker package](../formal/search/goal_checks) | 170 of 183 goals in six target files are accepted, each as in the reference. All 31 planted goal defects are found. Under other file names one of them was missed once in 40 runs. The run over all 303 programs was not repeated, so its published figures are those of the former program |
| S1 `data_static.rs` | [Static record](../formal/lean/audit/S1/data_static.md) and [launcher](../formal/native/raw_runs/run.sh) | 681 of 1,173 functions are accepted and 492 refused, and 5,405 runs agree. 33 altered definitions, five changed validators, three changed observations and four alias cases are refused. In the old form of the report the new observations give the former snapshot digest `8e3777dd…` |
| S1 `data_call.rs`, `data_loan.rs`, `data_slice.rs`, `data_vec.rs` and `data_duty.rs` | [Batch generator](../formal/native/raw_runs/generate) with [its counts](../formal/native/raw_runs/generate/test.sh) and [stored digests](../formal/native/raw_runs/generated.txt) | The Makoto generator reaches the four stored report digests `419af83f…`, `f81cf35a…`, `651a825d…` and `27a345a5…`. Each report has the SHA-256 of every generated file, so all batches and the runs under 20 changed validators equal the former ones byte for byte. The reports for these digests were assembled without running the altered proofs again. On January 2, 2027 complete runs of the present sources, with Lean, leanchecker and all proof controls, set the four report pins. They refused 15 altered proofs of the values family, 16 of loans, 7 of slices and 12 of vectors |
| S1 `data_goal.rs` | [Goals record](../formal/lean/audit/S1/data_goal.md) and [launcher](../formal/native/raw_runs/run.sh) | Lean gives the same 28,491 obligations for 4,976 functions in 941 packages, and the numbers per class are the published ones. 87 altered proofs fail at the planned theorem and 38 changed generators are noticed. No output of the Rust generator was stored, so it was not compared file by file |
| NativeProof `pruned_receipt.rs` | [Observer](../formal/lean/audit/NativeProof/observer.sh) with the key `pruned_receipt` and [selections](../formal/lean/audit/NativeProof/production/lower/selections.mkt.in) | The ordered matrices agree for the cuts `[1]` and `[2,3]`. Six selections and inconsistent roots are refused, and accepted and edited receipts get the expected verdicts |
| NativeProof `sparse_goal.rs` | [Observer](../formal/lean/audit/NativeProof/observer.sh) with the key `sparse_goal` and [goals](../formal/lean/audit/NativeProof/production/lower/goals.mkt.in) | Both sparse matrices, the mixed goals, six product goals and four limits of terms and depth agree with Lean, including the verdicts of the checker. Nine changed lowerers are refused |
| NativeProof `reserve_audit/decision.rs.in` | [Reservation check](../formal/lean/audit/NativeProof/reserve_audit/check.sh) and [its observer](../formal/lean/audit/NativeProof/production/reserve.mkt) | 12,739 reservation decisions agree between Lean, the C helper and the interpreter, and 11,869 more agree at seven element widths. Five changed C helpers and five changed interpreters are refused |
| NativeProof `evidence_decoder.rs` with its five fragments, two `evidence_schema` fragments and `serde_certificate/observe.rs.in` | [Decoder check](../formal/lean/audit/NativeProof/evidence_decoder.sh), [wire check](../formal/lean/audit/NativeProof/evidence_wire.sh) and [reader comparison](../formal/lean/audit/NativeProof/evidence_read.sh) on the production reader and writer | 1,393 inputs agree over 51 selectors. 25 changed checkers are noticed, and 123 inputs pass only a changed checker. 198 encodings equal the independent Lean encoder, and 1,405 accepted and refused controls agree. [The record](../formal/lean/audit/NativeProof/evidence_decoder/README.md) keeps the earlier digests and states which theorems hold now |
| NativeProof `echo_core.rs` | [Echo audit](../formal/lean/audit/NativeProof/echo_core.sh) with `makotoc emit-core` | Lean proves the two traces over TCP. 18 changed Cores and two changed programs are refused |
| NativeProof `runtime_arithmetic.rs` and 13 fragments in `runtime_arithmetic`, `runtime_rvalues`, `runtime_frames` and `runtime_refinement` | [Source reader](../formal/lean/audit/NativeProof/host_call/README.md) for the Makoto interpreter and its [driver calls](../formal/lean/audit/NativeProof/runtime_refinement/cases.sh) | The seven audits of the interpreter pass. Of 109 changed sources, 90 are refused, 17 are lifted to a changed model and two have no effect. 22 calls of the audited checker agree, and seven changed drivers and two changed limits are noticed. A review and not a theorem ties the Lean model to the source text |
| NativeProof `raw_ground.rs` | [Raw evaluation](../formal/lean/audit/NativeProof/raw_ground.sh) with `--cases` and [its observer](../formal/lean/audit/NativeProof/production/ground.mkt) | 109 evaluations and 12 printed expressions agree, and both Lean files are reproduced byte for byte. Eight changed evaluators give another result |
| NativeProof `worklist_ports.rs` and `observer/affine_atom.rs.in` | [Worklist audit](../formal/lean/audit/NativeProof/lowering.sh) with the keys `worklist_table` and `scheduler`, and [atom cases](../formal/lean/audit/NativeProof/runner/atom.sh) | Both run the modules of the Makoto checker. 810 local states and six splits agree with Lean, and three changed copies and six changed sources are refused. 70 rows of the lowerer agree, and five changed constructors are noticed |
| NativeProof `prefix_runtime.rs` | [Observer](../formal/lean/audit/NativeProof/observer.sh) with the keys `prefix_source` and `direct_receipt_controls` | Rendered rows, four prefix exits, scheduling and projection agree, and five altered controls are noticed. A changed sign of the fallback row, a changed column order, and moved or truncated multipliers are refused |
| NativeProof `branch_execution.rs` | [Branch audit](../formal/lean/audit/NativeProof/branch_execution.sh) with the [interpreter observer](../formal/lean/audit/NativeProof/production/execution.mkt) | The one assertion of the guarded fixture is proved for every pair of `i32` arguments from the compiled Core and its native receipt. Swapped operands, the opposite branch and a changed assertion fail the correspondence proof |
| NativeProof `loop_execution.rs` | [Loop audit](../formal/lean/audit/NativeProof/loop_execution.sh) with the same observer | Five released obligations, the assignment on each back-edge and the exit assertion for all `u32` inputs. A changed guard and a changed assertion leave the obligation open, fail the correspondence proof and fail in the interpreter |
| NativeProof `radix_adapter.rs` and `radix_publication.rs` | [Norito radix audit](../formal/lean/audit/NativeProof/norito_radix.sh) and [publication audit](../formal/lean/audit/NativeProof/radix_publication.sh) with the [radix observer](../formal/lean/audit/NativeProof/production/radix.mkt) | The radix declarations of `libraries/norito` hold for arbitrary inputs, and five changed declarations are rejected. Four published declarations hold under every binder valuation, and three changes are rejected |
| NativeProof `pointwise_publication.rs` | [Pointwise audit](../formal/lean/audit/NativeProof/pointwise_publication.sh) and [parallel lanes](../formal/lean/audit/parallel_lanes.sh) with the [equation observer](../formal/lean/audit/NativeProof/production/equations.mkt) | Equations for all inputs in three cases, with six rejected changes. For runtime and fixed shifts with one and two inputs the extractor rejects five changes, and Lean rejects a changed guard and a changed worker |
| NativeProof `core_memory.rs` | [Checker audit](../formal/lean/audit/NativeProof/core_witness.sh) with [its memory observer](../formal/lean/audit/NativeProof/production/core_memory.mkt) | The four reachable functions and the entry of the pinned checker equal the decoded Core, and Lean proves their matrix theorem. Four changed programs are distinguished and a fifth callee is refused by name |
| NativeProof `parsed_assumptions.rs` | [Assumption audit](../formal/lean/audit/NativeProof/parsed_assumptions.sh) with [its observer](../formal/lean/audit/NativeProof/production/assumptions.mkt) | 61 packages give 92 ordered entries and 15 empty ledgers, as Lean reads them from the sources. Ten changed observations are refused and three changed ledgers are distinguished |
| NativeProof `text_contracts.rs` | [Text audit](../formal/lean/audit/NativeProof/text_contracts.sh), [library audit](../formal/lean/audit/NativeProof/linked_library_coverage.sh) and [test of the binder](../formal/lean/audit/NativeProof/linked_text/test.sh) | Lean checks the 206 string obligations of the three packages, all 1,617 of the collections and all 2,031 of the key-value store. Four changed libraries and five changed observations are refused for their stated reasons |
| NativeProof `wide_execution.rs` and `retry_execution.rs` | [Execution observer](../formal/lean/audit/NativeProof/production/execution.mkt) with the [store states](../formal/lean/audit/NativeProof/linked_controls/check.sh) and the [retry check](../formal/lean/audit/NativeProof/retry_execution.sh) | Core matches 15 store operations with 54 refusal states and 23 public operations with 60 refusals. 83 retry and 23 clean calls are equal in compiled C and Core. 24 changed histories, 599 edit projections and 443 table cases are rejected, and a changed Core is refused |
| NativeProof `kvstore_decrease.rs` | [Library audit](../formal/lean/audit/NativeProof/linked_library_coverage.sh) with [its observer](../formal/lean/audit/NativeProof/production/linked_store.mkt) | Lean checks all 2,031 obligations of the linked store. Four changed store sources, five changed C helpers, five changed interpreters and 42 changes of the store, text and collection inputs are refused |
| NativeProof `boolean_traversal.rs` and `intern_cases.rs` | [Observer](../formal/lean/audit/NativeProof/observer.sh) with the key `boolean_traversal` and [launcher](../formal/lean/audit/NativeProof/lowering.sh) with the key `intern_cases` | Lean agrees with the 16 Boolean graphs, and six changed lowerers give others. 334 insertions give 104 new nodes, 170 structural hits and 60 kept numbers, and four changed tables are refused |
| NativeProof `table_cases.rs` | [Table observer](../formal/lean/audit/NativeProof/table_replay/observe.sh) and [store controls](../formal/lean/audit/NativeProof/kvstore_controls.sh) | The 29 traces of the compiled Core agree from the empty table on, with writes, saved values and growth. 443 invalid cases are refused and all 68 omitted instructions are noticed |
| NativeProof `loop_audit/probe.rs.in` | [Mask observer](../formal/lean/audit/NativeProof/production/initialization.mkt.in) with [the loop audit](../formal/lean/audit/NativeProof/loop_initialization.sh) | The toolchain's module, the Lean program and a truth table give the same 162 rows for all pairs of two masks. 41 loop cut rules and 98 items match. Five changed copies of the masks give other rows, and five changed recordings are refused. The branch for the recording of revision `48cecfbf` has not run, because that recording is missing here |
| NativeProof `ground_cases.rs` | [Raw ground rules](../formal/lean/audit/NativeProof/ground_source.sh) with [its observer](../formal/lean/audit/NativeProof/production/ground.mkt) | 97 closed expressions, 9,360 word cases and both contextual selectors agree with Lean. Eight changed texts are refused, and twelve changed evaluators alter or invalidate a result. The changed Lean models of `--big-proofs` have not been run again |
| NativeProof `ground_package.rs` | [Package audit](../formal/lean/audit/NativeProof/ground_package.sh) with [its observer](../formal/lean/audit/NativeProof/production/ground.mkt) | Nine closed claims of the pinned Norito are true in the evaluator and proved by Lean, and their negations are false. Three altered encoding values are refused, and the changed checksum fails at its own line |
| NativeProof `layout_cases.rs` and `layout_cache.rs` | [Layout test](../formal/lean/audit/NativeProof/layout_cases/test.sh) with the [layout observer](../formal/lean/audit/NativeProof/production/layouts.mkt) | The interpreter, checked C and release C agree with Lean on 160 element types, 14 store declarations and both reservations. Ten changed layouts, growth sites and types are noticed inside the run, and three more inputs are refused. The table of named layouts answers 115 requests for 23 types without losing an entry, and five controls are noticed. Its nine control types form a program of their own and no longer extend the store |
| Interpreter `exec/fold/tests.rs` | [Fold cases](../toolchain/interp/cases/folds.txt) of the [interpreter check](../toolchain/interp/check.sh) | All ten tests have a case of the same name. Trees of 64, 2,048 and 262,144 levels give the same result twice. The complete check passed on the merged sources with the next compiler. It takes no times |
| Kamotsu `tests/binary_input.rs` | [Input packages](../toolchain/package-tests/input.sh) and the emitted C of [cgen](../toolchain/cgen/check.sh), part `texts` | 14 commands give the stored status and text: interpreter and native runs on every byte value, read errors, release, verification and the refusals of wrong calls. The ninth Rust test only checked that two others cannot pass without a native compiler |
| Kamotsu `tests/semantic_depth.rs` | [Nested loops](../toolchain/package-tests/semantic-depth.sh) and the cases `depth` of [pairs.txt](../toolchain/learn/compare_command/pairs.txt) | 32 loops with their proof, an increment of zero and a helper that overwrites the counter give the stored numbers and verdicts |
| Kamotsu `tests/toolchain_inventory.rs` | [Archive check](../toolchain/recipe/archive-check.sh) | The source list that names a build has the true SHA-256 of each of its 406 sources, among them `std/` and the pinned Lean inputs, and the program carries 405 files with the same bytes. Eight wrong calls are refused |
| Ukehi `tests/` and the test modules of `countdown`, `ground`, `report` and `symex` | [Obligation check](../toolchain/obligations/check.sh), [native checker](../toolchain/nativeproof/check.sh) and [version comparison](../toolchain/driver/dr_compat_check.sh) | The stored goals and digests of all programs, the decisions on recursion and the refusals agree. One of the 213 tests of the crate counts the memory of a cache that this port does not have. 48 stored files stay in `crates/ukehi/tests/golden`, which the [Lean test](../formal/lean/tests/real/run.sh) reads |
| Native proof tests: 14 files of `native_proof/replay_tests`, `radix_tests.rs`, `frames/encoding/tests.rs` and `frames/transport/audit.rs` | [Checker tests](../toolchain/nativeproof/check.sh) with [172 programs and 110 changed ones](../toolchain/nativeproof/programs/goals.txt) | The checker accepts the evidence of the reference for every goal that the reference proves, and refuses the goals of the changed programs. All 335 tests of the module have a counterpart that passed. `replay_tests.rs`, `semantics.rs` and `audit.rs` stay while other files use them |
| Kamotsu `tests/native_proofs.rs` | The 30 `proof-*` parts of the [package tests](../toolchain/package-tests/check.sh), among them both signed [Norito](../toolchain/package-tests/proof-norito.sh) [releases](../toolchain/package-tests/proof-norito-examples.sh) (`LONG=1`) | The transcripts of the reference are equal, 22 with an earlier and 8 with a later complete `kamotsu`. Of 43 tests one only checked the Rust harness and has no part |
| Kamotsu `tests/services_std.rs`, `services_std/graph_bench.rs` and `services_common/mod.rs` | Eleven `service-*` parts of the [package tests](../toolchain/package-tests/check.sh), among them the [library releases](../toolchain/package-tests/service-release-collections.sh) and the [graph benchmark](../toolchain/package-tests/service-graph-bench.sh) | 23 of 24 tests have a named counterpart, and all eleven parts pass. The transcripts of ten parts are equal to the reference. The reference cannot run the graph benchmark, so its counts and statistics are stated from the Rust test. One test only checked that the benchmark cannot pass without its tools; here a part without its tools ends with status 3 |
| Kamotsu `tests/lean_full_state.rs` | The seven `lean-state-*` parts of the [package tests](../toolchain/package-tests/check.sh), the case `large_state` of [pairs.txt](../toolchain/learn/compare_command/pairs.txt) and the [pinned Lean check](../toolchain/learn/equivalence/check.sh) | The transcripts of the reference are equal and all 80 pairs pass. Lean accepts the full state theorem and rejects it after one changed byte. Of 13 tests one only checked the Rust harness and has no part |
| Front end `invariant_tests.rs` and `language_tests/` | [Cases](../toolchain/front/cases_tests.txt) and [runs](../toolchain/front/runs.txt) of the [front-end check](../toolchain/front/check.sh) | Every test has cases of the same name. All cases give the stored Core digest or message, 29 packages the stored Core digest, and 883 changed packages are accepted and 1,465 refused as recorded. The programs of these tests give the stored results when they run |
| Host studies: 33 files in `host-callers/diagnostics` and `contracts/models.rs` | [Comparison programs](../libraries/studies/host-callers/diagnostics/README.md#comparison-programs) and the scripts beside them, with the [model pins](../libraries/studies/host-callers/contracts/README.md) | All 41 programs of `compare.sh` pass, and 34 of them stop at one changed row or answer. Each driver repeats its comparison against the independent Python models on the exported peer, the client or both. Examples are 204,872 byte cases, 18,036 index cases, 5,999 transfers and 480 BLAKE3 outputs. Every driver stops at an altered input or at an altered expected value. All 182 model pins match, and each of 37 changed functions gets another pin. `schema`, `lookup`, `authority`, `ciphers`, `field_hash`, `formation`, `indices`, `lattice`, `peer_bytes` and `relay` ran on the peer only. With the embedded checker and without Lean, every goal of the modular exports is replayed: 12,559 of `iroha_config`, 22,227 of the client and 26,303 of the peer |
| Host study `fields/blst/extra.rs` | [Field checks](../libraries/studies/host-callers/fields/check.sh) for `blst`, `curve25519_dalek` and `blake2` | Not run yet with the present program |
| 223 test and example files of eleven crates, with 69,006 lines: the package tests, emission tests, front-end, validator, interpreter, syntax and policy tests | [Package tests](../toolchain/package-tests), [command tests](../toolchain/commands/tests), [tool checks](../toolchain/check-tools.sh) and [version comparison](../toolchain/driver/dr_compat_check.sh) | Each of their 1,541 tests has a named counterpart whose expected result was recorded with the reference or stands in the old test. Only the [Windows review test](../toolchain/package-tests/review-windows-release.sh) still needs a passing run. The arm64 macOS distribution passed `service-wording` (8 commands) and `example-ledger` (15 commands). A first attempt at the ledger left 32 obligations without verdicts. An unchanged rerun in a fresh temporary directory passed all 77, the locked rebuild, verification and the false-credit control. The [0.1 reader](../toolchain/package-tests/service-gate-reader.sh) from the published generation 4 macOS archive rejected a 0.2 release at step 1 with `O0603`. Earlier runs reproduced 132 of the 136 recorded service and proof test parts across several builds. 143 of these tests were deleted before that comparison. Their text is in commit `1afe4be28`. 30 more tests only kept the Rust run from skipping its lanes and have no subject left. The version comparison agrees in all 1,063 cases. The [workflow](../.github/workflows/kamotsu-package-tests.yml) runs the Makoto checks |
| Kamotsu package test `kernel_recheck.rs` | [Approved proof run](../toolchain/package-tests/lean-recheck.sh), its [base](../toolchain/package-tests/lean-recheck-base.sh) and the [check of refused evidence](../toolchain/prove/rejected-check.sh) | All three tests have their counterpart, and the expected texts agree. Without the pinned Lean the check ends with status 3 and names it. A base built without caching leaves no receipt. A kernel changed at the approval or after the proof stage has measured Lean is refused for `check`, for the first release and for the later one, its receipt is withdrawn, and the package is unchanged. The release with the approved kernel passes. |
| Kamotsu package test `source_bundles.rs` | [Pinned Norito bundle](../toolchain/package-tests/source-bundle-norito.sh), [pinned generator of `iroha_pasta`](../toolchain/package-tests/pasta-generator.sh) and the same generator at [two earlier revisions](../toolchain/package-tests/source-bundle-pasta.sh) | The Norito bundle from independent Git archives and the generator at `e47c60f9` and `f915d4cc` give the recorded output. The pinned revision `069c193b` passed six generator commands. The two earlier revisions passed ten commands together. The installed tool resolved the catalog pin and replayed both Vesta files offline |
| The last stage on January 2, 2027: 620 source files and two fragments in `crates/`, 15 manifests, the lockfile, `.cargo/config.toml` and `scripts/package-toolchain.py` | The [programs](#snapshot-and-general-toolchain-ports) below, the [packager](../toolchain/package.sh) and the [Learn checks](../toolchain/learn/commands-check.sh) | No script, source or workflow named one of these files when they were removed. A scan of a copy of the tree found no Rust file, no call of `cargo`, `rustc` or `rustup` and no block of Rust text |

Both standalone conformance workspaces, the service manifest template
and their lockfiles were removed.
Run `PATH=/usr/bin:/bin sh toolchain/core/check.sh target/toolchain` for
the [stored Core images and 0.2 values](../toolchain/core/README.md).
Both builds also passed with `SANITIZE=1` in a staged tree without Rust.
Changing the expected effect union length in a disposable copy made the
test executable fail. Neither integration test had dedicated dependencies.
The [front end check](../toolchain/front/check.sh) compares source
lowering with the same stored Core. The
[rule cases](../toolchain/obligations/cases/rules2.cases) compare the
obligations of both rule versions.
The reader checks wire representations. Compilation and semantic checks
still depend on the [full Core model](../toolchain/core).

On ARM64 macOS, a seed build took 119.57 seconds to check the
2,411,945-byte Norito image using a checked append that saved the entire
output prefix. Extending the result with just the new bytes took 0.21
seconds on each of three runs with the same C11 optimization flags.
Both versions reproduced the original bytes and digest.

The [bootstrap job](../.github/workflows/kamotsu-package-tests.yml) runs the
payment and UTF-8 checks, all 12 kernel builds, the BLAKE3 reference in
both compiler modes, the wide division benchmark
and the byte order control. It also runs both service references' unit tests,
the response checks, the full generic corpus, Norito conformance and the
scalar, dense frame, literal and typed benchmarks. It checks the map, public
reader and sweep reports as well. The Norito launchers no longer need the
`cargo_artifact` helper or the `rust_reference.py` adapter. The historical
receipt checks still use the [identity checker](../examples/norito/benchmark/reference/src/main.mkt).
The Windows job uses the checked-in cases,
build options and byte order snapshot. The POSIX job regenerates and
compares them. The library suites require local source packages.

### Library test tools in other languages

Python, C and JavaScript under `libraries/` outside `studies/`, `REVIEW/`
and `kasumi_*`. The count was 95 files at `924fb0a69` and is 28 now.

| Library | Removed | Current implementation | Kept, with the reason |
| --- | --- | --- | --- |
| `prost` | `compare.py`, `std_utf8_drift.py` | [compare.sh](../libraries/prost/conformance/compare.sh), a [Makoto reference](../libraries/prost/conformance/reference) and archived answers of the C++ parser | `pbref.py`, which `kasumi_proto` imports |
| `http1` | `corpus.py`, `fuzz.py`, `harness.py`, `reference.py` | [test.sh](../libraries/http1/conformance/test.sh) and a [Makoto reference](../libraries/http1/conformance/reference) with the calls and answers of the Python one | |
| `conformance/codecs`, `conformance/hashes` | `compare.py` in each | [codecs](../libraries/conformance/codecs/compare.sh) and [hashes](../libraries/conformance/hashes/compare.sh) scripts with the earlier Makoto references | |
| `pbkdf2` | `lengths.py` | [compare.sh](../libraries/pbkdf2/conformance/compare.sh) with archived records of Python's `hashlib` | |
| `rsa` | `compare.py` | [compare.sh](../libraries/rsa/conformance/compare.sh) with archived OpenSSL signatures and the answers of an independent Python verifier, and [cpu.sh](../libraries/rsa/conformance/cpu.sh) for the time | |
| `tokio` | `names_corpus.py`, `tls_matrix.py`, `echo_clients.py` | [run.sh](../libraries/tokio/conformance/run.sh) with [the name reference](../libraries/tokio/conformance/peer/src/names.mkt), archived `inet_pton` answers and the `openssl` and curl clients. One TLS case fails because of the library, see its [notes](../libraries/tokio/NOTES.md) | |
| `uuid` | `compare.py` | [compare.sh](../libraries/uuid/conformance/compare.sh) with a [Makoto reference](../libraries/uuid/conformance/reference) that transcribes the parsers of the crate and of Python's `uuid.UUID`, and a [sampler](../libraries/conformance/sample) for sanitizer runs | |
| `url` | `compare.py` | [compare.sh](../libraries/url/conformance/compare.sh) with a [Makoto reference](../libraries/url/conformance/reference) for the strict profile, the IPv6 parser, the encode sets and the forms | |
| `conformance/itoa`, `conformance/num_bigint` | `check.py` in each | [Edit table](../libraries/conformance/itoa/controls.tsv) for [controls.sh](../libraries/studies/controls.sh) and [check.sh](../libraries/conformance/num_bigint/check.sh) | |
| `h2` | `compare.py`, `engine.py`, `h2ref.py`, `rfc_vectors.py`, `interop/curl_capture.py`, `interop/node_interop.py` | [test.sh](../libraries/h2/conformance/test.sh) with a [Makoto reference](../libraries/h2/conformance/common) and [interop/test.sh](../libraries/h2/conformance/interop/test.sh) for curl and Node | `interop/node_server.js`, because Node's nghttp2 is the peer under test |
| `pem` | `compare.py` | [compare.sh](../libraries/pem/conformance/compare.sh) with a [Makoto reference](../libraries/pem/conformance/reference) and keys that OpenSSL makes for each run | |
| `conformance/driver-proofs` | `verify.py`, `survey.py`, `test_verify.py`, `test_records.py`, `test_readers.py` | [verify.sh](../libraries/conformance/driver-proofs/verify.sh), [survey.sh](../libraries/conformance/driver-proofs/survey.sh), [records.sh](../libraries/conformance/driver-proofs/records.sh), [readers.sh](../libraries/conformance/driver-proofs/readers.sh) and [test.sh](../libraries/conformance/driver-proofs/test.sh) with one [Makoto program](../libraries/conformance/driver-proofs/tool). The prover stays an external command | |
| `toml_v1` | `compare.py`, `corpus.py`, `crate08_model.py`, `crate11_model.py`, `crates.py` | [compare.sh](../libraries/toml_v1/conformance/compare.sh) with archived answers of the Python transcriptions of both crates | |
| `tonic` | `run.py` | [run.sh](../libraries/tonic/conformance/run.sh) with a [Makoto program](../libraries/tonic/conformance/cases) that writes the calls and checks the answers. The notes give the [certificate size](../libraries/tonic/NOTES.md) at which a self-hosted client stops | `server.js`, because Node's `http2` shares no code with Makoto |
| `data_encoding` | `compare.py` | [compare.sh](../libraries/data_encoding/conformance/compare.sh) with a [Makoto reference](../libraries/data_encoding/conformance/reference) that transcribes the decoders of the crate and of Python | |
| `language_tags` | `compare.py` | [compare.sh](../libraries/language_tags/conformance/compare.sh) with a [Makoto reference](../libraries/language_tags/conformance/reference) that has exact `f32` arithmetic | |
| `aes_gcm` | `conformance/{compare,reference,vectors,envelope,check_wipes,stack_scan}.py`, `bench/cpu.py` | [compare.sh](../libraries/aes_gcm/conformance/compare.sh) with a [Makoto reference](../libraries/aes_gcm/conformance/reference) and archived OpenSSL answers, [wipes.sh](../libraries/aes_gcm/conformance/wipes.sh) for the wiped buffers and [cpu.sh](../libraries/aes_gcm/bench/cpu.sh) for the time | |
| `p256` | `bench.py`, `compare.py`, `crate_vectors.py`, `ct_check.py`, `p256_ref.py`, `stack_residue.py` | [compare.sh](../libraries/p256/conformance/compare.sh) with archived answers of OpenSSL, a model and the crate, [bench.sh](../libraries/p256/conformance/bench.sh), and the [machine-code check and stack probe](../libraries/p256/conformance/ct) with archived release C | the stack probe in C, which was inside `stack_residue.py`, because Makoto cannot read memory that it did not write. New release C after a change of `src/p256.mkt` still needs the Rust compiler |
| `ciborium` | `compare.py`, `reference.py` | [compare.sh](../libraries/ciborium/conformance/compare.sh) with a [Makoto reference](../libraries/ciborium/conformance/reference) on an independent [CBOR model](../libraries/ciborium/conformance/model) | |
| `webauthn` | `compare.py`, `reference.py` | [compare.sh](../libraries/webauthn/conformance/compare.sh) with a [Makoto reference](../libraries/webauthn/conformance/reference) for both verifiers, on top of the [CBOR model](../libraries/ciborium/conformance/model) of `ciborium` | |
| `serde_urlencoded` | `compare.py`, `compare_text.py` | [compare.sh](../libraries/serde_urlencoded/conformance/compare.sh) with a [Makoto reference](../libraries/serde_urlencoded/conformance/reference) that also runs the crates' own expectations | |
| `ipaddr` | `compare.py` | [compare.sh](../libraries/ipaddr/conformance/compare.sh) with a [Makoto reference](../libraries/ipaddr/conformance/reference) that transcribes Python's `ipaddress` | |
| `norito_json` | `compare.py`, `corpus.py`, `norito_ref.py`, `norito_ref_db4e1e46.py` | [compare.sh](../libraries/norito_json/conformance/compare.sh) with a [Makoto reference](../libraries/norito_json/conformance/reference) that holds both models and the wrong ones | |
| `chrono` | `compare.py` | [compare.sh](../libraries/chrono/conformance/compare.sh) with a [Makoto reference](../libraries/chrono/conformance/reference) that transcribes chrono, and the expectations of chrono's tests | |
| `websocket` | `client_peer.py`, `server_peer.py`, `wsref.py`, `node_interop.py` | [run.sh](../libraries/websocket/conformance/run.sh) with a [Makoto peer](../libraries/websocket/conformance/peer) that has its own framing, SHA-1 and Base64 | `node_client.mjs`, because the WebSocket client of Node shares no code with Makoto |
| `flate2` | `compare.py` | [compare.sh](../libraries/flate2/conformance/compare.sh) with a [Makoto reference](../libraries/flate2/conformance/reference) that models zlib's deflater and CPython's `gzip` | |
| `reqwest` | `matrix.py` | [run.sh](../libraries/reqwest/conformance/run.sh) with a [Makoto server](../libraries/reqwest/conformance/peer) and the name reference of `tokio`. Two TLS cases can fail because of the library, see its [notes](../libraries/reqwest/NOTES.md) | `node_server.js` and `python_server.py`, because they are HTTP servers that share no code with Makoto |
| `actix_web` | `soak.py`, `memory.py` | [drive.sh](../libraries/actix_web/conformance/drive.sh), [soak.sh](../libraries/actix_web/conformance/soak.sh) and [memory.sh](../libraries/actix_web/conformance/memory.sh) with a [Makoto client](../libraries/actix_web/conformance/peer) | `drive.py`, because `scripts/check-services-frameworks.py` runs it |

### Test tools in the separate library repositories

64 libraries have their own repositories. 56 of them have a prepared
revision on the local branch `feature/makoto-conformance`, and 46 of these
have no Python, Rust, C or JavaScript file left. Together they had 211
such files and have 71 now. None of the branches has been pushed, so
[the source list](../libraries/sources.toml) still names the pinned
revisions. `BIN=TOOLS sh conformance/test.sh` in a clone runs its tests in
both builds. The digest covers the files that the source list covers.

| Library | Pinned | Prepared | Source digest | Files before | Files now |
| --- | --- | --- | --- | --- | --- |
| `aead` | `7457ead623ea` | `95da40775c960cb0cc29ee23d8aed94616d97e98` | `e5e1026a55a16f5280555b60b13294e7339042017d44753e71b4cea7cf1e719e` | 2 | 0 |
| `aes` | `6490b90d040a` | `4ef0e20978e28ea25d140295c9e9ddc65f3c8fe9` | `6115c72ac3abaf82c11c5d0e78c9d113874348c8d6c6daeef224fbbb57450640` | 3 | 0 |
| `argon2` | `aae8e0433e61` | `7a8d167b50e1ace2be5af1cf7204e464266f9d10` | `a09fcdc55e049cc6e156289581f1b8a6a62ff5ac20f3ef28428ab5f456af1c95` | 2 | 0 |
| `arrayvec` | `c0cf41c47af8` | `931b0cde121ef9782f42452007fee9008abc796e` | `00ba55f6aae688dd4bb4b4edc869ae8bcb94d0a028bddf255d2e6fd599d84ca5` | 2 | 0 |
| `bech32` | `c5c98a8bd3be` | `f95d01d25728df29cd248241db50e6a0c67dbb28` | `0b50d2edd69e421b816a74ad26075a93de085922a5aa98763a28a93ae6460bcc` | 2 | 0 |
| `blake2` | `91dae1ceb9eb` | `5a17a5f6df7189d50c161a332b6fa557e338e681` | `cb68f81c2965dc281a9cb72c9566f6b74e29a341b84481261125d841536a6054` | 3 | 0 |
| `blake3` | `9dc253074ee9` | `31d9de2852ad007fc9cf619a76b6f31acf63cc8e` | `98c42fca407f574b02c4e44c2b535759213ce294bf6a575296f665760e92ef11` | 1 | 0 |
| `blst` | `de7eccb78935` | `b06b831c2615c1d4d287ecbdc17a4ea0d1416905` | `139774b7554aa98cb69890e0b036151ad1a2941624b9ef69b8784114ffb3ead6` | 6 | 0 |
| `byteorder` | `52915e391c47` | `133efe40c983bac436ae9935f0d505358ca63e4c` | `42168f2f141135eb6b7039689b95b63189959a9f2d98202c08f38f73590a5e45` | 2 | 0 |
| `bytes` | `038756b7f9a8` | `cc0137fae4d1cede15317296ce8be3fb8b702649` | `b1dd04f6b964127563907aa51ec13254c8475f9e9aa42f0aa84495e301099112` | 2 | 0 |
| `chacha20poly1305` | `99f1495aa771` | `2b18af984b1f2f9aa8a5009d4a5cd7659b4ce4dd` | `ec686721d563e7b27c553ae539d1fbc178df5067fb316662904203c3e440e0d7` | 2 | 0 |
| `crc32fast` | `cc1b6f6d453a` | `a5dbd7287e8077ffcc4ca1c79eb8504f4f8e8060` | `bfea0a36969cd2273ef218cdd1af9f5e7219eeef83bc46a9b2ca7118176f44ba` | 1 | 0 |
| `ctr` | `db770c24ce4b` | `8651ccc1282d97bb6aa95d2867373bb03adecad6` | `588b8ef5ea72cfea9b6532558131f4b7b775d0297cc23492ed3038efc51db008` | 2 | 0 |
| `curve25519_dalek` | `b7944432f5f2` | `cf537b8472eab1ce971fd5513ccb1ea4d1ddf0f3` | `039eedd11da41762ddc827afa83f6ec9f8d525985bcba0aed2c10b41e63f72ae` | 2 | 0 |
| `ed25519_dalek` | `d5cae5b3e84e` | `861707ff0c32599efe190fba4be663d9a2803f1d` | `65c07f647503c3a2df80aeffa2ef568936a0707fdce07da43e73e40c911c11bd` | 3 | 0 |
| `getrandom` | `6cb3e6c941fb` | `387f10caca6b9082051754672703464989871e1f` | `d3745fb4447a4ae8db3e57b3cf49dc9683762a593269da2a9e287f0f1ac0aeac` | 2 | 0 |
| `ghash` | `5b90d65ba819` | `7d3f13c558003867ef6ea1ca16bab7f61a8e31bd` | `b9a6db97e160c195733d94e731baef2edb12826a6ce3b4ce8ca52e2058078203` | 2 | 0 |
| `hkdf` | `972ba59ee693` | `2a56ebe8bc796035d134792dd0e22ac895b1d2ba` | `fb3486fc68266ff8fe58293ab590171c87a02115e95611a44cacf758642d87c6` | 3 | 1 |
| `http` | `59d2e8db5264` | `87fd35fa441b94f28b48eb822ba046921de06adf` | `44cd1b88c458390efbebec9416566704abb2fec6de4fe756d186dfcd04e5f032` | 2 | 0 |
| `httparse` | `89dcbbd1408c` | `d1408e9e09d46a064e14408c6cc1e45b24846ff2` | `76ab8e6114898c9feac5f8d8010fe3675b3b9a5ddff169d53db9ed605ff9594d` | 2 | 0 |
| `iroha` | `62c1fccb4b31` | `9522ce7747e68c6a1b22c7095d9eb1a2042afa68` | `f6886920236b38045f4e7778dad80a880af98dfcb3b8a6710d05d6a2363f30dd` | 11 | 7 |
| `iroha_core` | `49a74f25f541` | `7779dc63a707bf5bac3d72659c7ca58b6518b583` | `86ec94d77c8afe3819c8a8632dbca0579d71f0e791b9dbd9cf5b3fa373b40cb7` | 13 | 12 |
| `iroha_core_zk` | `b139abef8621` | `cb5fabfad1f73174d7ff1355b393a57e7c89ac86` | `aa1179db472351967e6580d92fecdcaa0678f6e04b937a41dc053baebeb124c2` | 8 | 4 |
| `iroha_crypto` | `eef050f550bc` | `747e83b946b320f40166e080ea1b23d25175f0e2` | `812f6557c350303c4673f2068489333e625393ccbb8bf7fde2912f7c7285ebe9` | 1 | 0 |
| `iroha_data_model` | `69569bce2507` | `df5fafe4a0e7e6891ff1f1828c97a7648fdbc6eb` | `a3ed0dbf93eff9cc78bfc3d86142c667af86a4af44ba6f2d001009013ba7dfdf` | 22 | 14 |
| `iroha_model_base` | `4db828e0e35d` | `d2b2f46449eedad5753ed0dad83f5b4c9c29bbea` | `81ac919fe71a62d424a7118c74bd0dc6ae3d537db2b50e0cf80729ae594e2b6f` | 1 | 0 |
| `iroha_observer_store` | `8b35c2796527` | `67652e5dc8776310cebca6746cc76eade3d9635d` | `797bc78fd1f553ae73d1afe4e0c1a75c6b42b7ab13034e2311bf52d85713c461` | 1 | 0 |
| `iroha_p2p` | `9ff0affd9383` | `06aebc3eabe2570f17af4cfaf66d6976bbbe3c7c` | `2b475b36f9f79234f37c105036119534b72c045ba58d0e7b4c33eac4a5e930d6` | 9 | 8 |
| `iroha_pasta` | `069c193bf60f` | `19a8ce149143d8be600319c8f44ddeb805b63fb5` | `75ccbfd772d96292fd74fe012d212510b23d1437d59be51baef37fb2ff8c748c` | 10 | 1 |
| `iroha_plonk` | `d8d66544ff85` | `ae1695165964ebfd2f7fcca391e1f40074177740` | `0e09f9ae396902b813a33a8cb0000e00c2a3418efcc0a33ba85128467d4d5b68` | 24 | 18 |
| `iroha_primitives` | `52962806e3c5` | `f7a914cc890b6ff72c32bb9cf8073fce52313c77` | `e18a76221cfdce66c99b83675cdb9d94d323a261f4412afb391a0f88b4bf2f2a` | 6 | 0 |
| `iroha_sccp` | `95ebfee08f4f` | `a2580ab5df01790834db73d470e2b02808476aa1` | `15dfd254c9cd46019cfe326bfdf870331962813252cd25538d6ef21695d3c2af` | 2 | 0 |
| `iroha_sumeragi` | `dcf26a7b9d23` | `923b70cb61ec91fed1eafea18b888daff7ce3300` | `9d2f240bf3fd201e899bc3cf1f7171a7fee48a538282fbfda6bf57e69f61c8ca` | 6 | 4 |
| `iroha_version` | `5a44f0fe3649` | `bb7f4bb61b991c225acccb676b4c780a23a9d2be` | `17aec757378088042c9043db93cf166ff2ea057730f63dfbb39695e771586f64` | 2 | 0 |
| `itoa` | `f78e1c94e61d` | `d4e0a1fe05fe920c375cdaaca813f31bec26de43` | `5fbfeb397b3f0169d0df8cb9f50f939ffb515031931301c8d3d9d9ccae7d2d27` | 3 | 0 |
| `k256` | `602db58eb082` | `32dea6706beb5da2bd5758507e53dbbbdcb468ba` | `f3af949819e93f30176f33cba1d5f20135aff656c4ce1fb87b3b78f97fc51fcf` | 2 | 0 |
| `kaigi_zk` | `c2aca7665137` | `15bf0470362c307c780db6d87775f0c7eeab7c7d` | `d6fb327ea74c5c1cde113d39ee62bdfd1c95ecff609678bf3ea6f76f3ce1c9d1` | 2 | 0 |
| `memchr` | `edab2a23b079` | `83897229747bd5c8f056a380a2566c94b31488a1` | `12b236075114db05f4bb5755c316f7fc040911c3a077296b9f103737c8ec081e` | 2 | 0 |
| `ml_dsa` | `fc91fa909b72` | `96da2506403471640b7b264da392125ac4f06a23` | `d17b0ff8f95419e6744cf841c218dc88637524db6b12cf5bd345f0e8e47c6564` | 5 | 0 |
| `ml_kem` | `86fe2ef7c1cd` | `e363814599363600a26ae3002d65d6fdba8cff5e` | `edf624321c12e249cb30d954423ae7f5dce43e07f2ff2299b89109d55573b2de` | 2 | 0 |
| `module_lattice` | `f1cbe1b8a09a` | `08ea6fd564f0b9c958b4e4e52959c0a409a9a70c` | `42ae4050e56687f4b051eb62500f0b1b4081b10e6ac435db56d53d12853ed53c` | 2 | 0 |
| `num_bigint` | `bf3a43b3e4be` | `2c431a84eb302c49b0936dfe5e09094d9338e2ee` | `d67bfd568281752b1da0a7c491d2c2ce977b09018b1021516acd979dad1096d7` | 2 | 0 |
| `percent_encoding` | `3627e0279353` | `b1017057dd747aa2adf1516fc3eb8a8285826903` | `b438e9f6aa9e7944c5d2d9f2b0e537715df82aae0648f0d7780fd8c8b8d65988` | 3 | 0 |
| `polyval` | `ee54ce711e57` | `4d2439fa9fd4fc281855e093c79bf23c88212af5` | `76f9e7212147c8b1dbaf8bcb7e7bd1ca373a9bff9d83756e9dd550f9484bcc45` | 2 | 0 |
| `sha1` | `77b747198fd6` | `1a31f6f53f37d85261fcd6e9c4678d451caca2ea` | `b0be5dfd832418c78483fea46edaf3be4b7135b064d9d545092e95380a304fe4` | 3 | 0 |
| `sm2` | `57a6a416e6f2` | `56ef99013bdf156c1bf3400a9c2fbd853732b0ba` | `eeea5e7053028d7cbed3ddf1396f05823d3bf8c9ce84f3c0531cce8b568d1c37` | 2 | 0 |
| `sm3` | `ec0bc2ccfcf5` | `81a1845376ee8752d3fd097c1f7d4e1ca73c7ae5` | `cdac68dd9081eee165d2e3230b8dc96ac1d7cbae2c999102fddab9846e9cdc76` | 2 | 0 |
| `sm4` | `361f6a25b63c` | `e6d6a8b04f1474f2bf44f70ca3ee12666214e672` | `6dcd23148867fd32faafaa68a8f01989b6b531c3f660d27305641e715cb2b5aa` | 2 | 0 |
| `soranet_pq` | `622db0c3afac` | `40f60775232f227212b7564556e1a79dafaa290b` | `908450406e89620ef8f71216418958eec9d95f477e0d921d5b20c3b051825b5b` | 2 | 0 |
| `subtle` | `74d5591c9c66` | `a84d391ebc7da69d6b6c68747e34f7489c3b617e` | `25f446c079dbfc5719ee4e35b95a289cf8e0967a2f54b15915c9c06b2b344fe6` | 2 | 0 |
| `tempfile` | `eaeb9e0a9c17` | `adb976c166cbd0ce7b8f403157e3ec5f1ef1404e` | `15e73c031366608a79b695512a26dc83da17c08fa3e35d971d41f52afe433082` | 2 | 0 |
| `toml` | `7748600f490b` | `f6a93b96501f04a0ab241b505c583fba3cb39288` | `c16b5cb7d9ae3d3ef63c2e0570e8437c811ceb39a98ac56968c5c23b0de84fec` | 2 | 2 |
| `tungstenite` | `2f8378e83fbe` | `3285f86329e6cc1d4cdab89892a5b5b0fc6d616c` | `5f125c9a65329a271209b1ebe28f8e13de7c691680c1545b49bc23b404c33778` | 1 | 0 |
| `unicode_ident` | `16958b9a71ae` | `e76db60355682d6cf32da143963ef4c313e91b12` | `23748b50d403905198bac077433d542818bf9ab544df5911b5d003e5a1f1d097` | 2 | 0 |
| `x25519_dalek` | `ce320e098e18` | `864e35bc1c7ac1255c5610890dfb5cc5fd311d33` | `666fbb406c1a91b1f2833aa256ae12c96ff2554aef27908aaf6f00f2437e3f22` | 2 | 0 |
| `zeroize` | `b6d35250ff01` | `ce3f1819473852d592e2366d4e107a1caaa53ca0` | `eb2b70c5a4ff4e351f3b45f2931337cb7f77176c40013cd355384d7b1837ca34` | 2 | 0 |

The remaining files have these reasons:

- `toml`, `iroha`, `iroha_core`, `iroha_core_zk`, `iroha_data_model`,
  `iroha_p2p`, `iroha_plonk` and `iroha_sumeragi` compare some cases with
  Iroha's or a crate's Rust code. Their expected results have to be recorded
  in one run of that code before the tools can go.
- `iroha_config`, `iroha_config_base`, `iroha_executor_data_model`,
  `iroha_genesis`, `iroha_torii_shared`, `ivm`, `ivm_abi` and
  `ivm_artifact_admission` have no prepared revision for the same reason.
- `hkdf` keeps `lengths.py` for HKDF-SHA3-512, because that module exists only
  in the [port patch](../libraries/patches/hkdf-972ba59e-port.patch).
- `iroha_pasta` keeps `tools/vesta.c`, the source of the WebAssembly generator
  that its manifest pins. No Makoto tool writes WebAssembly.

## Python tools in formal verification

No Python file remains under `formal/`. The Core, ARM64, Arm model, S1 and
Windows audits run Makoto readers from POSIX shell. Lean, `leanchecker`, the
RUP readers, Z3 and the emulators are still separate programs. The
[verification ledger](native-proof-tasks.md#verification-drivers-without-python-on-2026-12-31)
lists the drivers, how each was compared with its Python original, and the
archives that have not been replayed yet. The remaining Python programs are
benchmark drivers under `crates/`, scripts and library studies.

## Repeat the checks

Start at the repository root with a [bootstrapped seed](../toolchain/README.md#start-without-rust),
Clang and Python 3.12. The scalar instruction audit needs ARM64 macOS and
the Xcode command line tools. The [codec](../libraries/conformance/codecs/README.md)
and [hash](../libraries/conformance/hashes/README.md) instructions list the
library sources needed for the last two commands. `EXPORT` is the directory of
[linked client and peer sources](../libraries/studies/host-callers/README.md#reproduce-the-trials).

```sh
py=$(command -v python3.12)
export PATH=/usr/bin:/bin
study=libraries/studies/host-callers/diagnostics
sh "$study/blake3-reference.sh" target/toolchain/makoto-seed > /dev/null
sh "$study/blake3-reference.sh" target/toolchain/makoto-checked > /dev/null
python3 -B crates/makoto-cgen/benchmarks/settlement/run.py
python3 -B examples/norito/conformance/utf8.py
python3 -B examples/norito/conformance/utf8.py --portable
"$py" -IB examples/norito/conformance/compare.py
python3 -IB examples/norito/benchmark/strict_scalar.py --samples 3 --mib 1
python3 -IB examples/norito/benchmark/strict_scalar.py --samples 2 --mib 1 --check
python3 -IB examples/norito/benchmark/compare.py --source-check
python3 -IB examples/norito/benchmark/compare.py --samples 2 --mib 1
python3 -IB examples/norito/benchmark/compare.py --samples 2 --mib 1 --read
python3 -IB examples/norito/benchmark/compare.py --samples 2 --mib 1 --portable
python3 -IB examples/norito/benchmark/compare.py --samples 2 --mib 1 --portable --read
python3 -IB examples/norito/benchmark/literal.py --source-check
python3 -IB examples/norito/benchmark/literal.py --samples 2 --mib 1 --source-crc
python3 -IB examples/norito/benchmark/literal.py --samples 1 --mib 1 --source-crc --check
typed=examples/norito/benchmark/typed.py
python3 -IB "$typed" --source-check
python3 -IB "$typed" --batch --source-check
python3 -IB "$typed" --controls-only --check
python3 -IB "$typed" --samples 2 --mib 1 --source-utf8
python3 -IB "$typed" --batch --samples 2 --mib 1 --source-utf8
sh formal/native/timings/test.sh --seed target/toolchain/makoto-seed
sh formal/native/release/prepared_timings/test.sh --seed target/toolchain/makoto-seed
"$py" -IB examples/norito/benchmark/test_fixed_prevalidated.py
parallel=examples/norito/benchmark/parallel.py
python3 -IB "$parallel" --elements 65535 --samples 2
python3 -IB "$parallel" --pair --mib 1 --samples 2
python3 -IB "$parallel" --runtime-shift --elements 65535 --samples 63
python3 -IB "$parallel" --runtime-shift --pair --elements 65535 --samples 63
python3 -IB examples/norito/conformance/public_frame_reader.py
python3 -IB examples/norito/conformance/public_frame_reader.py --check
sh toolchain/maintainer/kernel-test.sh
sh libraries/studies/host-callers/diagnostics/blake3-reference.sh target/toolchain/makoto-seed > /dev/null
sh libraries/studies/host-callers/diagnostics/compare.sh signature "$EXPORT/iroha"
sh formal/native/windows/byte_order.sh
bench=crates/makoto-cgen/benchmarks/wide_division.py
python3 -B "$bench" --check
work=$(mktemp -d)
python3 -B "$bench" > "$work/division.json"
python3 -B "$bench" --report "$work/division.json" --seed target/toolchain/makoto-seed
sh scripts/services-json/test.sh
sh scripts/check-services-json.sh
sh scripts/check-services-json-receipt.sh --niue-payments ../niue-payments
sh libraries/conformance/codecs/compare.sh
sh libraries/conformance/hashes/compare.sh
```

The first pass used macOS ARM64, a compiler built from the checked C11 seed
snapshot and a separate directory containing only the inputs for these tests.
Negative controls rejected a changed validator, a shortened build list,
incorrect CRC values and changed reference data. The exhaustive UTF-8 runs
exercise the C kernels directly. A smaller set exercised the Makoto validator
with contracts. Windows execution, the full `--source` differential, legacy
compiler dispatch, signed releases and proof qualification remain separate.

The next two replacements ran together without Git history, Rust files or
Rust tools. The division driver uses the seed's `u128` operators as the
third kernel. Both historical C fixtures retain their original digests.
The launcher checks the current fixture against the [division helpers](../toolchain/cgen/fragments.c)
that supply the Makoto emitter. A changed remainder and a missing table
both stopped the benchmark. The [table check](../toolchain/cgen/table.sh)
also matched the generated Makoto module against its inputs. On arm64
macOS the sanitizer run passed all 5,652,480 pairs, and the report
replayed all seven input distributions against the rebuilt seed.
A synthetic historical report rendered byte for byte as before. Changed
answers, sums, fixture bytes, ABI layout, compiler identity and 14 malformed
reports were rejected. The byte order test ran on macOS ARM64 and x86-64
under Rosetta. Both Windows COFF objects contained the intended instruction.
Native Windows execution remains with CI.

The Rust-free Kamotsu built both the [ARM64 division audit](../formal/native/wide_division_arm/check.sh)
and the [Mach-O reader](../formal/native/image/src/main.mkt). They replayed
6,808 and 5,677 obligations respectively. Both linked helper images matched
their pinned instruction hashes. The audit rejected eight changes per image
and Lean rejected six changed proof inputs. Lean 4.30.0 and `leanchecker`
checked 21 dependencies for the arithmetic model, 10 for the ARM model
and 24 for the lifted checks, matching the earlier Python run. The
[recorded image tests](../formal/native/wide_division_arm/test.sh) also
passed with the same Makoto driver.

The [service comparisons](services-niue-receipts.md) ran on macOS ARM64 in a
standalone directory with the verified seed, Python 3.12 and a pinned receipt
fixture. Both reports matched the checkout runs byte for byte. The models
use the standard library independently of the client. Their full outputs
matched independent expectations in optimized and ASan/UBSan builds.
The generic report retained the historical difference digest
`dd8db3ff0b93f4edc61bc6deae8437a3e83ca7b01a5f25f2a9cb170115eaca37`.
`--require-parity` still failed on 146 documents. The typed test also accepts
`--fixture FILE` instead of a local Git repository. These checks did not rerun
the optional checked package or the earlier proof qualification.

The [Norito comparison](../examples/norito/README.md#frame-and-literal-conformance)
ran with the pinned packages in a standalone tree, then with the local
`libraries/norito` checkout. The original Iroha `89227f74` harness supplied
the inputs. Labels absent from it came from the old reference. The regenerated
program for the historical backends matched all 128,739 archived bytes,
SHA-256 `fb24a8e6a1c367116de4d9cb3deef0c74be0c2ccf691f0bb3ab8e644b8c968a9`.
The launcher also checks the 23,138-byte vector stream and 20,408-byte
expected reply. The seed and sanitizer runs matched. Changed vectors,
program text, payloads, missing or additional lines and false declarations
of success failed the checks. The reader accepted all 18 repaired frames and
refused 6,332 truncated inputs. The earlier 2,920-obligation release and
public ABI measurements remain separate.

The [strict scalar comparison](../examples/norito/benchmark/README.md#scalar-checksum)
ran on macOS ARM64 with Apple Clang 21 and both LLVM vectorizers disabled.
The portable kernel and slicing-by-16 reference contained 362 and 205
scalar instructions respectively, with no external dependencies. Both
matched the bitwise standard library on all input offsets and lengths.
The driver ran eleven alternating 32 MiB pairs at each size. Both checksums
and the two-clock reporting tests passed. The bootstrap CI commands also
passed in isolation, including ASan and UBSan. Unbound hooks, a changed
checksum, external clock symbols and eight invalid argument lists failed.

The [dense frame checks](../examples/norito/benchmark/README.md#self-hosted-dense-frame-comparisons)
ran against both the unmodified pinned source and the timed kernel bindings.
At 64 and 4,096 bytes the one-MiB sums were 2,088,960 and 32,640 for
writes and 2,056,960 and 31,384 for reads. Both automatic and portable
runs matched. The automatic writer and portable reader also passed with
ASan and UBSan. The timed automatic build shares the backend CRC primitive
between clients. Independent table checks run before timing.

The [literal benchmark](../examples/norito/benchmark/literal.md) reproduced
the independently computed 133,728 bytes, SHA-256
`1bfcb7e36f34456e6c7e5b19ab74eaa6015e14ae4d6e7dfb0b57f545f041ab4a`.
Both checksum modes matched the expected sample totals at one and two
MiB, including the one-MiB ASan and UBSan runs. The original package
specifications ran on the 32 short inputs. To stay within the seed's
recursion limit, the full 64-input public API run grouped the CRC and ASCII
specification steps in a temporary copy. It retained the package's executable
functions and runtime checks. The timed functions bind the kernels explicitly.
Changed corpus bytes, a modified specification, an incorrect CRC selection
and five invalid command lines failed. The three benchmark launchers ran
without Rust files, Git history or Rust tools. These runtime checks do
not qualify the compiler's release or proof paths.

The [Receipt](../examples/norito/benchmark/typed_batch.md) and
[String](../examples/norito/benchmark/typed.md) launchers passed in a tree
without Rust, Cargo or Git history. The source checks ran the package and
client tests. Three changed error postconditions trapped. The timed copies
bind the copy, backpatch, CRC and UTF-8 kernels explicitly. Both clients
also passed with `--source-utf8 --samples 1 --mib 1 --check` for ASan and
UBSan. The independent reference matched 112 frames including boundary
inputs and wrapping counters. Its 1,114,430-byte comparison stream had
SHA-256 `2b8bc7a1705d047490305b9b2072c4d48b0bdb1baa2547e73ab18c8065fc65f2`.

The [timing checker](../formal/native/timings/src/main.mkt) accepted 18 short
and 26 standard cases with the new reference and replayed both historical
logs with their original fields. The new driver matched the archived
checksums at all 44 sizes and scripts with the original Makoto adapter
object and a rebuild from its generated C. Only the SDK and deployment
target fields differed between those objects (27.2 and 27.3).

The [parallel map](../examples/norito/benchmark/parallel.py) passed at
lengths 1, 16,383, 16,384, 16,385, 65,535, 65,536 and 131,072, including
sanitized runs. The seed calls the existing dispatcher explicitly on macOS.
The compiler's automatic scheduling and proof checks still require a matching
`--makotoc PATH`. Neither these runs nor the typed runtime checks qualify
a new release.

The [public frame reader](../examples/norito/README.md#public-frame-reader)
matched the original Iroha observations, SHA-256
`9d413a93d1802b25e1954d7add1fd8ccae18245b3f431fd20d010fb58a683da7`,
after restoring the original column labels. The pinned source run binds
a separate CRC for payloads over 255 bytes. Darwin ARM64 images
`dcc087ec` and `25b4ccf4` ran unchanged, each with optimized and sanitized
drivers. The 684 comparable cases included 436 structurally valid frames
and 248 rejections. All 60 ABI-only requests failed as expected. Changed
slice guards, observations, image, Core, entry count, types and signature
failed the controls.

The [public writer](../examples/norito/README.md#public-string-writer)
reproduced all 321,855 archived bytes on the same two images, SHA-256
`be446dc149de46366ed4124d06971e5be5a69fcb134fcaedd41b8239d3f84db8`.
Optimized and sanitized callers passed. The [prepared timings](../examples/norito/benchmark/typed.md#replaying-the-libraries-and-checking-the-measurements)
covered both storage placements on the public image and the fixed-schema
image `89fda356`. Both routes agreed on 672 successes, 2,364 refusals and
three invalid preparations. Each route also passed a 26-case sanitizer
run. The verifier checked 910 one-call and 1,430 three-call pairs from
each of the historical and self-hosted reports against the archived
proof. All 33 negative controls passed. The 702 individually allocated
samples were compared separately. Timing values are specific to each run.
An isolated tree with no Rust files, Cargo manifests or Git history ran
both public ABI checks, both timing routes and the measurement verifier
against the original images, Core and proof archive. A fresh build and
proof qualification remain separate.

### Learn integer search

The [example builder](../toolchain/learn/build.sh) compiles Makoto with the
self-hosted seed and a C11 compiler. The [bootstrap job](../.github/workflows/kamotsu-package-tests.yml)
runs the short check, including invalid arguments, all five default objectives
and an exact comparison with the current integer archive. For the offline
comparison of both strategies, run the following from the repository root.

```sh
export PATH=/usr/bin:/bin
export MAKOTO_SEED="$PWD/target/toolchain/makoto-seed"
sh toolchain/learn/check.sh "$MAKOTO_SEED"
bash examples/learn-minimize/scaling/regions/reproduce.sh --solver-only
```

The [regional comparison](../examples/learn-minimize/scaling/regions/README.md#reproduce)
also supports live COCO input checks. On macOS ARM64 with Python 3.12,
`numpy==2.5.5` and `coco-experiment==2.8.4`, ten Weierstrass streams gave
721,920 identical proposals at 288 or more movable axes. The
[comparison](../examples/learn-minimize/scaling/check_inputs.mkt) rejects
changed coordinates, early exits, extra calls and malformed cost files.
The two policies intentionally diverge on smaller boxes. The [C shim](../examples/learn-minimize/scaling/coco/solver.c)
supplies foreign callback pointers. The [Makoto adapter](../examples/learn-minimize/scaling/coco/solver.mkt)
owns Q48 conversion, charge checks and target stopping.

The COCO recorder also replayed the 1,320 problems for each policy from
[`regions/coco.csv.gz`](../examples/learn-minimize/scaling/regions/coco.csv.gz).
All 2,640 records matched on calls, initial cost, optimum, best cost, five
gap checkpoints and first-hit calls. The per-problem better and worse
prefix counts matched too. For the integer landscapes, parallel output
matched serial output byte for byte. The two streams reproduced all
4,672 archived prefix comparisons and the same random controls.

The [block tests](learn-minimize.md#checking-block-searches) use the timing
study's 16,384-draw prefix. The [timing index](../examples/learn-minimize/scaling/overhead/index.mkt)
now restricts grouped products to uniform spans below 2⁴⁸ and at most
2,048 axes. Full-width lookups recovered each inserted center, including
a mixed-width point with a final coordinate of `u128::MAX`. The
[block implementation](../toolchain/learn/blocks.mkt)
supplies proposals for [machine-width searches](../toolchain/learn/big/fixed.mkt).
The [fixed-width adapter](../toolchain/learn/big/fixed.mkt) now rejects
invalid dimensions, ragged tables, zero budgets and overflowing box
sizes before invoking the objective. The ten live search checks passed.
Seven command comparisons before and after the guards matched on output,
diagnostics and status. All three test ports used existing build inputs.
The [last 79 fixed-width tests](learn-minimize.md#checking-search-recovery)
now run in Makoto. Fifteen cover sweeps and step widths, thirteen cover
projections and key collisions, and 51 cover recovery decisions. The
[Learn check](../toolchain/learn/check.sh) also reproduced the archived
range table byte for byte. Removing the private Rust test module required
no manifest change. In the callback failure test, summary mode avoids
serializing 74 discarded rows of 640 coordinates. In three paired runs
with the same seed and `-O2`, median user CPU time for `fixed-tests`
fell from 2.55 to 0.11 seconds. Standard output, diagnostics and status
matched. In the former command, `proof/compare.rs` called
`benchmark::tune_state`, the last Rust caller of `minimize_pool`.
The Makoto [pool selector](../toolchain/learn/pool.mkt) supplies the tuner.
The installed command uses the Makoto [tuner](../toolchain/learn/benchmark_command/lbench_tune.mkt)
and independently confirms the screened choices with paired measurements.
The former Rust example used Cargo auto-discovery and had no exclusive build dependencies.
The paired timer now uses the seed's POSIX clock implementation for both
monotonic wall time and thread CPU time. Keep historical timing numbers
separate from these runs.

### Historical optimizer studies

The [path and timing launchers](../examples/learn-minimize/scaling/studies/README.md#historical-path-replay)
select Makoto revisions from Line through Ridge6. The old source-directory
arguments are accepted only for [known file identities](../examples/learn-minimize/scaling/studies/solvers.txt).
The retired drivers were standalone compilations with no Cargo dependencies.
The existing COCO recorder provides objective values. The dynamic loader
binds the Makoto timing function separately in each library.

```sh
export MAKOTO_SEED="$PWD/target/toolchain/makoto-seed"
sh examples/learn-minimize/scaling/studies/history-check.sh
sh examples/learn-minimize/scaling/overhead/test.sh
sh examples/learn-minimize/scaling/timing/check.sh
sh examples/learn-minimize/scaling/results/check.sh
sh examples/learn-minimize/scaling/coco/abi.sh
sh examples/learn-minimize/scaling/trace/test.sh --offline
# The remaining checks need the pinned Python environment and COCO.
sh examples/learn-minimize/scaling/studies/history-check.sh --live
sh examples/learn-minimize/scaling/studies/early-check.sh
sh examples/learn-minimize/scaling/studies/early-check.sh --pre-sweep
sh examples/learn-minimize/scaling/overhead/test.sh --live
sh examples/learn-minimize/scaling/timing/check.sh --live
sh examples/learn-minimize/scaling/coco/test.sh --paired
sh examples/learn-minimize/scaling/coco/test.sh --benchmark
sh examples/learn-minimize/scaling/trace/test.sh
sh examples/learn-minimize/scaling/trace/test.sh --replay
sh examples/learn-minimize/scaling/studies/original-check.sh
sh examples/learn-minimize/scaling/studies/pilot-check.sh --all
```

The live history regression checks every recorded change and one unchanged path
per dimension per study. It does not remeasure the other 41,542 paths.
The archive checks retain the original non-time digests. Timing ratios
depend on the build and host. The 17 reproduction scripts select named Makoto
policies in the checkout. The archive report packages still require
Kamotsu. Their measurements and replays build directly with the seed.
The [integer comparison commands](../examples/learn-minimize/scaling/studies/README.md#integer-proposal-checks)
check 8,691,200 proposals across the ten historical pairs. In separate
live runs 108 full-budget COCO rows reproduced the archived measurements
on the 54 earlier cases that change direction. Both directions of the
comparison matched the first changed coordinate vectors.
An isolated copy with the compressed seed, Makoto modules, launchers,
COCO host and archives passed the offline history checks, both directions
of the early comparisons, Sweep's full input check and cached path replay.
That tree contained no Rust sources or Cargo manifests.

The [paired benchmark](../examples/learn-minimize/scaling/studies/README.md#paired-timings)
compiles the [two slots](../examples/learn-minimize/scaling/overhead/slot.mkt)
independently. The [live comparison](../examples/learn-minimize/scaling/overhead/compare.mkt)
builds all profiles together and compares them to the ordinary solver
at each budget. Retraced and Review use a deterministic key map. The
historical time values and hash placement belong to the original builds.
An isolated checkout built from the compressed seed with no Cargo files
or Rust sources matched the reversed single-unit Bend8 study workload.
It also ran the [target checks](../examples/learn-minimize/scaling/timing/check.sh)
on all 16 adjacent policy pairs with two measured repeats per case.
Each run validates first hits against the study's own replay rows.

The [result writer](../examples/learn-minimize/scaling/results/src/main.mkt),
[case planner](../examples/learn-minimize/scaling/bench/src/main.mkt) and
[worker planner](../examples/learn-minimize/scaling/coco/src/main.mkt)
also build with the seed. The tests match all 720 scaled case keys and
budgets, the six-study schedule digest, and every non-time field for
two live regional pairs on two workers. The `--legacy-previous` path
publishes only the integer callback in the previous library. Its checks
use the host's original grid conversion. Full-budget comparisons cover
the separate Review policy between Retraced and Wide.

The [original comparison](../examples/learn-minimize/scaling/studies/original-check.sh)
matched both sides of 164 trials on all non-time fields across the eleven
adjacent pairs from Line through Continuation. The [pilot checks](../examples/learn-minimize/scaling/studies/pilot-check.sh)
covered all 25 experimental policies. The 552 runs used 551 distinct
archived rows. Reconsider Retry has no separate archive. It shares the
20088 outcome with the broad pilot and has a separate Makoto unit test
for its retry decision. The screen reproduced all 519 rows byte for byte.
The [live trace tests](../examples/learn-minimize/scaling/trace/test.sh)
reject a mismatched predecessor, malformed packets and altered values.
All eight [diagnostic replays](../examples/learn-minimize/scaling/diagnose.sh)
passed, including the 18 original Block losses and the two Review
recoveries. An isolated build with the pinned seed, no Rust sources and
no Cargo files passed both callback tests, the paired and six-solver
smoke runs, screening and cache checks. Historical wall times remain
specific to their original builds.
Neither bridge had an exclusive Cargo dependency.

The [historical studies](../examples/learn-minimize/scaling/studies/README.md)
now identify all 67 retired Rust patches by revision and path. Each patch
matched its bytes in `955093ddf` before removal. For example, view the
regional comparison with
`git show 955093ddf:examples/learn-minimize/scaling/regions/previous.patch`.
The runners use the named Makoto policies, including the [regional baseline](../examples/learn-minimize/scaling/regions/previous.mkt).
All 989 CSV files and all 86 source hashes in the edited pages were
unchanged. With seed-10 the path and isolation tests passed, and all 28
solver names in the identity table resolved. The COCO launcher now selects
the current solver by name without testing for a Rust source directory.
The [paired and six-solver checks](../examples/learn-minimize/scaling/coco/test.sh)
matched all archived non-time fields on both problems with CPython 3.12
and the [pinned dependencies](../examples/learn-minimize/scaling/requirements.txt).

### Extrema and radial probes

The [extrema checks](../toolchain/learn/extrema/check.sh) and
[radial checks](../toolchain/learn/radial/check.sh) run from the seed.
The extrema suite includes the [open study](learn-extrema-open.md)
and its policy comparisons.

```sh
export PATH=/usr/bin:/bin
sh toolchain/learn/extrema/check.sh target/toolchain/makoto-seed
sh toolchain/learn/radial/check.sh target/toolchain/makoto-seed
```

### Arbitrary-precision benchmark

The [launcher](../examples/learn-minimize/scaling/minimize_big.sh) uses the
seed to build the [planner](../crates/makoto-learn/examples/minimize_big/plan.mkt)
and trial worker. Each worker runs one search. The [documented commands](learn-minimize.md#reproduce-these-tables)
and the bootstrap job use the Makoto programs.

```sh
export PATH=/usr/bin:/bin
export MAKOTO_SEED="$PWD/target/toolchain/makoto-seed"
scale=examples/learn-minimize/scaling
sh "$scale/big/check.sh"
sh "$scale/big/report/check.sh"
```

The live check compared the first 12 CSV fields for nine 8-bit quadratic
trials, 20 guide runs at 64 bits and three 1,024-bit searches over pools
of 2,000 rows. The last field records elapsed time. A separate trace
checked all six methods at two widths. An unknown method produced an
error and no CSV. Both the planner and worker tests passed with address
and undefined behavior sanitizers. To repeat the sanitizer checks, run
the following with the same seed.

```sh
(
    set -eu
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    for mode in tests plan-tests
    do
        SANITIZE=1 sh toolchain/learn/big/build.sh "$MAKOTO_SEED" "$work/$mode" "$mode"
        "$work/$mode"
    done
)
```

The offline check covered the published grids of 18,648 trials, 7,104
guide runs and 1,872 pool runs. All 1,776 shared model results agreed.
The [report reader](../examples/learn-minimize/scaling/big/report/src/main.mkt)
now builds from the seed. Run
`sh examples/learn-minimize/scaling/big/report/check.sh` to compare the
published tables for 18,648 trials, 7,104 guides and 1,872 pool runs byte
for byte and exercise seven invalid inputs.

The [fitted-guide summary](../examples/learn-minimize/scaling/fitted.sh)
also builds from the seed with `--summary`. Its [checks](../examples/learn-minimize/scaling/big/fitted_summary/check.sh)
reproduced the 4,554-byte Markdown report for 1,728 archived rows in
both input orders and rejected 13 malformed files, with and without
sanitizers. Live fitting still builds a checked package with Kamotsu.

The [launcher](../examples/learn-minimize/scaling/minimize_big.sh) builds
the [planner](../crates/makoto-learn/examples/minimize_big/plan.mkt) and
trial worker from the same seed. Run the module tests, live comparisons,
trace, summary and refusal checks from the repository root.

```sh
PATH=/usr/bin:/bin sh examples/learn-minimize/scaling/big/check.sh
```

The reader and launcher checks passed in a staging directory containing
only the Makoto sources, scripts and archives, with the pinned seed
supplied through `MAKOTO_SEED`. The worker and planner unit tests also
passed with AddressSanitizer and UndefinedBehaviorSanitizer enabled.

During the port, all 12 non-timing fields matched for these live runs.

| Archive | Cases compared | Rows |
| --- | --- | ---: |
| Trials, random | All widths through 4,096 bits | 5,328 |
| Trials, previous | All widths through 256 bits, plus every family at 16,384 bits in two dimensions for case zero | 3,568 |
| Trials, current | All 8-bit cases, plus quadratic, distance, asymmetric and rotated at 16,384 bits in two dimensions for case two | 892 |
| Guides | All four methods at 64 bits in one and two dimensions for case zero, and at 1,024 bits in three dimensions for case two | 168 |
| Pools | All three methods on the full grid | 1,872 |

The [archive check](../examples/learn-minimize/scaling/big/archive.sh)
also validates grid membership, uniqueness and the 1,776 shared model
results offline. A full live rerun of trials and guides remains outstanding.
Use `JOBS=1 sh examples/learn-minimize/scaling/big/archive.sh --full`
to rerun all three grids. The [benchmark instructions](learn-minimize.md#reproduce-these-tables)
also cover checking an existing CSV. The example had no exclusive build
dependencies. Removing the Learn crate also retired its dependencies on
`num-bigint` and `num-traits`.

The [fresh box entry point](../toolchain/learn/big/boxes.mkt) accepts
the linked objective, bounds, call budget, target and floor. The
[box tests](../toolchain/learn/big/box_tests.mkt) run in
[the existing launcher](../examples/learn-minimize/scaling/big/check.sh).
An [independent objective](../toolchain/learn/big/box_score.mkt) checks
bounds and duplicate points before each measurement. A separate control
rejects a mismatched input prefix and checks that a valid prefix stays
outside the appended rows. The [package worker](../toolchain/learn/minimize_command/main.mkt)
runs the same search through the [session](../toolchain/learn/big/session.mkt).

The [first extrapolation](../toolchain/learn/big/run.mkt) now uses the
requested target when the search has no measured improvement. On the
[signed loss fixture](../toolchain/learn/big/width_tests.mkt), the same
seed and 32-call budget found the same minimum in three calls, down from
four. The [checkpoint check](../examples/learn-minimize/scaling/big/checkpoint-check.sh)
confirmed the three calls in the saved trace for `cost::loss` with
`--at-most` set to `FLOOR`. The solver, box, replay, typed and fixed-width
checks passed.

The [box replay checks](../toolchain/learn/big/replay.mkt) use a second
[objective module](../toolchain/learn/big/replay_score.mkt). They reproduce
the same 150 observations after six different interruptions, reuse valid
rows after changing a bound and reject malformed histories before measuring.
The same suite exercises failed measurements, guide refusals and counts,
and the distinction between a target, a floor and an exhausted box.
Run it with the launcher checks above or [on its own](learn-minimize.md#checking-resumed-box-searches).

The worker now calls the [candidate driver](../toolchain/learn/big/candidates.mkt).
All 1,872 live pool rows again matched the archive in the 12 non-timing
fields. The [replay tests](../toolchain/learn/big/candidate_tests.mkt)
check original indices, ties, interrupted runs, guide accounting, stop
reasons and failed or mismatched measurements. Both suites now check
the target with no floor. The [independent objective](../toolchain/learn/big/replay_score.mkt)
checks bounds and refuses to remeasure a saved point. Duplicate and
out-of-range indices fail before the first pool query. Run both
[history checks](learn-minimize.md#checking-resumed-box-searches) with
`SANITIZE=1`. For checked functions, the [worker](../toolchain/learn/minimize_command/lmin_worker.mkt)
measures the original input at each selected index. The [pool solver](../toolchain/learn/big/pool.mkt)
receives encoded features for ranking.

The [standalone inspector](../examples/learn-minimize/inspect.sh) reads
saved searches without loading a package. The [fixture checks](../examples/learn-minimize/scaling/big/inspect-check.sh)
compare text and JSON, check that the file is unchanged and require a
diagnostic for malformed input. The standalone command accepts the harness's
`--message-format json --package DIR learn --inspect FILE` invocation.
Both sanitizers passed the original 60 refusals and 21 new argument
cases (eight valid and thirteen invalid). The [command trace reader](../toolchain/learn/minimize_command/lmin_trace.mkt)
checks model and input identities before the session resumes a search.
The [Makoto driver](../toolchain/driver/dr_main.mkt) now calls the
[Learn entry point](../toolchain/learn/learn_command.mkt). It accepts
the package reporter, remaining arguments and presence of a review pin.
For `--inspect FILE` it shares the [reader](../toolchain/learn/big/saved_search.mkt)
with the standalone command and refuses review pins. The [adapter checks](../toolchain/learn/command-check.sh)
passed ordinary and sanitized builds with the package reporter. They
matched all 12 rows and the first minimum in both output formats. Numeric
and sequence pools and a box with only excluded measurements matched the
independent reader. Empty, invalid, truncated and missing files, duplicate
coordinates and an out-of-bounds last row all produced `K0603` without a report.
The [build inventory](../toolchain/commands/build.sh) includes the four
inspection modules and `json_order`. The same checks passed with the linked
Makoto Kamotsu as the second argument. That run exercised package dispatch,
both report formats, refusal of a review pin and invalid arguments.
The Rust dispatch branch, inspector, report methods and inspection-only
assertions are gone. The [package tests](../toolchain/learn/minimize_command/check.sh)
cover search, checkpoint and resume.

The [search session](../toolchain/learn/big/session.mkt) distinguishes a
failed initial save from a failed final write. The [checkpoint tests](../examples/learn-minimize/scaling/big/checkpoint-check.sh)
forced a late failure for both box and pool searches. The standalone
caller returned status 1 without a result and left a readable private
checkpoint in each case. The complete Makoto driver and standalone
inspector also returned identical JSON for a new three-row search.
The standalone search built with seed-9 passed the checkpoint suite
again after the permission change. Completed new saves had modes
`0666`, `0640` and `0600` under umasks `000`, `027` and `077`.
A private history stayed private on resume under umask `000`.
The shared driver now runs [the package minimizer](../toolchain/learn/minimize_command/lmin_command.mkt)
with the `learn-minimize` helper. The first seed-10 installation matched
all 389 [recorded cases](../toolchain/learn/minimize_command/check.sh)
in 22 groups including interruption and resume. The updated helper
matched 307 cases in 20 groups with checked Core input.

The suite gained three pool cases and two memory cases. A clean build
of all ten programs with the default `-O2` setting matched all 394 cases
in the same 22 groups. The largest of the four memory measurements was
147 MB against a 600 MB limit. After each of SIGINT, SIGKILL and SIGTERM,
the resumed search reproduced the uninterrupted checkpoint byte for byte.
The tests enforce a 60 CPU-second limit per process. At `-O0`, even the
uninterrupted control exhausted that limit. On identical Core and inputs
the optimized helper completed all 40 calls in 3.19 user CPU seconds
and reproduced both the report and the checkpoint.

The linked driver
also saved two measurements of `calibration::level`, inspected the history,
rechecked the best row and found zero in one new call.
The [prefix check](../toolchain/learn/big/prefix-check.sh)
recomputed every distance independently, checked both sides of the
four-call threshold and refused missing and obsolete histories.
On macOS, a link to the input pool failed with `K0603`. A link to the
history resumed six measurements with one recheck and preserved the
source bytes. Repeating the schema field with the same value failed
with `K0603`. Neither refusal produced a report or a checkpoint.

A guided pool now opens its initial checkpoint before ranking the rows.
The [ordering test](../toolchain/learn/big/model_tests.mkt) first requires
two predictions and the expected proposal. An unwritable destination
must leave both buffers empty. The same test failed on the old order
and passed on the new one. The seed-10 signed-byte search tests,
[checkpoint checks](../examples/learn-minimize/scaling/big/checkpoint-check.sh)
and [guide checks](../examples/learn-minimize/scaling/big/guide-check.sh)
passed. The rebuilt helper also matched 129 recorded cases across guides,
saves, altered histories, pools, changed bounds, lists and values.

The [saved-search module](../toolchain/learn/big/saved.mkt) checks the
current identity, type ranges, pool description and candidate coordinates
before returning prior measurements. Its [tests](../toolchain/learn/big/saved_tests.mkt)
exercise changes of bounds, retained and excluded rows, a failed or
changed best measurement and replay through both solvers. They supply
the current identity and type ranges directly. All ten live search checks
passed with the signed-byte development compiler, including the box and
pool refusals in the [typed checks](../examples/learn-minimize/scaling/big/typed-check.sh).

The [self-hosted search](../examples/learn-minimize/search.sh) runs
eleven linked objectives through the [session](../toolchain/learn/big/session.mkt)
and [recorder](../toolchain/learn/big/recorder.mkt). The [wire fixtures](../toolchain/learn/big/recorder_tests.mkt)
cover empty and partial histories, excluded rows, ties, both pool formats
and a 5,000-bit shift. The [live tests](../examples/learn-minimize/scaling/big/checkpoint-check.sh)
matched 3 + 9 box evaluations and 2 + 2 + 1 candidate evaluations byte
for byte against uninterrupted runs. They also exercised changed bounds,
altered histories, competing first writers, a failed staged write, private
modes and link refusals. Both suites passed with AddressSanitizer and
UndefinedBehaviorSanitizer. An isolated build with the pinned seed, Makoto
sources, shell scripts and the POSIX header passed the live checks. Its
12-call checkpoint matched the checkout's resumed 4 + 8 run byte for byte.
See [reproduction instructions](learn-minimize.md#checking-live-checkpoints).

The [scalar argument reader](../toolchain/learn/big/exact.mkt) handles
boolean inputs, all 11 machine integer types and both arbitrary-precision
types. The [live checks](../examples/learn-minimize/scaling/big/typed-check.sh)
cover `calibration::alignment`, `calibration::level`, `cost::distance`
and `cost::loss`. They exercise type limits, open endpoints, pool indices,
spans, missed targets, resume and altered identities. They passed with
AddressSanitizer and UndefinedBehaviorSanitizer and in a staging directory
without Rust or Cargo files. Resuming `cost::loss` checkpoints from the
self-hosted runner at `eaccafb5` matched its uninterrupted runs byte for
byte for both a 12-call box and a five-row pool.

The [fixed-width adapter](../toolchain/learn/big/fixed.mkt) uses the
[box](../toolchain/learn/minimize.mkt) and [pool](../toolchain/learn/pool.mkt)
solvers for machine types. A guide, save, resume or arbitrary-precision
type selects the exact solver. The [dispatch checks](../examples/learn-minimize/scaling/big/machine-check.sh)
require four calls to reach the `u128` setpoint and three when saving.
They also check adjacent settings at `u128::MAX`, a pinned signed axis,
and two-call searches where the fixed-width and exact solvers choose
different indices in both numeric and encoded pools. Checkpoints from
before the dispatch change matched byte for byte after 2 + 4 calls for
a box, a numeric pool, a guided pool, signed readings and `cost::loss`.

The fixed-width pool skips equal coordinates and keeps the first
neighbor once its distance reaches zero. It still recomputes priority
after every measurement. The [pool tests](../toolchain/learn/pool.mkt)
cover ties, constant columns and predictions outside the pool.
In a separate comparison, all 1,440 proposed indices matched the prior
implementation. The 18 pools each had 80 rows, with widths 1, 2, 7, 15,
32 and 256 and varying numbers of repeated rows.
On the [history test](../examples/learn-minimize/scaling/big/history-check.sh)
pool of 4,096 identical eight-node records, 64 probes produced identical
JSON before and after skipping redundant distances. Median user CPU time
fell from 0.85 s to 0.61 s across five alternating runs per executable
on arm64 macOS with both sanitizers. This measures the repeated-row
case and excludes compilation.

The [layout tool](../toolchain/learn/big/layout.mkt) checks companions,
resolves declarations and generates [Makoto calls](../toolchain/learn/big/shape.mkt)
from the same frozen modules that the seed compiles. The [aggregate checks](../examples/learn-minimize/scaling/big/aggregate-check.sh)
exercise a Copy record (`meter::score`), a shared array (`pixels::opaque`)
and an array passed by value (`codec::decode`). Their checkpoints retain
the original parameter types. The [layout tests](../examples/learn-minimize/scaling/big/layout/check.sh)
reject 12 bad selections and 50 altered inputs. The [compiled tests](../examples/learn-minimize/scaling/big/layout/checks.mkt)
exercise a nested shared record, the 256-coordinate limit and two byte
sequences with identical features but different measured results. The layout,
search and checkpoint tests passed under AddressSanitizer and
UndefinedBehaviorSanitizer. All eleven objectives also ran in isolation
without Rust sources or Cargo files. The [codec check](../toolchain/codec-test.sh)
passed independently on all 65,536 words.
The linked runner still needs public, self-contained modules with
specifications. The seed cannot yet compile shared scalar parameters
or every fixed array element type supported by the package command.

The [byte sequence reader](../toolchain/learn/big/sequence.mkt) ranks
candidates by seven reductions and calls [`samples::energy`](../examples/learn-shapes/src/samples.mkt)
on the original slice. The [sequence checks](../examples/learn-minimize/scaling/big/sequence-check.sh)
matched a resumed 2 + 2 + 1 search to a single run byte for byte. They
cover duplicate rows, changed order, malformed inputs, false minima,
the 16 MiB file limit and the row, length and total byte limits.
The [snapshot reader](../std/file_snapshot.mkt) now initializes its read
buffer in linear time. The [JSON scanner](../std/json_text.mkt) copies
tokens into its existing reservation. This avoids repeating prefix checks
and copies for every byte or token on the seed. Learn compiles these two
sources directly. A development driver carrying them passed 21,775 linked
examples under both sanitizers, but its input differed from the qualified
driver. Keep the [embedded library](../toolchain/tools/standard.mkt) and
its 21,765 checks at the qualified revision until a new release has
independent evidence. Full regeneration differs for 22 modules.

On arm64 macOS with the pinned seed and Apple Clang 21 at `-O2`, one
timed run of `samples::energy --probes 1` with a fresh checkpoint went
from 44.48 s to 0.03 s elapsed after the reader changes. The input was
the [limit fixture](../examples/learn-minimize/scaling/big/sequence-check.sh)
with 64 rows of 4,096 copies of 255. Both Makoto executables produced
identical output and checkpoint bytes. The timing excludes compilation.
On the same platform, preparing the separate 16 MiB whitespace fixture
took 51.80 s with `tr` and 0.43 s with a padded `printf` and 1 MiB
output blocks in one run. The fixture, search output, diagnostics and
checkpoint were byte-identical. This measures test setup only.

The [signed sequence adapter](../toolchain/learn/big/signed.mkt) calls
[`window::drift`](../examples/learn-recursive/src/window.mkt) on a shared
`Vec<i8>`. The [window checks](../examples/learn-minimize/scaling/big/window-check.sh)
cover the ±255 differences, shifted feature bounds, empty and 4,096-entry
rows, a 3 + 5 replay, changed histories and invalid values. The ordinary
launcher uses the pinned seed for the other ten objectives.
The [compiled test](../examples/learn-minimize/scaling/big/layout/checks.mkt)
compares all 65,536 signed endpoint pairs with independent BigInt
subtraction. This passed under AddressSanitizer and UndefinedBehaviorSanitizer.

For the signed example the [build](../toolchain/maintainer/signed-bytes/README.md)
checks the compiler input against `seed.qualification` before applying the
[Makoto changes](../toolchain/maintainer/signed-bytes/compiler.patch) in a
private directory. The build also checks the resulting input digest.
Changes to either input stopped the build before compilation. The
generation comparison from `bootstrap.sh --seed` produced identical C
and executable bytes in the second and third builds.
The [compiler tests](../toolchain/maintainer/signed-bytes/test.sh) passed
with both sanitizers, including 27 rejected programs per compiler, runtime
bounds failures, all four original window examples, two signed extremes
and failed contract controls. The existing signed vector and view checks
also passed. This development build has no package proof or release
qualification. The original compiler and package input hashes still
match their pins.

The [history reader](../toolchain/learn/big/recursive.mkt) accepts a
borrowed root and up to seven tails for [`history::score`](../examples/learn-recursive/src/history.mkt).
The [linker](../toolchain/learn/big/links.mkt) expands this immutable
record into distinct types for each depth. The pinned seed compiles
the scoring expression and companion after expansion. The [link checks](../examples/learn-minimize/scaling/big/layout/links-check.sh)
exercise all five examples, including the four-node score of 19, changed
arithmetic, failed contracts, wrong link types and a ninth node.
The [adapter test](../examples/learn-minimize/scaling/big/layout/checks.mkt)
matched 256 singleton readings and all 65,536 first pairs under both
sanitizers. The [live checks](../examples/learn-minimize/scaling/big/history-check.sh)
cover the twelve original histories, 4,096 eight-node rows, missing and
zero readings, reordered keys, edited checkpoints and a 2 + 4 replay.
This bounded expansion does not qualify general `Box` support for
packages or proofs.

The [graph reader](../toolchain/learn/big/graph.mkt) preserves directed
edges and vertex indices for [`network::influence`](../examples/learn-shapes/src/network.mkt).
The [graph checks](../examples/learn-minimize/scaling/big/graph-check.sh)
compare a 2 + 3 split with one run, change edge order without changing
features, and check parallel edges, loops and all input limits.

The [guide checks](../examples/learn-minimize/scaling/big/guide-check.sh)
exercise three [linked guides](../examples/learn-minimize/guides/estimate.mkt)
on a box, a numeric pool and a sequence pool. Generated pairs require
matching parameter types and borrowing modes. The call graph excludes
guides that reach the objective. The session cross-checks its call
count and rechecks against the objective's counter. Only measurements
can meet a target or enter the history.

The [linked report writer](../toolchain/learn/big/model.mkt) emits all
four model families with [`--json`](learn-minimize.md#linked-search-reports).
The [CLI checks](../examples/learn-minimize/scaling/big/model-check.sh)
compare complete ordered observations for boxes, numeric candidates
and signed sequences. They cover a missed target, guide predictions,
retained and excluded rows and a changed winner that fails its recheck.
The [descent test](../toolchain/learn/big/model_tests.mkt) decodes the
full report, verifies all 24 measurements of twice the input and checks
that bounding the falling side removes the warning. The checks passed
under both sanitizers in a tree without Rust or Cargo files. All eleven
linked objectives kept byte-identical compact summaries and saved and
resumed histories against the build before reporting was added.

The [decimal writer](../toolchain/learn/big/recorder.mkt) converts wide
values a binary word at a time. On 44 signed candidates of up to 2,049
digits, `cost::loss --probes 64 --json` with a fresh checkpoint took
0.15 s of median user CPU time after the change and 1.18 s before it.
These are five alternating runs per executable on arm64 macOS with both
sanitizers, excluding compilation. Report, checkpoint and resume bytes
matched. The [wire tests](../toolchain/learn/big/recorder_tests.mkt) cover
both signs, the 128-bit boundary and internal zeroes.

The [checkpoint writer](../toolchain/learn/big/checkpoint.mkt) pins the
parent directory and checks its output before publication. The pinned
seed lacks directory-relative operations, so the search uses a
[POSIX binding](../toolchain/learn/big/posix.h) for five checkpoint calls.
Only a locked search built with a guide adds four hooks for the local
worker and its per-request arena. The [binder](../toolchain/learn/big/bind.sh)
requires each signature exactly once and checks for a single-threaded
entry point before enabling the worker.
The example's source digest is distinct from Kamotsu's checked
model identity. Its runs cannot qualify a package release.

The [scalar admission check](../toolchain/learn/big/admit.sh) compiles
one locked package stream with the seed and passes the same bytes to
the [Makoto resolver](../toolchain/learn/big/admission.mkt). The
[tests](../examples/learn-minimize/scaling/big/layout/admit-check.sh)
passed 14 positive cases and 40 refusals, including under both sanitizers
in a tree without Rust or Cargo files. They distinguish private functions
from specification models, compare guide arguments, check unreachable
calls across modules and exercise both graph limits. A stale lock and
a newly locked type error elsewhere in the package both fail before
admission. Four more linker refusals cover an indirect guide, a nonempty
entry point and conflicts with the generated names and runner modules.

Literal `for` ranges use the seed's unsigned endpoint parser. A scalar
invocation admits at most 65,536 iterations, counting nested ranges and
repeated calls to the same helper. The tests accept exactly that many
iterations, reject one more and reject a forbidden call even in an empty
range. The [locked search fixture](../examples/learn-minimize/scaling/big/layout/locked-check.sh)
uses a loop in the measured helper and nested loops in the guide.

The [locked library search](learn-minimize.md#evaluating-a-frozen-library)
now runs the admitted scalar subset through the [linker](../toolchain/learn/big/frozen.mkt)
and the checked compiler. The [integration test](../examples/learn-minimize/scaling/big/layout/locked-check.sh)
measured 49 after two guide predictions and one probe, then zero after
one recheck and one new probe. Resumed and uninterrupted checkpoints
matched byte for byte. A helper that violated a postcondition returned
no report and left only the preceding valid row. The 128-bit calibration
search reached zero in four probes, or three with checkpointing enabled.
These reports identify the complete source stream before linking.
The integration test passed under both sanitizers and in an isolated
tree without Rust or Cargo files.

The [guide worker](../toolchain/learn/big/isolated.mkt) lets a locked scalar
search discard a failed prediction, as does the [package worker](../toolchain/learn/minimize_command/lmin_worker.mkt).
A guide division by zero and a failed helper postcondition consumed
two of three predictions. The remaining prediction found the target in
one measured probe. With all predictions unavailable, a resumed pool
matched its uninterrupted checkpoint. A failed initial box prediction
left the measured origin intact. Successful reports and checkpoints
matched the previous runner byte for byte on pools of 16, 256 and 4,096
rows and a box with 1,029 predictions.

With 24 file descriptors available, 150 consecutive failed predictions
still allowed the next prediction to select the measured winner. A
separate two-argument case transferred 5,001-digit integers of both signs
across a failure. Isolation adds overhead for cheap guides. Ranking
`i32` inputs 0 through 4,095 by `abs(x + 4)` with five probes of
`(x - 3)²` took 0.93 s with the worker and 0.42 s with the previous
direct calls. These are median elapsed times from seven alternating runs
per executable on a shared arm64 Mac with the checked compiler and
`-O2`, excluding compilation. Unguided runs start no worker.

```sh
PATH=/usr/bin:/bin sh examples/learn-minimize/scaling/big/layout/admit-check.sh \
    target/toolchain/makoto-seed target/toolchain/makoto-package
PATH=/usr/bin:/bin sh examples/learn-minimize/scaling/big/layout/locked-check.sh \
    target/toolchain/makoto-seed target/toolchain/makoto-package target/toolchain/makoto-checked
```

### Receipt interpreters

After the self-hosted bootstrap, run these tests from the repository root.

```sh
sh formal/native/reconciliation/seed_words/test.sh
sh formal/native/reconciliation/refill_words/test.sh
sh formal/native/reconciliation/capture_rows/test.sh
sh formal/native/reconciliation/measured_code/test.sh
```

The [standalone replay](../formal/native/reconciliation/receipt_test.sh)
passed in a tree without Rust or Cargo files. It uses pinned instruction
bytes, original compressed samples and independent Makoto readers.
The three checked interpreters also passed the full replay and all 84
execution edits under AddressSanitizer and UndefinedBehaviorSanitizer.
Fresh reports differ from the archived bytes only in the interpreter
source hashes. The readers pin each complete file. Cross-version checks
accept only the historical report followed by its matching new replay.
The Mach-O and boundary fixtures passed separately. This run did not
include the original measured executables, the inherited receipt proof
directories or a signed release. The image source is part of the release
call-graph fingerprint. Reproduce an older fingerprint with its own sources.

The [reader build](../formal/native/reconciliation/receipt_build.sh) stages
the checkout's [snapshot reader](../std/file_snapshot.mkt). The older
copy embedded in the package resolver checks every prefix as it allocates
the trace. Across six alternating runs on ARM64 macOS with the same seed
and C11 `-O2` flags, median time to reject a 32 KiB seed trace fell from
32.86 ms to 8.52 ms. Both builds returned status 1, no output and the
same row 195 diagnostic. This measures a truncated trace only.

The checked compiler ran all 1,188 seed reader examples and all 798 image
examples. Its strict example runner cannot compile the three `vector`
examples in [trace.spec.mkt](../formal/native/reconciliation/refill_words/src/trace.spec.mkt)
or the two `release_controls` examples in
[imports.spec.mkt](../formal/native/reconciliation/boundary_bindings/src/imports.spec.mkt).
Direct calls passed those five cases with both compilers. Keep the
original examples for qualification of slice and unit results.

The [capture reader](../formal/native/reconciliation/capture_rows/src/main.mkt)
and [measured-code reader](../formal/native/reconciliation/measured_code/src/main.mkt)
now build from Makoto through the same shell and Python callers. Both
compilers reproduced the 50,036,761-byte independent stream and the
retained report. All 33 changed reports failed. A [separate packer](../formal/native/reconciliation/capture_rows/pack.mkt)
formed all 16 batches from the eight physical columns. The reader
accepted those bytes and rejected a changed kind byte. The measured
code tests rejected 12,928 bit edits and 24 focused changes.
On the same local batch input, checking the column slices directly
and reserving storage up front reduced a `check-chunks` run from
20.61 to 0.67 seconds. The archive reader checks source pins without
copying the sources for a build. Missing, indirect and changed inputs
failed. Recheck a full archive separately with its measured source files.

The last five [reconciliation](../formal/native/reconciliation) observers
in Rust are gone. The [driver](../crates/makoto-cgen/benchmarks/reconciliation/driver)
now makes the calls, allocations, releases, captured rows and refused
reservations that they recorded. Fresh runs observe the Makoto columns.
The instructions of the old Rust caller are checked only in its archived
image. `release_host.sh` compares the archived sources and image with their
recorded digests and rebuilds only the C object.

The three Saniwa examples `norito_native.rs`, `norito_span_evidence.rs` and
`norito_call_graph.rs` are gone. One [Makoto prover](../formal/native/saniwa/linked_proofs)
makes and replays the Lean evidence about the linked Norito image. It
accepted all twelve native bundles (133 objects) and both call graphs (97 and
99 objects) that the Rust programs stored, wrote the padding, span and call
graph bundles again byte for byte, and refused three recorded forgeries and
two exchanged bundles. The callers are `native_evidence.sh`, `concrete.sh` and
`call_graph.sh`.

A second [candidate driver](../toolchain/learn/big/checked_candidates.mkt)
checks every row and measurement against its declared range. Its
[tests](../toolchain/learn/big/checked_candidate_tests.mkt) also cover the
[JSON input reader](../toolchain/learn/big/inputs.mkt). A separate
[trace reader](../toolchain/learn/inspect/main.mkt) prints saved searches.
The command checks use that reader as an independent reference for
inspection. The candidate checks still need to move into the session driver.

## Remaining inventory

No Rust source, template, fragment or Cargo file is left. The starting
inventory was 1,236 source files. A separate check of the 28 tracked tar
and ZIP archives found no Rust or Cargo files in their 13,401 entries.
The [five historical source downloads](../site/README.md#historical-source-downloads)
remain available at the original distribution commit. The following
command checks file names in the working tree and prints nothing.

```sh
git ls-files -co --exclude-standard | grep -E '\.rs($|\.)|(^|/)Cargo\.(toml|lock)$|(^|/)\.cargo/' | while read -r f; do test ! -e "$f" || echo "$f"; done
```

`crates/` still holds Makoto sources, the fixed C and Metal sources of the
emitters, fixtures and recorded answers that the checks read. Programs in
separate library repositories are not part of this inventory.

The count covers files in the checkout and the archives it ships.
The [historical frame audit](../formal/lean/audit/S1/frame_replay.sh)
streams the 29 retired source files from local Git objects. Only the
Lean modules and Python text used by the reader are extracted. No
archived program runs.
The pinned [HTTP](../libraries/patches/http-9049e8e0-proofs.patch)
and [getrandom](../libraries/patches/getrandom-9ad28eac-services.patch)
patches preserve context from external conformance scripts. The
[Ed25519 port patch](../libraries/patches/ed25519_dalek-d5cae5b3-port.patch)
matches source text in external reference files. The checkout’s build
and release checks do not run those external scripts.

Run `sh libraries/studies/host-callers/diagnostics/blake3-reference.sh target/toolchain/makoto-seed`
to verify the unkeyed and two derive-key modes at 16 lengths each.
The [stream study](../libraries/studies/host-callers/diagnostics/blake3.sh)
checks the SHA-256 of the bundled vectors and runs the
[streaming consumer](../libraries/studies/host-callers/diagnostics/blake3_runtime.mkt).
Use `--seed` to regenerate the vectors or `--vectors` to compare a saved file.
With `--steps` the study repeats the comparison in the
[reference interpreter](../libraries/studies/host-callers/diagnostics/blake3_steps.mkt)
and requires every contract check to hold. The proof controls
(`--controls`) still need the Kamotsu prover.

The Learn library, command, examples, benchmarks and integration tests
now run in Makoto. The
[radial](../toolchain/learn/radial), [conic](../toolchain/learn/conic),
[geometry](../toolchain/learn/geometry) and
[extrema](../toolchain/learn/extrema) studies run from the seed.
The [default sampler](../toolchain/learn/geometry/views.mkt) now takes
one to eight outputs per row. Independent binary64 calculations matched
the probe order, 1,549 final weights and projection coefficients for
210 pools covering every combination of 1–16 features and 1–8 outputs.
Both ordinary and sanitized runs matched all 2,293 probes. The
[geometry check](../toolchain/learn/geometry/check.sh) includes the shared
path, covariance ties, signed endpoints and unchanged state on refusal.
The [probe tests](../toolchain/learn/geometry/probe_tests.mkt) independently
reconstruct the requests for a step function and check multi-output,
signed and tied inputs, interrupted sessions and malformed answers.
The [conic study](../toolchain/learn/conic/check.sh) and
[three learners](../toolchain/learn/plane/check.sh) also passed.

The sampler keeps sorted axis positions, rescales earlier labels only
when their range changes and skips interpolation between equal labels.
On ARM64 macOS with the pinned seed and Apple Clang 21 at `-O2`, median
user CPU time for the full geometric study fell from 17.66 to 16.71
seconds across three runs per build. Build with
`sh toolchain/learn/geometry/build.sh target/toolchain/makoto-seed NEW_FILE study`
and time the new executable without arguments. All 81 data rows matched
byte for byte, as did `--feedback`, `--prefixes` and the status-2
diagnostic for `--unknown`.

The Makoto probe tests preserve the teacher's `stop` message, distinguish
it from an inconsistent output width and retry the same pending row.
The [sampler](../toolchain/learn/geometry/views.mkt) supplies the
[observation collector](../toolchain/learn/numeric_command/lnum_measure.mkt)
and [warm starts](../toolchain/learn/warm_command/lwarm_small.mkt).
The [numeric checks](../toolchain/learn/training/numeric-check.sh)
exercise package reports, retries and rejection before publication.

The [shared launcher](../toolchain/learn/plane/learn.sh) checks each
candidate against locked package source, the package tests and companion
examples before publishing it. The [private example checker](../toolchain/maintainer/learner-examples/README.md)
handles scalar arguments with array results and mixed Boolean inputs.
Its controls cover four proposals, a package test and nine refusals.
The [package checks](../toolchain/learn/general/package-check.sh) cover
candidate retry and failed publication. The [digest checks](../toolchain/learn/general/digest-check.sh)
compare row, label and table identities against independent SHA-256
calculations. All 19 existing general reports were unchanged apart from
the new digest fields. The [five calibration pairs](../examples/learn-general/calibration.json)
gave three exact predictions and maximum error one. These execution
checks leave the source proof and release requirements in place.

The [general check](../toolchain/learn/general/check.sh) passed on frozen
sources. The model tests also passed with the checked compiler and address
and undefined behavior sanitizers. They reject malformed rows before the
training split and check intermediate sums before clamping outputs.

Run `sh toolchain/learn/general/check.sh target/toolchain --lookup` for
the [guarded search](learn.md#learn-a-lookup-on-sorted-keys). The seed
and sanitized checked builds passed the lookup tests, including duplicate
indices, malformed tables, changed contracts, a wrong teacher and a failed
package example. A 65,535-key table gave 65,535 direct hits at divisor
5,000. Adding one key was refused. The [probe driver](../toolchain/learn/lookup/panel.mkt)
compares exact indices and membership on at most 32 entries with up to 34
queries. The full general check also fits both functions in
[the example](../examples/learn/README.md) in sequence. The direct channel
division reduced `tone.mkt` from 201 to 122 bytes with identical reports
and diagnostics across all 65,536 inputs.

Run `sh toolchain/learn/general/package-check.sh target/toolchain` to
check fit messages, inferred names and review pins. With `--package-review`,
the [general launcher](../toolchain/learn/plane/learn.sh) checks the source
inventory before and after copying, then rechecks the selected package
before publication. The [independent reference](../toolchain/learn/review/reference-check.sh)
gave four distinct source inventories and one review digest for the
original library, each fitted function alone and both together.
`--expect-review` rejected a changed companion and a new declaration with
`O0915`. A name collision or an unfit table produced one `K0603` diagnostic
in JSON mode. These checks establish neither a proof nor a signature.

The [publication checks](../toolchain/learn/general/publication-check.sh)
exercise the launcher and the Makoto publisher directly. The publisher
resolves the parent, checks the package's protected paths and refuses
existing entries, including dangling links. It repeats the checks before
an exclusive rename from a sibling directory. A directory or link created
after the first check survived unchanged. The same publication function
serves [training](../toolchain/learn/training/ltrain_command.mkt),
[exact fitting](../toolchain/learn/exact_command/lexisting_command.mkt)
and [proof comparison](../toolchain/learn/compare_command/lcmp_command.mkt).

The [training loop](../toolchain/learn/training/ltrain_fit.mkt) calls
[lookup fitting](../toolchain/learn/lookup_command/llook_fit.mkt) and
[numeric selection](../toolchain/learn/numeric_command/lnum_fit.mkt).
Build the [replay tool](../toolchain/learn/writers/compare.mkt)
with `sh toolchain/learn/writers/check.sh --build-replay target/toolchain/makoto-seed NEW_FILE`.
The [lookup replay](../toolchain/learn/lookup/lookup_replay.mkt) admits
canonical Core, checks the reachable code and sealed postconditions and
compares exact indices. The [saved search check](../toolchain/learn/lookup/replay-check.sh)
rejected two valid but different indices on `[9,9,11]`. The graph and tree
reports remained byte-identical, including the allocation paths.

Run `sh toolchain/learn/general/check.sh target/toolchain --lookup MAKOTOC LEARN_REPLAY`
with the [self-hosted front end](../toolchain/front/check.sh) and that replay
tool. The front end was built from a frozen source copy with the snapshot
whose SHA-256 starts with `01acac01da1f467e`. The 34 example queries took
1,840 teacher steps and 1,146 candidate steps. On `[9,10,20,20,40]` the same pair took
183 and 227. The tests compare both sets of indices and counts.
The [package checks](../toolchain/learn/training/lookup-check.sh)
exercise review, publication and native execution.

The [saved function evaluator](../toolchain/learn/evaluate/README.md)
now runs the [walkthrough](../site/makoto-lang.org/makoto-learn/index.html)
through step 5. It resolves each library under a source lock, inserts a
checked call in the selected module and uses [the same typed rows](../toolchain/learn/evaluate/rows.mkt)
for both functions. The [reporter](../toolchain/learn/evaluate/report.mkt)
preserves exact signed differences, absolute errors and totals. Only a
complete comparison may accompany a missed budget. A failed call reports
the item and row and publishes no measurements.

With [`--package-review`](../toolchain/learn/review/README.md) the same
report includes the [source inventory](../toolchain/learn/review/inventory.mkt)
and a candidate [specification review digest](../toolchain/learn/review/subject.mkt)
for each checked local library. The evaluator matches the resolver log
to the original lock before computing these identities. The
[reference check](../toolchain/learn/review/reference-check.sh) compares
23 full reports and 43 refusals against fixture bytes, explicit interface
edges and a separate JSON writer and hash implementation. It covers a
chain, a shared dependency, script ownership, grants, policy changes
and unavailable reviews. The [command check](../toolchain/learn/review/check.sh)
also verifies that an unsupported input publishes no partial results.
The saved sensor's implementation changes the inventory while preserving
the review digest. The evaluation suite passed in a frozen tree without
Rust files or Cargo manifests, using the pinned tools and system C11
compiler. No signature or proof is inferred from these digests.

Saved calls now use a [private checked compiler](../toolchain/learn/evaluate/meter/README.md)
to count reached execution steps and active calls per row. The
[admission check](../toolchain/learn/big/admission.mkt) accepts dynamic
exclusive ranges, decreasing loops and direct integer recursion for
these calls. The unmetered optimizer keeps its literal range budget.
The [meter fixtures](../toolchain/learn/evaluate/meter/check.sh) compare
53 results across 22 functions with the unmodified checked compiler
and check independently derived step counts. They exercise exactly
10,000,000 steps, one step over budget, 2,000 active calls and a
refused 2,001st call. A failed comparison withholds both result streams.
The [failure checks](../toolchain/learn/evaluate/failure-check.sh) cover
typed input values, preconditions, check identifiers and malformed
records. The [optimizer admission](../examples/learn-minimize/scaling/big/layout/admit-check.sh)
and [resume checks](../examples/learn-minimize/scaling/big/layout/locked-check.sh)
still pass with the shared admission code.

The [specification cases](../toolchain/learn/evaluate/meter/specifications/src/limits.spec.mkt)
add 45 calls across 23 functions and 73 independently counted checks.
They exercise a fresh 2,000,000-step budget per clause, one extra
negation, 1,000 nested specification calls and a refused 1,001st call.
The [implementation](../toolchain/learn/evaluate/meter/specifications/src/limits.mkt)
also calls specification functions in assertions and invariants.
Refusals distinguish a false entry precondition, an undecidable one,
division by zero and a failed specification function precondition.

The [decision cases](../toolchain/learn/evaluate/meter/decisions/src/logic.spec.mkt)
add 21 calls across 12 functions, 23 count checks and 18 refusals.
They cover partially known Boolean expressions, later quantifier
bindings, a second recursive call after a depth refusal, exhausted
step budgets and the order of entry and body diagnostics.
The launcher requires version 3 of the private meter.
The seed and checked builds of the meter emitted identical C for
all 57 programs. Results for 56 agreed with the ordinary checked
runner. The [remaining case](../toolchain/learn/evaluate/meter/README.md#coverage)
checks the ordinary failure and the metered value separately.
Both builds passed the count and command checks in a tree without
Rust sources or Cargo manifests, including a run with address and
undefined behavior sanitizers.

The [nested `limits::outer` search](../toolchain/learn/evaluate/meter/README.md#measure-early-exit)
has a witness at the first pair.
For eight rows from 4,096 through 4,103, the ordinary checked runner
enumerated 134,447,244 pairs and the private runner needed eight.
The outputs matched. Across three alternating runs of each precompiled
program on ARM64 macOS with Apple Clang 21 at `-O1`, the median
instruction count from `/usr/bin/time -lp` fell from 823,757,585 to
12,670,539. This measures the generated runners on that early-exit
case and excludes compilation.

The [round trip](../toolchain/learn/evaluate/saved-check.sh) trains and
reopens a table model and a sensor library. It checks two package
identities, the three wide objectives and all 24 independent observations.
The [private constant reader](../toolchain/maintainer/learner-examples/constants.patch)
handles decimal `BigInt` and `BigUint` declarations without changing the
qualified compiler. Four example proposals and ten negative controls
exercise it. Both seed and checked builds passed the
[row](../toolchain/learn/evaluate/rows-check.sh) and
[report](../toolchain/learn/evaluate/report-check.sh) checks, including
sanitized builds, all signed byte pairs, duplicate normalized rows,
256 coordinates and 65,537-digit errors. The shared search layout,
objective admission and locked scalar search checks also passed.

The following timings predate execution metering. On ARM64 macOS with
Apple Clang 21 and prebuilt helpers, compiling the
two calls in parallel reduced median elapsed time for the three sensor
rows from 0.91 to 0.54 seconds over five runs per version. The
[runner](../toolchain/learn/evaluate/runner.mkt) combines adjacent
18-digit groups in pairs and converts results to decimal from 32-bit
words. For `wide::cost` on 65,536 nines plus one, median user CPU time
fell from 5.47 to 0.28 seconds and median maximum resident size fell from
230 to 62 MB across three runs per version with `/usr/bin/time -lp`.
The JSON bytes matched in both comparisons. These timings include
checked compilation of the selected function.

The [photometry scripts](../examples/learn-general/fits.sh) now build
the general digest helper once per batch. On ARM64 macOS with the
same seed and Apple Clang 21, the four-fit benchmark (`--trials 0`)
went from four helper builds to one and [the probe study](../examples/learn-general/probes.sh)
from twelve to one. The benchmark report and both transcripts matched
byte for byte. In one run of each version, user CPU time fell from
20.62 to 19.78 seconds and from 53.77 to 47.43 seconds, respectively.
Wall time rose from 13.88 to 24.63 seconds and from 42.93 to 66.87
seconds. These runs establish less duplicate compilation, with no
demonstrated improvement in elapsed time.

The [joint solver](../toolchain/learn/big/joint.mkt) now uses Makoto
for its random draws. Its old Rust export of `minimize::word` is gone.
The [machine solver](../toolchain/learn/minimize.mkt) and
[block proposals](../toolchain/learn/blocks.mkt) use the random stream in
[history](../toolchain/learn/history.mkt). The arbitrary-precision
[runner](../toolchain/learn/big/run.mkt) uses the same sequence.
The [search tests](../toolchain/learn/big/model_tests.mkt)
matched all 4,096 draws and generator states under both sanitizers,
including the first two and final draws against fixed values.

The [graph and tree checks](../toolchain/learn/hidden-check.sh) passed
all 59 timing cases and 67 new module tests in an isolated tree without
Rust or Cargo files, both normally and with AddressSanitizer and
UndefinedBehaviorSanitizer. Two compiler generations reproduced the
pinned C snapshot and identical executable bytes. The rebuilt seed
also passed the suite. To repeat the sanitizer run, use
`SANITIZE=1 sh toolchain/learn/hidden-check.sh target/toolchain/makoto-seed`.

The sequence, stream and stopping studies cover 49 workloads. The
predicate, full-position and generalization studies add 46. All 154
workloads including the graph and tree studies passed normally and
under both sanitizers. The shared [report check](../toolchain/learn/paired-check.sh)
accepted all six rebuilt sequence reports. For each study it rejected
a missing row, excessive call count, wrong label, missing timing pair,
wrong byte count and altered text prefix. It also rejected a tree
label missing its parentheses. To repeat the six studies from the
repository root, use a [bootstrapped seed](../toolchain/README.md#start-without-rust).

```sh
for study in sequence stream stop predicate function; do
    SANITIZE=1 sh "toolchain/learn/$study/check.sh" target/toolchain/makoto-seed || exit 1
done
SANITIZE=1 sh toolchain/learn/function/generalize-check.sh target/toolchain/makoto-seed
```

The [ordinary graph predictor](../toolchain/learn/hidden_graph/network.mkt)
now clears 192 words for small inputs. In six alternating runs of each
Makoto build on ARM64 macOS at `-O2`, the dense reference for a one-vertex
countdown with zero rows took a median 97 ns per call across 96 batches,
down from 3,495 ns. This comparison leaves the pooled decoder unchanged.

The stream and stopping decoders now [copy verified cycles](../toolchain/learn/stream/rows.mkt)
in blocks of up to 2,048 bytes. A separate sanitizer run checked every
period from 1 to 4,097 bytes, including partial copies. For the capped
65,537-row repeat, median flat prediction fell from 64.38 µs to 6.25 µs
over 96 batches per Makoto build in six alternating runs on ARM64 macOS
at `-O2`. Both builds checked the same teacher bytes before and after timing.

The [full-position fitter](../toolchain/learn/function/rules.mkt) skips the
byte search when two labels disagree at the same row, context and low
position byte. Across 512 fits, both Makoto versions returned identical
results, including 72 symbolic refusals and 130,465 output words.
On ARM64 macOS at `-O2`, median parity table fitting fell from 746.75
to 427.38 µs over 96 batches per version in six alternating runs.

Run `SANITIZE=1 sh toolchain/learn/trees/check.sh target/toolchain/makoto-seed`
for the shallow tree survey. The [pruning control](../toolchain/learn/trees/branches.mkt)
retains the first validation score for duplicate refits. After extending
the shared fitters, all 37 survey tests and 66,027 datasets passed both
normally and under sanitizers.

Run `SANITIZE=1 sh toolchain/learn/boosted/check.sh target/toolchain/makoto-seed`
for the [boosted study](../toolchain/learn/boosted/study.mkt). The shared
[network path](../toolchain/learn/trees/network.mkt) now fits signed and
unsigned byte targets on up to 4,096 rows. The deep search chooses
directions on 1,365 shuffled rows for six inputs and refits the readout
on every training row. The [numeric command](../toolchain/learn/numeric_command/lnum_fit.mkt)
and [structured graphs](../toolchain/learn/structured_command/lstr_graphs.mkt)
have their own adapters. The [general search](../toolchain/learn/general/general_search.mkt)
includes the [boosted models](../toolchain/learn/general/boosted.mkt).

The [threshold sweep](../toolchain/learn/trees/knots.mkt) stops once
no remaining integer threshold can activate another reading. It sums
integer moments exactly and skips multiplications by zero, one and minus
one. On ARM64 macOS at `-O2`, median user CPU time for the complete
boosted study fell from 23.31 to 14.68 seconds across three runs per
Makoto build. All six reports were identical. This measures the study
executable alone, excluding compilation and module tests.

Run `SANITIZE=1 sh toolchain/learn/induction/check.sh target/toolchain/makoto-seed`
for the equal-budget ranking comparison. Each order replays the same
98 interventions over 21 tasks. The [evaluator](../toolchain/learn/induction/program.mkt)
checks integer widths and distinguishes every scalar from a fault.
The [class table](../toolchain/learn/induction/bank.mkt) caches guard
truth sets and arm errors. The search still charges the original work
for skipped comparisons. With these changes and a smaller evaluation
frame for short expressions, median user CPU time for the standalone
study fell from 3.10 to 2.30 seconds across four runs of each Makoto
build on ARM64 macOS at `-O2`. All deterministic columns matched.

The ranking study uses up to three input fields and 64 initial observations.
The [external teacher interface](../toolchain/learn/induction/interventions.mkt)
accepts up to 256 rows in all three orders through `resume_ranked`.
Size and learned orders also accept four fields. The search refuses a
fourth active field before copying the projected rows. The fixed-panel
`resume` entry still accepts at most 64 rows and three fields.
The [ranking checks](learn-ranking.md#reproduction) passed all 195 tests,
the checked guidance fixture and six input or argument refusals with the
seed and with address and undefined behavior sanitizers. All 126 rows
matched on the twelve deterministic columns. A separate replay reconstructed
the candidate count, peak class count and total work for guarded byte
division one round at a time.

The [checked learner](../toolchain/learn/induction/checked.mkt) supports
automatic, exhaustive, boundary, guided, opaque and feedback probing. The
[front end](../toolchain/front) checks the source package before the
learner extracts comparison values from the selected function. The
teacher supplies every new label. The [interval](../toolchain/learn/induction/intervals.mkt)
and [shift](../toolchain/learn/induction/shifted.mkt) guards must agree
with the entire cache. The [refinement pass](../toolchain/learn/induction/refinement.mkt)
keeps duplicate training rows, reuses the original work limit and checks
the final program. Its largest test uses 256 training rows and 131,072
new answers with the only distinguishing row last.

The [comparison sweep](../toolchain/learn/induction/ordered.mkt) stores
up to 32 starting records and spends at most 4,096 attempts. It fixes
earlier equalities while looking for nested comparisons. Training rows
have labels only. Later requests reuse the original trace, including an
empty one. On 32 fixtures, the paired study matched its independent
[two-word reference](../toolchain/learn/induction/feedback.mkt) on the
order of new teacher calls, their labels and the indices of disagreements.

The paired and multi-exception studies now share the mixed-width
exploration stream and neighbor checks. All 64 label-audit rows matched
in ordinary and sanitized runs. A separate default run of
`sh toolchain/learn/induction/multiple-check.sh` passed the report
comparisons, argument refusals and five selected archive sweeps.
This run did not include the full `--archive` selection.

The [induction study](../toolchain/learn/induction/study.mkt) registers all
58 former one-bit tests by name. Forty exercise the checked learner on
pairs of 32-bit or 64-bit words. Eighteen exercise the
[probe](../toolchain/learn/induction/bit_probe.mkt) directly, including
single words, 16-bit fields and a mixed 32-bit and 64-bit pair.

The checked learner and the paired study share the probe. Each field
carries its own width. A fresh sweep record requires exactly one bit.
The probe distinguishes a cached false bit from a label with no bit.
On 32 configurations it matched the [paired reference](../toolchain/learn/induction/bit.mkt)
on the order of fresh records, labels, attempt counts, teacher calls and
disagreements. Two additional checks cover mixed-width budget boundaries
and invalid reply order or record shape.

The induction tests no longer need `makoto-front`. The Makoto driver uses
[wide fitting](../toolchain/learn/wide_command/lwide_fit.mkt) and
[static selection by default](../toolchain/learn/training/ltrain_fit.mkt).
The [induction cases](../toolchain/learn/training/induction-check.sh) check
eight fits, two refusals and 42 additional examples. An explicit request
for native selection on wide inputs must fail before publication.

The [library](learn-library-tests.md), [command](learn-command-tests.md),
[package](learn-package-tests.md) and [equivalence](learn-equivalence-tests.md)
maps name 464 tests, including 58 induction, nine regression, five wide,
15 exact and 23 Core tests retired here. All 87 library tests and all
24 equivalence tests have Makoto counterparts. The maps also cover
all 159 command and 194 package tests. The [earlier test index](learn-earlier-tests.md)
accounts for 340 more. Together the five maps matched all 804 test names
and file paths at `ba7a73b93` exactly once. Each row links to its check,
test inputs or replay instructions. All 239 local targets resolved after
the deletion. The 62 links to individual lines were checked against the
Makoto tests, shell controls and recorded requests. The
[command test runner](learn-command-tests.md#running-the-command-suite)
groups the installed and focused checks into 16 parts.

On 2 January 2027 all 16 parts passed again on a single arm64 macOS
installation unpacked from the Rust-free build. Kamotsu had SHA-256
`918dda564d287305795e924d5c7592b02e652708aff1a23090c2b40c5a7647e4`.
The two runs covered 45 and 32 checks. Their logs matched the order of
all 77 calls to 75 scripts within each part, with no skips. The pinned
Lean kernel accepted the generated comparison and rejected the changed
writeback. The rebuild from the source archive reproduced both the
source and binary archives byte for byte.

On Ubuntu 24.04 arm64 the installed Linux musl package also passed both
`warm` checks, including 30 command cases, and all six `search` checks.
These exercise the host information in native reports and the checksums
of the measured searches. The [BigInt check](../toolchain/learn/exact_command/no_budget_check.sh)
returned status 1 with the recorded `K0603` diagnostic and left no output
package. It took 37.53 CPU seconds and peaked at 683.7 MiB under a
120-second CPU limit and a 1 GiB memory limit.

The [exact command check](../toolchain/learn/exact_command/command_check.sh)
matched all 194 recordings on each system. The first Ubuntu run inherited
a `0002` umask, which gave 67 runs different file modes. The check now
sets the recording host’s `0022` mask in its own process. Reruns from
`0002` on Ubuntu and `0077` on macOS compared the original file modes,
names and bytes, diagnostics and exit codes without changing any recording.

The earlier macOS runs used three installations.
The logs matched all 77 calls to 75 scripts in the order specified for
each part, including the pinned Lean checks. The first column gives the
SHA-256 prefix of each Kamotsu executable.

| Kamotsu | Parts checked | Calls |
| --- | --- | ---: |
| `bfcd7b4e` | models, proofs | 17 |
| `e094bd48` | numeric, graphs, compare, lean, search, warm | 28 |
| `918dda56` | exact, structured, lookup, schedules, minimize, wide, training, sequences | 32 |

Build `918dda56` matched all 81 structured requests and all 394 minimizer
cases. Each search interrupted by SIGINT, SIGKILL or SIGTERM resumed
from its checkpoint and saved the same bytes as the uninterrupted
40-probe run. The [relocation check](learn-package-tests.md#verifying-the-learned-package-after-relocation)
also replayed all 43 proofs for the learned BigInt package from an
unpacked distribution and reproduced its locked local release.

After the removal of `exact/evaluate.rs`, the 1 January inventory counted
176 Rust files for the final Learn retirement. These comprised 84 in
`commands/learn`, 69 in `makoto-learn`, two in the package test target,
20 in Core equivalence and one in Core refinement. The final removal
included the old CLI registration and the manifest entries. The Makoto
[driver](../toolchain/driver/dr_main.mkt) dispatches Learn requests.
The independent checks retain their Lean inputs and Core fixtures.

After the January 2 deletion, the 3,970 files retained under
`crates/makoto-learn` matched the pre-deletion inventory by path and
SHA-256 digest. The 46 example inputs and 3,924 files under `native/`
include the [minimizer example](../crates/makoto-learn/examples/minimize.mkt),
the observations used by the [extrema checks](../toolchain/learn/extrema/check.sh)
and the [whole-word residual learner](../crates/makoto-learn/native/residual/README.md).
The minimizer example tests and the extrema replay both passed.

With no Rust sources or Cargo files in the test tree and only
`/usr/bin:/bin` on the search path, seed-10 built the [exact fitter](../toolchain/learn/exact/check.sh),
[command](../toolchain/learn/exact/command-check.sh), [report](../toolchain/learn/exact/report-check.sh),
[teacher](../toolchain/learn/exact/teacher-check.sh), [example](../toolchain/learn/exact/examples-check.sh)
and [publication](../toolchain/learn/exact/publish-check.sh) checks.
All six passed. The generated array library passed proof replay, native
tests and a locked local release using the earlier Makoto installation
as verifier.

With installed Kamotsu `918dda56`, all ten checks in the `exact` part
passed. All 194 recorded commands matched, including the two affine
proof transcripts on a run with `KAMOTSU_JOBS=1` inherited from the shell.
The [BigInt walkthrough](learn-package-tests.md#crateskamotsutestslearnexactrs)
reproduced the refusal without a budget. On the 2 January recheck this
took 33.78 CPU seconds and peaked at 731.2 MiB. The command returned
status 1 with the recorded `K0603` diagnostic and published no package.
A separate run at the suggested budget reproduced the focused package
and verified its locked release.

Six command rows use the
[typed table and evaluation tests](../toolchain/learn/evaluate_command/table_check.sh).
Thirteen use the [native benchmark checks](../toolchain/learn/benchmark_command/check.sh).
The [regression study](../toolchain/learn/general/study.mkt) compares
every coefficient at widths 1, 2, 4 and 8 across two fits. The affine
fitter now returns no candidate on an empty training set.
The [general learner](../toolchain/learn/general/general_search.mkt)
selects affine and shallow models. The [deep network tests](../toolchain/learn/general/study.mkt)
check the direction of every min or max comparison and exercise an extra
weight in the last layer. Prediction and emission both reject that
malformed layout.
The counts include the Kamotsu test driver,
23 Core tests and one writeback test from `lean_full_state.rs`.
The [writeback check](../toolchain/learn/equivalence/check.sh) uses the
same checked Core for the focused generator and the [production Lean
generator](../toolchain/learn/compare_command/lcmp_lean.mkt). Lean 4.30.0
accepted the guard and nested loops from each generator. The
[mutation](../toolchain/learn/equivalence/writeback.mkt) changes only
the final mutable byte in the right guard result. Both proofs failed at
the changed goal. The seed-10 run also passed with the focused generator
and mutation helper built with sanitizers, reusing the same comparison
engine. This test issues no release evidence.

The [diagram suite](../toolchain/learn/equivalence/diagram-check.sh) checks
each result bit and the separate arithmetic fault against exact integer
arithmetic. The [comparison engine](../toolchain/learn/compare_command/lcmp_prove.mkt)
uses the Makoto diagrams and words. The ordinary and sanitized
[diagram tests](../toolchain/learn/equivalence/bdd_tests.mkt) filled
the application cache at 262,144 operations with node space remaining.
A new operation failed and memoized answers stayed available. Looking up
2,396 nodes in reverse after table growth preserved their identities.
The [frame controls](../toolchain/learn/compare_command/lcmp_frame_tests.mkt)
check local and branch isolation after a nested write. The
[option controls](../toolchain/learn/compare_command/lcmp_option_tests.mkt)
check all 16 Boolean tag and payload combinations and exercise refusal
above the remaining budget. Both sets passed the `units` group in ordinary
and sanitized builds. The sanitized [comparison engine](../toolchain/learn/compare_command/check.sh)
also passed all 80 Core pair checks and the changed expectations.
Pinned Lean accepted five generated theorems and refused three
[changed programs](../toolchain/learn/compare_command/kernel.sh).
The [helper fixtures](../toolchain/learn/equivalence/helpers/src/main.mkt)
check a guarded increment and a field swap through the front end.
A failed destination store leaves both original fields and the program
counter unchanged. The [symbolic comparison](../toolchain/learn/compare_command/lcmp_symbolic.mkt)
uses the [helper contracts](../toolchain/learn/compare_command/lcmp_contract.mkt)
only when they determine every output. The
[Lean value check](../toolchain/learn/equivalence/lean-values-check.sh)
reads checked Core for field updates, an overflow guard and a 129-cell
array. The [production printer](../toolchain/learn/compare_command/lcmp_lean_module.mkt)
builds the loop comparison from canonical Core. The
[byte loop generator](../toolchain/learn/equivalence/lean_countdown.mkt)
uses checked Core for a signed countdown and both unsigned directions.
The kernel checks progress on all 256 inputs and a common final state.
The [pair checks](../toolchain/learn/equivalence/pair_checks/check.sh)
now cover the last seven Core tests. The production comparison modules
[matched the independent archives](learn-equivalence-tests.md#replaying-the-independent-comparison-archives)
on 2,926 certificates, 9,873 refusals, 90 contract digests, 271 model
comparisons and 212 Lean texts. Three strict witnesses retain inputs above
the signed 64-bit limit. Pinned Lean accepted eight questions and rejected
three. An independent checker replayed the eight accepted proofs.
The complete seed-10 driver with the synthesis checks passed the [separate decision diagram check](../toolchain/equivalence/prove.sh).
All 325 obligations closed, and removing each of three bounds checks
left an obligation open. This proof covers the separate diagram module.
Keep it, its negative controls, the archived answers and the independent
checker when consolidating the two ports.

The paired audit reuses the same search with an external label stream.
Run `SANITIZE=1 sh toolchain/learn/induction/labels-check.sh target/toolchain/makoto-seed`
to compare the [full report](../toolchain/learn/induction/labels.csv).
Each side independently fits 32 teachers with two unsigned words.
For the 24 hidden cases, the two limits used 1,048,162 and 2,092,112
distinct requests per side, counting each fit separately. Another 524,702
and 1,053,616 blind requests filled the allowances. Both sides agreed
on every answer in order. For the eight near-maximum controls they
observed different labels, emitted different expressions and passed
all panel checks. The new point audit rejects repairs that need ranges,
shift relations or a full refit.

Run `SANITIZE=1 sh toolchain/learn/induction/multiple-check.sh target/toolchain/makoto-seed`
to check the [two wide](../toolchain/learn/induction/wide.txt) and
[four multiple-exception reports](../toolchain/learn/induction/multiple.txt).

The [single-field quarter-split regression](../toolchain/learn/induction/bit_probe_tests.mkt)
checks 48 points across 16-, 32- and 64-bit domains. It reflects the
lane before multiplying by the step so a 64-bit endpoint fits in a word.
The separate [paired regression](../toolchain/learn/induction/bit_sweep.mkt)
checks the first field's query order at widths 32 and 64 and exercises
the 16-bit sweep stages with a 32-bit carrier. All 122 tests in the
multiple-exception runner passed. Shifting the reflected gap in
[`split_gap`](../toolchain/learn/induction/bit_spacing.mkt) by one at each
width separately caused both regressions to reject all three changes.

The wide study compares the checked teacher graph, a typed function and
an independent reference for every training, probe and panel label.
All 960 original rows matched in the 1,056-row parity run. Two automatic
and eight guided band fits exhausted their budgets and returned no model.
Full feedback used 99,283 calls and parity used 186,755. Replaying the
[earlier schedule](learn-adaptive.md#cost-on-the-original-suites) reproduced
186,759 parity calls. Three rows changed and all three still passed.

On the multiple-exception panels, the seven standard policies reproduced
the [published call totals](learn-adaptive.md#multiple-isolated-exceptions).
The boundary and automatic controls each reopened eight fits using
the complete cache in unsigned record order. Four boundary and eight
automatic refits exhausted the work budget and returned no model.
All 224 common rows matched when the bit controls were enabled.
Full feedback and parity each passed all 2,643,456 checks on the 512
additional teachers. The focused seed-2049 replay matched both rows.
The [revised sweep](learn-adaptive.md#six-hidden-pairs-and-a-shorter-sweep)
used 509,112 calls and 148,828 parity bits on those 512 teachers.
The ordinary and checked builds produced identical `--fresh` reports.
On `--twenty-one-six`, the checked build reproduced all six published
parity results with 38,734 calls and 37,897 bits, and all six full
feedback results with 8,807 calls and 36,779 orderings.

Validating each fitted instruction graph once per panel and reusing the
evaluation workspace reduced median user CPU time for `--fresh` from
2.33 to 1.60 seconds over three runs of each Makoto build on ARM64
macOS at `-O2`. All six CSV reports matched byte for byte.

Run `sh toolchain/learn/induction/multiple-check.sh target/toolchain/makoto-seed --archive`
to compare every archive report with the saved counts and checksums.
The 80 sweeps cover 69,888 distinct teachers. Each of the 123 focused
replays is checked against both original policy rows. Including the wide,
multiple and fresh controls brings the total to 70,528. Full feedback
passed every panel in 80,362,333 calls. Parity used 103,326,208 calls
and missed 16 of 364,033,184 predictions across seven panels. The
totals exclude the focused replays.

Revision `dd2b348c0` records a full check and a sanitized default run
with the rebuilt seed. Both passed all 100 module tests and 12 argument
refusals at that revision.

At `7c7a4a633`, the two-stage rebuilt seed passed the full check.
The default check passed 97 module tests, 12 argument refusals and
five representative sweeps with and without address and undefined-behavior
sanitizers. Each focused replay in that earlier archive reproduced both
comparison rows from the unfiltered sweep.
An independent roster from [the CLI study](../examples/learn-general/adaptive.py)
matched the teacher families, seeds, widths and order. Through the
eighteenth validation the 58,624 panels reproduced the published
66,810,031 full-feedback calls after excluding the separate controls.

The [wide record command](../toolchain/learn/wide_command/lwide_fit.mkt)
uses the [induction adapter](../toolchain/learn/wide_command/lwide_induce.mkt)
for general records. The standalone study covers
two-word teachers, including vocabularies, ranges and shifts. The
standalone collector reads canonical Core supplied by the caller.
The installed command uses the [wide teacher](../toolchain/learn/wide_command/lwide_teacher.mkt)
to traverse checked Core and interpret calls.

Run `sh toolchain/learn/action/check.sh target/toolchain/makoto-seed` for
[discrete actions](learn.md#learn-one-discrete-action). The removed
module had no repository callers outside its own tests. For each
three-bit or four-bit truth table the independent reference finds essential bits
by flipping inputs, scores balanced splits by the difference in positive
counts and enumerates all trees through depth two. The bounded fit won
24 three-bit and 96 four-bit cases. The [small reference](../toolchain/learn/action/truth.txt)
and the larger digest cover one preorder tree per line in truth table
order. Letters `a` through `d` denote the input bits from low to high.
Each branch lists its low subtree first. Three four-label fixtures check
validation loss and proposal order when both trees have the same size.
Replacing an inclusive threshold with a strict comparison in a private
copy made the tests fail. The separate [discovery graph](../toolchain/learn/discover/graph.mkt)
serves the other discovery modes.

Run `sh toolchain/learn/memory/check.sh target/toolchain/makoto-seed`
for the [response memory](learn.md#learn-a-memory-of-whole-responses).
An independent reference matched 20,023 ordered teacher calls, 334 blocks
and 72,463 predictions over ten fits. The [parameter writer](../toolchain/learn/memory/report.mkt)
reproduced the ten compact JSON objects, including signed decimal offsets.
The [generated client](../toolchain/learn/memory/generated.mkt) checked
nine emitted functions against both teachers and models on 36,864 random
and 4,608 boundary rows. The twelve-input fit exceeded the source budget
and correctly declined emission. The [renderer](../toolchain/learn/memory/render.mkt)
binds table literals before indexing them in bootstrap function bodies.

Run `sh toolchain/learn/memory/wide/check.sh target/toolchain` for the
[library command](learn.md#fit-a-memory-in-a-library). The
[linker](../toolchain/learn/memory/wide/link.mkt) reads the locked source
and binds the teacher and target to the same column layout. Three
independent reference reports matched the fitted models, 3,410 additional
queries and all nine panel digests over 14,592 rows. The checks cover
nested records, optional payloads and array loans. A stale target, a
teacher that calls the target and a mismatch on the first random row
must all fail. The 31-column fixture uses the
[optional array exercise](../toolchain/maintainer/array-options/README.md).
The pinned compiler rejects its `Option<[u32; 2]>` field.

Run `sh toolchain/learn/bit_tree/check.sh target/toolchain` for
[static bit trees](learn.md#fit-bit-trees-in-a-library). The
[packed fitter](../toolchain/learn/bit_tree/forest.mkt) matched an
[independent scalar reference](../toolchain/learn/bit_tree/reference.mkt)
on 268 forests, 2,808 split decisions and 4,621 predictions. The
[tests](../toolchain/learn/bit_tree/tests.mkt) passed under both compilers
with address and undefined-behavior sanitizers. They cover the original
four fitting cases, the 32-level and 4,096-split limits, scan accounting
after perfect splits, invalid tree references and the 262,144-byte
emission limit. Four fitted libraries
matched all 20,096 observations, including a cross-word swap of bits
0 and 63, optional payloads and a shared Boolean guard.
Both package suites passed from a staged source tree without Rust or
Cargo files, using the pinned tools and the private array compiler.

The shared [panel checker](../toolchain/learn/memory/wide/driver.mkt)
passes one eight-byte slice per store when computing row digests.
Previously, the checked store saved the entire row for its postcondition
on each word. In a bit-tree package returning element 255 of a borrowed
`[u8; 256]`, median elapsed time for `validate 128` fell from 3.27 to
0.48 seconds. Three runs per version on ARM64 macOS used the same
checked compiler and C11 `-O2` flags. The resulting reports matched
byte for byte across all 4,736 observations. This excludes build time.

Run `sh toolchain/learn/discover/check.sh target/toolchain` for
[graph discovery](learn.md#discover-a-computation-graph). The
[learner](../toolchain/learn/discover/graph.mkt) fits each output from
observations and shares identical tables and nodes. Both ordinary and
sanitized runs matched 19,712 observations across the guarded mask,
last channel, optional payload and nested record. The independent
mask check compares every pin and table in the report. The shared launcher
keeps package policies and proof scripts and drops stale proof locks.
The [family replay](../toolchain/learn/training/families-check.sh) checks positive
proof obligations and zero assumptions on each published package.

Run `sh toolchain/learn/representation/check.sh target/toolchain` for
[numeric representation](learn.md#learn-numeric-coordinates-from-teacher-queries).
The [fitter](../toolchain/learn/representation/expansion.mkt) replays every
intervention against the frozen model without further teacher calls. The
[independent emitter check](../toolchain/learn/representation/truth.mkt)
compiles all 256 three-input truth tables twice, on three bytes and on
two bytes with a Boolean flag. Both ordinary and sanitized runs matched
14,976 rows across the guarded mask, mixed radices and nested record. A
mismatch on the first random holdout prevented publication. The full Makoto
front end also accepted the emitted mask and nested record libraries.

Run `sh toolchain/learn/wide/check.sh target/toolchain/makoto-seed` for
[model selection](learn.md#choose-a-model-on-wide-records). The numeric
and bit-tree fits share the same validation rows. The
[package adapter](../toolchain/learn/wide_command/lwide_fit.mkt) emits the
selected record reader. The [validator](../toolchain/learn/wide_command/lwide_validate.mkt)
compares the teacher, model and checked reader on the training rows and
two independent panels before publication.

Run `sh toolchain/learn/exact/check.sh target/toolchain/makoto-seed` for the
[exact library checks](learn-library-tests.md#cratesmakoto-learnsrcexacttestsrs).
The [selector](../toolchain/learn/exact/search.mkt) scores clamped predictions
on every row. It ranks by excess error, optional accuracy and formula size.
A quadratic needs at least four observations. The explicit table stays out
of automatic selection. [Refinement](../toolchain/learn/exact/refine.mkt)
only adds complete pairs of teacher replies and records budget exhaustion.

The [division routine](../toolchain/learn/exact/ratio.mkt) reuses the
shift for the leading digits of successive Euclidean divisors. In one
matched run of the [absolute value test](../toolchain/learn/exact/plane_tests.mkt)
with 200 rows each at 128, 512 and 4,096 bits, user CPU time fell from
108.10 to 1.26 seconds. Peak resident memory rose from 414 to 424 MB.
Both builds used the same Makoto compiler, C compiler at `-O1` and
instrumentation. The 54-line traces matched, stdout was empty and both
processes exited successfully.

Run `sh toolchain/learn/exact/command-check.sh target/toolchain/makoto-seed`
for [request and emitter tests](learn-command-tests.md#crateskamotsusrccommandslearnexactemitrs).
The [test program](../toolchain/learn/exact/command_test.mkt) parses a
polynomial request, fits four observations and writes executable Makoto.
The check compares all integers from −128 through 128 against the teacher.
A second model shares one division helper between two branches and
checks both signed quotients against an independent `i8` clamp. Passing
a complete Makoto Kamotsu executable as the second argument runs the
same source in a temporary package. The seed and sanitized checked
builds each passed all 35 obligations under `makoto-linear/4` with an
empty cache.

Run `sh toolchain/learn/exact/examples-check.sh target/toolchain/makoto-seed /path/to/kamotsu`
with the complete Makoto driver. The [table fitter](../toolchain/learn/exact/lex_observed.mkt)
reserves a [deterministic fifth](../toolchain/learn/exact/lex_partition.mkt)
of the rows for tables of eight or more observations unless the requested
model is a lookup table. The [tests](../toolchain/learn/exact/lex_observed_tests.mkt)
check joint scores after a failed holdout row moves into training,
the affine prediction at `2^5000 + 1`, the suggested budget on 60 noisy
rows, and rejection of a wrong Boolean under a large integer budget.
The reference at `48cecfbf` predates the budget suggestions. The
refusal checks use the checkout's messages and rerun the suggested limit.
When the requested family yields no candidate, the fitter refuses
without indexing an empty list.

The [column emitter](../toolchain/learn/exact/lex_columns.mkt) and
[example selector](../toolchain/learn/exact/lex_probe.mkt) reproduced
the reference implementation and specification bytes for a two-output
`i16` library with a Boolean input. The [ranking](../toolchain/learn/exact/lex_samples.mkt)
keeps up to eight training rows and tries up to three additional inputs
from the formula. The [coverage reader](../toolchain/learn/exact/lex_coverage.mkt)
matches the package, source tree, native profile, goal order and counts.
Both goals for each proposed line must replay. A changed example left
one of 40 obligations open. The selector rejected that report against
the original source, as well as missing and duplicate goals.

On the unchanged library all 40 obligations replayed. The selector kept
two positive and one negative example from 16 proposed lines. The complete
driver replayed 31 obligations for the executable and 14 for the reduced
library. For the separate 300-bit fixture it replayed 48 probe obligations
for 11 candidate inputs and proved all 10 final obligations. The native
large-integer evidence format was needed for 20 probe goals.

The [execution check](../toolchain/learn/exact/lex_verify.mkt) uses the
package interpreter to compare the released Core with clamped predictions
for the ten mixed-input rows and the twelve large-integer rows. It rejected
a different output type and a change in one coordinate of one row. Native
and interpreted execution agreed on the three mixed-input examples.
Both unreviewed local releases verified and their locked rebuilds reproduced
Core, evidence, Ofuda and lock byte for byte. Changing one coefficient
caused `O0701` on the regenerated postcondition. The mixed-input release
matched the source tree and review digest in the recorded report. Ordinary
and sanitized runs used a self-hosted seed with empty array support, as
required by the interpreter adapter.

Run `sh toolchain/learn/exact/report-check.sh target/toolchain/makoto-seed`
for the [report writer](../toolchain/learn/exact/lex_report.mkt).
The ordinary and sanitized builds matched the [recorded](../toolchain/learn/exact/recorded-array.txt)
`learn.json` and terminal output at `48cecfbf` byte for byte, including
[split digests](../toolchain/learn/exact/lex_empirical.mkt) and
[model descriptions](../toolchain/learn/exact/lex_heads.mkt). The formatter
test uses recorded final proof counts and package digests. The package
check runs real proofs and verification independently.

Run `sh toolchain/learn/exact/publish-check.sh SEED KAMOTSU` with a
complete Makoto distribution. The [publication test](../toolchain/learn/exact/publish_test.mkt)
builds two [snapshots](../toolchain/learn/exact/lex_package.mkt).
The selected one shares the manifest and implementation with the
proposal and replaces the specification. The test verifies a private
unreviewed release of that version, checks the [receipt](../toolchain/learn/exact/lex_evidence.mkt)
against its source tree, Core, review and example goals, then runs
every input through the admitted Core. Only the checked version and
`learn.json` enter the [output directory](../toolchain/learn/exact/lex_publish.mkt).
The release is an extra test and confers no approval.

Ordinary and sanitized runs matched the recorded report and stdout.
The published BigInt example reproduced all four holdout rows. The
60 noisy rows required the suggested budget of 11 and the formal
error bound stayed null. Eleven malformed tables, a stale review pin,
occupied destinations and a symlink into `src` all failed without
publishing or overwriting a package.

The [standalone command](../toolchain/learn/exact/lex_standalone.mkt)
uses the package driver's coverage, proof replay and interpreter stages.
The [installed command check](../toolchain/learn/exact/standalone-check.sh)
covers [seven table workflows](learn-package-tests.md#crateskamotsutestslearnexactrs).
They include two spellings of a 5,001-bit integer, a 9,001-bit clamping
input and a named module missing from the package.

All seven workflows passed with a frozen copy of the complete Makoto
driver and its installed stages, with the evidence cache disabled.
The same driver rejected an invalid saved search with K0603 and status 1.
A separate private build used the same Learn entry point.
Its manifests, sources and reports matched the prebuilt reference byte
for byte on the mixed, clamped, two-output and 128-bit tables. With
the evidence cache off, all three examples of the mixed library gave
the same results in native and interpreted execution. The release was
unreviewed. Progress messages on stderr and JSON status records differ
from the reference. The [existing-package command](../toolchain/learn/exact_command/lexisting_command.mkt)
uses the package policy and proof profile when matching examples to a callee.

The [teacher dispatch check](../toolchain/learn/training/route-check.sh)
exercises 69 choices across checked signatures, including both integer
width boundaries and the 16-input and 8-output layout limits. The
[selection checks](../toolchain/learn/training/selection-check.sh)
cover the 16-attempt limit, verification retries, native timing ties,
warm-start improvement and the association between measurements and
validation rows. The report test reads back the selected attempt,
source digests, review digest and proof counts. The [target generation
check](../toolchain/learn/training/generate-check.sh) passed with the
numeric adapter. All 128 original and 163 generated obligations replayed
under `makoto-linear/3`. All 42 native examples agreed with the interpreter.
The numeric learner now uses `general_search` and `general_pool` so it can
link with exact search and the comparison sampler in one program. The
360 general searches kept the reference checksum. The wide checks passed
after both renames.

The [training command](../toolchain/learn/training/ltrain_command.mkt)
starts with guarded lookup. The [attempt loop](../toolchain/learn/training/ltrain_attempt.mkt)
checks each proposed body against a fixed declaration and teacher, runs
the proof and test stages, and retains the winning version for publication.
The [lookup check](../toolchain/learn/training/lookup-check.sh) passed
with seed-9 and the focused command built with the stages of installation
`p`. Five static publications matched the reference source and report
digests. The separate Makoto package command replayed 96 obligations for
the two-module packages and 70 and 89 for the single-module packages
after removing their reports. Both native tables passed, including checks
of exact tie indices. Invalid inputs, changed review pins, an existing
destination and a failed native compiler left no new package.
The [stage check](../toolchain/learn/training/stage-check.sh) also passed.

Run these checks with a complete Makoto installation at `$prefix`.

```sh
work=$(mktemp -d)
sh toolchain/learn/training/build.sh "$seed" "$work/training" "$prefix/libexec/makoto"
driver="$work/training/bin/kamotsu"
LOOKUP_VERIFY="$prefix/bin/kamotsu" LOOKUP_TESTS=native \
    sh toolchain/learn/training/lookup-check.sh "$seed" "$driver"
sh toolchain/learn/training/stage-check.sh "$driver"
LOOKUP_TESTS=all sh toolchain/learn/training/lookup-check.sh "$seed" "$prefix/bin/kamotsu"
sh toolchain/learn/training/cases-check.sh "$seed" "$prefix/bin/kamotsu"
NUMERIC_TESTS=all sh toolchain/learn/training/numeric-check.sh "$seed" "$prefix/bin/kamotsu"
driver="$prefix/bin/kamotsu"
sh toolchain/learn/training/families-check.sh "$seed" "$driver"
sh toolchain/learn/wide_command/check.sh "$seed" "$prefix/bin"
sh toolchain/learn/training/induction-check.sh "$seed" "$driver"
sh toolchain/learn/training/shapes-check.sh "$seed" "$driver"
sh toolchain/learn/training/fold-check.sh "$seed" "$driver"
sh toolchain/learn/training/finite_checks/check.sh "$seed" "$driver"
sh toolchain/learn/training/sequence_checks/check.sh "$seed" "$driver"
sh toolchain/learn/training/sequence_checks/guards-check.sh "$seed" "$driver"
sh toolchain/learn/training/sequence_checks/claims-check.sh "$seed" "$driver"
sh toolchain/learn/training/sequence_checks/counts-check.sh "$seed" "$driver"
sh toolchain/learn/training/state_checks/check.sh "$seed" "$driver"
sh toolchain/learn/training/state_checks/assumption-check.sh "$driver"
sh toolchain/learn/training/output_checks/check.sh "$seed" "$driver"
sh toolchain/learn/training/feature_checks/check.sh "$seed" "$driver"
sh toolchain/learn/training/state_checks/refine-check.sh "$seed" "$driver"
KEEP="$work/loop-front" sh toolchain/front/check.sh "$seed" makotoc
sh toolchain/learn/training/state_checks/transitions-check.sh "$seed" "$work/loop-front/makotoc"
sh toolchain/learn/evaluate_command/table_check.sh "$seed"
sh toolchain/learn/evaluate_command/command_check.sh "$driver"
sh toolchain/learn/evaluate_command/linked-check.sh "$driver"
sh toolchain/learn/refine_command/command_check.sh "$driver"
sh toolchain/learn/refine_command/build.sh "$seed" "$work/refine-search"
MAKOTOC="$work/loop-front/makotoc" sh toolchain/learn/refine_command/check.sh "$work/refine-search"
sh toolchain/learn/compare_command/build.sh "$seed" "$work/loop-comparison"
sh toolchain/learn/compare_command/check.sh "$work/loop-comparison" "$work/loop-front/makotoc" units refinements tampered
sh toolchain/learn/training/composition/check.sh "$seed" "$driver"
sh toolchain/learn/compare_command/command_check.sh "$driver"
sh toolchain/learn/training/refinement_checks/check.sh "$seed" "$driver" contracts refine
sh toolchain/learn/minimize_command/check.sh "$driver"
sh toolchain/learn/minimize_command/check.sh "$driver" table memory interrupted
sh toolchain/learn/big/prefix-check.sh "$seed" "$driver"
```

The shared Kamotsu [driver](../toolchain/driver/dr_main.mkt) now selects
comparison, synthesis and proof replay by the first argument. Evaluation
takes precedence over training. The [training dispatcher](../toolchain/learn/training/ltrain_dispatch.mkt)
passes tables to the [exact command](../toolchain/learn/exact_command/lexisting_command.mkt)
and checks the signature for an exact teacher in a 0.2 package.
The ordinary path connects guarded lookup, [numeric fitting](../toolchain/learn/numeric_command/lnum_fit.mkt),
[warm starts](../toolchain/learn/warm_command/lwarm_fit.mkt), [structured training](../toolchain/learn/structured_command/lstr_package.mkt)
and [wide records](../toolchain/learn/wide_command/lwide_fit.mkt).
The current [mode selector](../toolchain/learn/minimize_command/lmin_options.mkt)
routes `--minimize` to the [minimizer](../toolchain/learn/minimize_command/lmin_command.mkt)
after the first-argument modes and evaluation. That path uses a ninth
helper, `learn-minimize`. The complete driver built with seed-10 and
the nine helpers from installation `s` passed the 21 structured and 12
wide cases in the [family checks](../toolchain/learn/training/families-check.sh).
The explicit tree override returned `K0603` for more than 16 input
coordinates and left no output. This build predates the linked-record
reader and the unsigned witness correction. A second complete driver with
the record reader passed 17 independent wide cases, including the explicit
tree refusal. The [wide fit checks](../toolchain/learn/wide_command/check.sh)
use the archived Core and recompile the generated bodies.

The seed-10 installation `s` matched all 512 [comparison recordings](../toolchain/learn/compare_command/command_check.sh)
in eight groups. These cover 49 modes, 28 state cases, 161 refinements,
20 contracts, 34 examples, 82 finite domains, 95 option cases and 43
trained records. One input rule is stricter than the reference. A finite
set encoded as a JSON array instead of an object is refused.

A later seed-10 build with the same nine helpers passed the
[synthesis and refinement replay](../toolchain/learn/refine_command/command_check.sh).
All 88 recorded runs matched, including 25 package runs, five measured
runs, 16 searches, seven refinements and 35 option cases. The measured
group used the real compiler and a controlled clock. The other groups
used a stand-in compiler. The [independent observer](../toolchain/learn/training/state_checks/state_panels.mkt)
also recomputed the winner from native measurements on the complete driver.

Before the optimized build the SHA-256 inventories of all 3,347 Makoto
files under `toolchain` and `std` matched between the checkout and a copy
with no Rust sources, Rust templates, Cargo files or symlinks. The
[full build](../toolchain/driver/build.sh) used seed-10 on macOS with
`PATH=/usr/bin:/bin`, `JOBS=4` and `OPTIMIZE` unset. Its 1,329 build
inputs matched the earlier build, including 431 Learn files. Kamotsu
had SHA-256 `bfcd7b4e6297b6ca03bc5d98c103ed1d3d2be95a49b3c20927c96206e440a57a`.
Both builds passed the [inspection checks](../toolchain/learn/command-check.sh)
and [linked evaluation checks](../toolchain/learn/evaluate_command/linked-check.sh).
The latter verified an unreviewed local release and reproduced it under
the lock. Both evaluation paths and the locked build refused the changed dependency.

The optimized installation also passed the six checks in the
[runner’s search group](../toolchain/learn/commands-check.sh) on macOS
in a fresh copy without Rust or Cargo inputs. The run covered 200 native
benchmark checks and all 88 synthesis and refinement recordings. The two
last tests from `semantic_state.rs` ran through the [state checks](../toolchain/learn/training/state_checks/check.sh).
Focused search and mutable synthesis replayed their proofs without
measurements. The [independent observer](../toolchain/learn/training/state_checks/state_panels.mkt)
checked the selection against the native batches. Both synthesis modes
refused the package with an audited assumption before measurement.

The [proof reader](../toolchain/learn/refine_command/lref_trial.mkt)
requires arrays for both obligations and the assumption ledger.
[Admission](../toolchain/learn/refine_command/lref_admission.mkt)
requires zero assumptions before measurement. For superoptimization,
the winner must pass another proof with the same candidate digest and
output sources.
The [direct checks](../toolchain/learn/training/state_checks/state_admission.mkt)
cover missing and malformed arrays, nonempty ledgers and both identity
changes. A [package with an uncalled helper](../toolchain/learn/training/state_checks/assumption-check.sh)
produced one audited assumption. The compiler refused both synthesis
and superoptimization before measurement.

The complete driver linked on 1 January with the eight stages from
installation `q`. It passed `LOOKUP_TESTS=all`, including native
composition. All 19 [single-module cases](../toolchain/learn/training/cases-check.sh)
passed on this build. For each publication the checker removes the
report and compares the source digest with a fresh package load.
The [warm-start check](../toolchain/learn/warm_command/command-check.sh)
matched 16 small and 14 wide cases on the earlier private driver.
The same complete driver passed `NUMERIC_TESTS=all`. Four candidates
failed before the tree at rank four proved `exposure::band` with 112
obligations. The named and inferred targets replayed 118 and 125 obligations.
The single teacher kept both examples. All four native results agreed with
the interpreter. On 65,536 inputs, the accuracy fit was exact throughout
and the latency fit was exact on 49,280. The four-package chain passed
formatting and all 31 examples. The two product fits gave identical
source and reports and replayed 91 obligations each.
This build predates the proof and release updates and cannot qualify them.

The next focused driver linked all five training families. Static tree
and graph selection now checks the plain body. Native selection can
also try the optimized body. The module list records the original
sources of renamed modules and the scripts that transform them.
The structured checks passed 21 requests, including one-hop rejection,
two-hop recovery, ordered tree features and the 16-field fold. Each
published package matched the reference module digest and validation,
passed a fresh source load and ran its examples without the report.
The [full driver build](../toolchain/commands/build.sh) uses the same list.

Run `sh toolchain/learn/exact/teacher-check.sh SEED` to check sampling
and interpreter calls for `--item`. The [collector](../toolchain/learn/exact/lex_collect.mkt)
uses the [interpreter](../toolchain/learn/exact/lex_oracle.mkt) to run
the teacher. It samples near the 64 largest distinct [constant magnitudes](../toolchain/learn/exact/lex_anchors.mkt)
above 15 in the teacher and its callees. Failed checks in a callee
and interpreter limits stop sampling. Run `exact/command-check.sh`
for the [signature reader](../toolchain/learn/exact/lex_signature.mkt).

The training and holdout digests matched the prebuilt reference in
all three cases. Of 21 inputs in a bounded box, seven failed the entry
precondition and 14 entered training. Of 11 supplied inputs, one was
skipped, eight entered training and two were held out. For a BigInt
identity function, `--samples 24` took 88 teacher calls including
64 validation inputs. Moving one held row into training and repeating
validation took just one additional call.

The [adaptive fit](../toolchain/learn/exact/lex_adaptive.mkt) runs in
the same check. At `48cecfbf`, the BigInt teacher `if x < 5 { 2 } else { 7 }`
with 24 samples in `[-100,100]` required four [boundary queries](../toolchain/learn/exact/lex_queries.mkt)
over two rounds. The [Makoto tests](../toolchain/learn/exact/lex_adaptive_tests.mkt)
matched both ordered row digests, 91 calls, 27 training rows and 64
holdout rows. With zero probes or one probe, one counterexample moved
into training. Both runs matched 114 calls and the new pair of digests.
Only the one-probe run exhausted a boundary search. The constant model
refused the requested zero error and suggested three after a new fit.
An exhaustive remainder test checks every integer from −10 through 10.

For supplied rows, the Makoto fit excludes any point promoted by a probe
from independent validation. The former loop pruned that pool only after
a failed validation. Retries keep the teacher cache and reset the partition
and probe allowance.

The [oracle](../toolchain/learn/exact/lex_oracle.mkt) takes limits on
scalar coordinates after records and arrays unfold. Ordinary exact fits
pass 16 inputs and eight outputs. Wide warm starts use `start_wide`
with 32 inputs and two outputs. The [seed-9 tests](../toolchain/learn/exact/lex_oracle_tests.mkt)
returned both words of the last `U256` for every arity from 8 through 16.
They also checked the largest `u128` and rejected a 33rd input word or a
third output word. The ordinary fit still rejected a ninth `U256`.

A frozen [warm-start test driver](../toolchain/learn/warm_command/lwarm_test.mkt)
built with seed-9 fitted copies of [the U256 search](../examples/learn-warm-start-u256)
with 8, 9 and 16 parameters. The reference compiler replayed 988 obligations
per input package. The driver recovered the constant target with high word
1 and low word 5 and rejected 17 parameters with `K0603`. These checks
cover fitting. For proof and replay of the emitted predictors, use the
[installed warm-start checks](../toolchain/learn/warm_command/command-check.sh).

The complete seed-10 training driver passed all 21 structured and 12
wide-record [family checks](../toolchain/learn/training/families-check.sh).
Installation `s` matched all 75 [exact refusals](../toolchain/learn/exact_command/command_check.sh),
including both the plain and JSON missing-function cases that had
previously printed extra proof messages. Its 25 large and 36 private
cases also matched the recordings.
The [exact command](../toolchain/learn/exact_command/lexisting_command.mkt)
and [warm starts](../toolchain/learn/warm_command/lwarm_wide.mkt)
handle arbitrary-precision teachers. For records, the
[wide fitter](../toolchain/learn/wide_command/lwide_fit.mkt) and
[predictor selection](../toolchain/learn/wide/selection.mkt) cover
[memory](../toolchain/learn/memory/memory.mkt),
[numeric expansion](../toolchain/learn/representation/expansion.mkt),
[discovery](../toolchain/learn/discover/graph.mkt) and
[bit trees](../toolchain/learn/bit_tree/forest.mkt). The
shared [library adapter](../toolchain/learn/memory/wide/driver.mkt)
replaces an existing target and measures runtime agreement.
With [`--measure-core`](learn.md#measure-a-record-reader), the
[reader](../toolchain/learn/identity/lower/main.mkt) extracts direct
field loads and forwarding calls from the checked locked stream.
All four learners produced the same teacher identity for the
[Reading fixture](../toolchain/learn/wide_command/recorded.tar.gz).
The [counter](../toolchain/learn/identity/src/steps.mkt) charged
10,240 steps each for the teacher and emitted function over 5,120 rows.
The original forwarding function would take 20,480 steps.

Run `sh toolchain/learn/identity/check.sh target/toolchain`. Both compilers
matched all 11 [reviewed pins](../libraries/studies/host-callers/contracts/models.tsv)
present in the Norito fixture. The [model writer](../toolchain/learn/identity/src/graph.mkt)
includes untaken branches and remaps reachable declarations and loans.
The former source inspector `models.rs` loaded a complete source export. The
[review commands](../libraries/studies/host-callers/contracts/README.md) now
check the export with the self-hosted `makotoc` and pass its Core to the same
writer. The [comparison engine](../toolchain/learn/compare_command/lcmp_model.mkt)
also tracks contract models. Next, lower optional payloads and bit operations,
then match interpreter diagnostics and data-dependent costs on all three panels.
The [ranking comparison](../examples/learn-general/induction_ranking.py)
also requires checked obligations and zero assumptions. Replay the
contract proofs and compare the [full report](../toolchain/learn/training/ltrain_report.mkt)
when changing the ranking or training rules.

Run `sh toolchain/learn/hidden-check.sh target/toolchain/makoto-seed` for
[tree prediction](learn.md#return-multiple-tree-scores-or-a-row-per-node).
The Rust root and grouped tree methods had only test and documentation
callers. The [tree fitting tests](../toolchain/learn/hidden_fold/train.mkt)
and sequence reference use the Makoto predictors. Both seed and checked builds passed
the 25 tree workloads and module tests with address and undefined
behavior sanitizers in a tree without Rust or Cargo files. The independent
reference keeps every state and compares the final row of each prefix
from 1 to 129 nodes and every row of the full result. It tests backward
distances 0 through 65 with identity and mixed child matrices.
Allowing a parent to overwrite its oldest
child during state computation made this comparison fail. The sequence,
stream, stop, predicate, function and generalization checks passed.

On a 262,144-node alternating chain, root prediction keeps two four-word
rows (64 bytes of state) instead of 8 MiB. Fresh buffers append each
computed word once. Training can still overwrite the previous pass.
Build with `sh toolchain/learn/hidden-build.sh target/toolchain/makoto-seed fold NEW_FILE`.
Across five alternating runs on ARM64 macOS with Apple Clang 21 at
`-O2`, the median for two hidden channels and four outputs fell from
4.695 to 2.621 ms at the root and from 9.310 to 6.923 ms for all rows.
Each run takes the median of nine timed predictions after a warmup
and checks the output against independent subtree sums.

The [graph](../toolchain/learn/structured_command/lstr_fits.mkt),
[multi-output](../toolchain/learn/structured_command/lstr_outputs.mkt)
and [tree](../toolchain/learn/structured_command/lstr_fold.mkt) adapters
connect the fitters to the package command. The
[sequence checks](../toolchain/learn/training/sequence_checks/check.sh)
exercise package emission. The library checks also cover
[streams](../toolchain/learn/stream/stream.mkt),
[stopping](../toolchain/learn/stop/stop.mkt),
[predicates](../toolchain/learn/predicate/predicate.mkt) and
[full-position rules](../toolchain/learn/function/rules.mkt).
The [decoder](../toolchain/learn/sequence/decoder.mkt) predicts directly
from a context. The [handoff emitter](../toolchain/learn/graph_command/lgra_handoff.mkt)
writes the corresponding loop. Use `rows::nth` and `rows::last` for large skips.

The seed and checked builds passed 95 workloads across `sequence`,
`stream`, `stop`, `predicate`, `function` and `generalize`. The checked
build enabled address and undefined behavior sanitizers. Run the
`check.sh` scripts in those first five directories under `toolchain/learn`
and `function/generalize-check.sh` with the desired compiler path.

Run `sh toolchain/learn/function/check.sh target/toolchain/makoto-seed`
to fit full-position models and run the [writer checks](../toolchain/learn/writers/check.sh).
The [driver](../toolchain/learn/writers/probes.mkt) fits byte and full-position
rules and generates checks by stepping the decoder one row at a time.
The seed and `SANITIZE=1` checked builds passed these, the independent
replay, `predicate/check.sh` and `function/generalize-check.sh`. The
writers do not establish equivalence for a package. The
[Boolean](../toolchain/learn/graph_command/lgra_decision.mkt) and
[full-position](../toolchain/learn/graph_command/lgra_program.mkt)
emitters supply Kamotsu's model records and generated loops.

The [loop writer](../toolchain/learn/writers/loops.mkt) now takes fitted
readouts for byte lengths, supplied counts, threshold and learned stops,
and checked callbacks. The [driver](../toolchain/learn/writers/loop_cases.mkt)
emits flat byte functions with `--loops` and fixed-width rows with
`--arrays`. The seed executes the flat form including fallible returns,
checked block tails and [paired stamped rows](../toolchain/learn/writers/stamped.mkt).
The [syntax check](../toolchain/learn/writers/parse_rows.mkt) covers
`Vec<[u8; K]>` for K from one to eight. The seed cannot execute that
return type yet. The seed and checked writers produced byte-identical
output in all seven modes.

The [count writers](../toolchain/learn/writers/counts.mkt) emit packed,
column and recursive record helpers. Run the driver with `--counts`
for 35 comparisons with [count prediction](../toolchain/learn/stream/count.mkt).
The [direct writer](../toolchain/learn/writers/direct.mkt) checks graph
columns and endpoints even for position-only output. It validates one
postorder tree and computes only the hidden channels reachable from the
decoder. Unary and binary streams matched the Makoto predictor. Replay
rejected a wrong feature, an off-by-one endpoint check, an ignored child
index and a wrong channel. Boxed recursive records have syntax checks only.

The [graph writer](../toolchain/learn/writers/propagation.mkt) also
computes context for counted streams. Run `--graphs` for scalar, record
and [pooled examples](../toolchain/learn/writers/pool_cases.mkt). The
ordinary and optimized paths matched the predictor at one, two and
eight layers. A fitted model replayed 65,537 rows. Invalid endpoints
still fail at a zero horizon. Replay caught six deliberate changes to
cancellation, gathering, field order, pooling, signed updates and isolation.

Run `--vertices` for [fixed and learned graph rows](learn.md#generate-a-graph-predictor).
The [replay](../toolchain/learn/writers/vertex_replay.mkt) checks
silent senders, repetitions, parallel edges and limits at 64, 65 and
4,096 vertices. It caught changes to the threshold, copy count, channel
order, second hop and teacher arguments. Only the named fallback can
forward invalid graphs. Both standalone variants validate endpoints
even when no row can be emitted. The [record writer](../toolchain/learn/writers/length_record.mkt)
retains the signed cut through `i64::MIN`.

On a directed ring with alternating gate values 9 and 10, half the
vertices emit three copies. In a local seed build the median time for
128 calls to `repeat_full` and `repeat_fast` was 263 and 66 µs at 64
vertices, 317 and 157 µs at 256, and 3,125 and 2,150 µs at 4,096.
Each run alternated 21 batches per function. These are the middle
results of three runs, excluding compilation and fitting.

Run `--postorder` for [fixed and learned tree rows](../toolchain/learn/writers/node_rows.mkt).
The [replay](../toolchain/learn/writers/tree_replay.mkt) checks both
child positions, silent ancestors, repetitions, out-of-domain payloads
and a chain of 262,144 nodes. It rejected changes to the signed cut,
copy count, channel order, silent state, link check and right-child
contribution. The seed and sanitized checked builds produced identical
bytes in all eight writer modes. Fixed-width row vectors still have
syntax checks only.

On that chain, alternating +2 and −1 emits four copies on every other
node. Four calls took 9.04 ms with all four hidden channels and 2.71 ms
with only the live channel. These are the middle of three local median
times for 21 alternating batches per function in the same seed build.
They exclude fitting and source generation.

The [layout reader](../toolchain/learn/writers/row_layout.mkt) resolves
the teacher's return type from a Core image. The [program fixtures](../toolchain/learn/writers/layout_check.mkt)
round-trip canonical Core and extract active rows from interpreter
values. The [type fixtures](../toolchain/learn/writers/layout_tests.mkt)
check result identity, variant order, payloads and the distinction
between an empty success and allocation failure.

The [graph adapter](../toolchain/learn/writers/observe.mkt) runs the
Core teacher with contract checks enabled and reads its return before
resetting the interpreter. The fixtures exercise rooted records and
padded columns. Wrong arity, nonzero padding, incompatible length modes
and step exhaustion left earlier labels unchanged. Both the seed and
sanitized checked build passed.

The [dynamic feature checks](learn.md#inspect-sequence-and-graph-features-in-makoto)
retain the original rows and their identity. The [runner](../toolchain/learn/dynamic/run_columns.mkt)
passes each row to the compiled extractor, checks its contracts and compares
every returned integer with the feature matrix. It shares [Core admission](../toolchain/learn/writers/checked_core.mkt)
with lookup and finite replay. `sh toolchain/learn/dynamic/check.sh target/toolchain/makoto-seed`
also runs the 16 sequences and 16 rooted graphs in `examples/learn-shapes`.
Separate replays covered the remaining 12 combinations, for 21 in
all across slices, vectors and graphs. AddressSanitizer and
UndefinedBehaviorSanitizer passed the ordered search and feature unit tests.

The [static package path](learn.md#train-on-variable-sized-arguments) now
fits one scalar result from a slice, vector, rooted graph or borrowed
recursive record. Run
`sh toolchain/learn/dynamic/package-check.sh target/toolchain`. The two
ordered fits each matched 32 observations and the explicit fold kept
only `drops`. The independent tests covered permutations, 4,096 and 4,098
readings, and graph guards. Composed energy and influence models each
matched 16 observations. The signed vector fit matched 256 generated
inputs and four unseen cases. The interpreter rejected changed labels,
a broken example and a failing test. It checks the original arguments,
the staged teacher and the new function. This is sampled evidence.
The [shape checks](../toolchain/learn/training/shapes-check.sh) exercise
package proofs and native timing separately.

The [identity check](../toolchain/learn/identity/pair-check.sh) follows
calls through every branch. Three versions of the same package gave
identical answers on all 32 observations. Changing an unobserved helper
invalidated the teacher digest. Calling the target through that helper
prevented publication. The staged report records both executable model
digests and the selected model's parameters. Affine weights follow the
complete feature list, including unused columns. See the
[parameter writer](../toolchain/learn/general/parameters.mkt) and
[numeric fitter](../toolchain/learn/numeric_command/lnum_fit.mkt).

The [identity suite](../toolchain/learn/identity/check.sh) matched all
11 reviewed Norito graphs with both compilers. All four fitted libraries
retained the Reading model identity and step totals. The
[general suite](../toolchain/learn/general/check.sh) matched the saved
reports byte for byte. The dynamic suite checked exact weights, bias and
divisor on two sequences, a graph, a list and a tree with the sanitized fitter.

The dynamic package check also exercises [recursive records](../toolchain/learn/records).
The interpreter rebuilds each argument from its declared field types and
postorder child indices. The fitter uses a separate table with one column
per payload or optional presence bit in the union of observed paths.
The [history](../examples/learn-recursive/README.md) and
[tree](../examples/learn-tree/README.md) fits reproduced all 12 and 16
teacher answers, respectively, and passed nine and six package examples.
The optional root selected only `root?` on four inputs, including a
missing node and a present zero. The boxed root selected `root.sample`
on three signed inputs. Reordering the inputs invalidated the label batch.
A pair of five-node branches fit separately but required 17 columns
together and failed before measurement.

On the 32-row drops fixture with only the samples module, the median
CPU time for collecting the checked labels fell from 1.60 to 0.02
seconds across three runs per build with the same seed and `-O0`.
[Core admission](../toolchain/learn/writers/checked_core.mkt) now uses
the image reader's linear byte comparison. The old loop rechecked each
prefix. The records, invalid byte diagnostics and exit codes matched,
and replay refused reordered Core fields.

On 4,096 generated i8 rows the median CPU time for generation, loading
and JSON output fell from 3.76 to 0.04 seconds for sequences and from
3.03 to 0.04 seconds for graphs. Each figure covers three runs with
the same self-hosted seed and `-O1`. Writing one row at a time avoids
rechecking earlier output on every append. The 709,300 sequence bytes,
567,854 graph bytes and five refusal cases matched the first Makoto build.

The [graph reader](../toolchain/learn/writers/graph_rows.mkt) and
[tree reader](../toolchain/learn/writers/tree_input.mkt) now collect
labels from checked teachers and preserve each input's row count.
[Finite replay](../toolchain/learn/writers/finite.mkt) runs both functions
with [shared allocation outcomes](../toolchain/learn/writers/paired.mkt).
The [Core fixtures](../toolchain/learn/writers/allocation_tests.mkt)
cover 612 paths over 306 graphs returning byte arrays and retries on
48 graphs and 28 trees with step counts. The seed and sanitized checked
compiler passed the replay tests.

The [file command](learn.md#read-training-inputs-and-replay-checked-core)
validates canonical Core, binds both [vector identities](../toolchain/learn/identity/README.md)
and recomputes saved reports. The [fixture](../toolchain/learn/writers/replay_fixture.mkt)
matched 48 paths on 24 graph inputs and 144 paths on 72 tree inputs.
Changing only the reserved capacity preserved row equality but invalidated
the saved report. A different output byte failed the comparison.

The [writer checks](../toolchain/learn/writers/check.sh) also compile a
[fixture package](../toolchain/learn/writers/equivalence) with the Makoto
frontend. `learn-replay --cases` enumerates the inputs in replay order.
Step counts of 0, 257 and 2⁶⁴ − 1 gave 918 distinct graph inputs and
1,068 distinct tree inputs. Replay identified the tree and step count
for a candidate that failed only at 257. Finite replay accepts link-only
records and records with 17 scalar fields. The learner's sample reader
still requires 1–16 scalar fields.

A separate run with up to six nodes used values `[127]` and the six
largest unsigned 64-bit step counts. `tree_steps` and `tree_preview_steps`
agreed on all 60,396 inputs. Listing the same inputs exceeded the 16 MiB
file limit and wrote zero bytes.

The [finite-domain package checks](../toolchain/learn/training/finite_checks/check.sh)
exercise the installed command. Separate checks cover
[stream counts](../toolchain/learn/training/sequence_checks/counts-check.sh),
[feature graphs](../toolchain/learn/training/feature_checks/check.sh),
[owned outputs](../toolchain/learn/training/output_checks/check.sh) and
[folds](../toolchain/learn/training/fold-check.sh).

The [scalar fitter](../toolchain/learn/structured/scalar.mkt)
accepts separate signed targets with caller-supplied bounds. Prediction
and readout selection now gather only the last root update. The
old and new Makoto predictors matched on 2,048 byte results and
512 malformed graphs, with identical diagnostics and exit status.
On rings of 64 and 4,096 vertices, median user CPU time over three
runs fell from 3.78 to 2.90 seconds for the combined workload of
512 predictions per batch, 21 batches per depth, one and two hops on
both sizes and eight hops on the large ring. The
attributed study still uses byte targets and the affine fold takes
one payload and two links. The package checks above cover the installed
command across the other input and output shapes.

## Snapshot and general toolchain ports

**The packed seed matches the compiler sources of this checkout.** The
[qualification](../toolchain/seed.qualification) names their input. Each of the
804 client suites of the bootstrap has passed with these sources, three of them
after the library table of the package driver got its
[older text](../toolchain/maintainer/standard-older.txt) back. A complete run of
`bootstrap.sh --snapshot` was started with that table in a copy without Rust
files.
Changing the compiler sources again needs a new seed
from `--seed PATH` and new proofs, together with the pins of the package
driver, the validation frontend, the verifier and the
[derived compilers](../toolchain/maintainer/README.md).

**`kamotsu` and `makotoc` run from Makoto.** One program holds the front
end, the commands and the driver. It starts eight others for proofs, C,
Metal, interpretation, native tests, lints and comparisons of versions,
and refuses each one that its own build did not make.
[`toolchain/driver/build.sh`](../toolchain/driver/build.sh) builds them
with the seed. The scripts and both workflows call the Makoto programs.

[`check-tools.sh`](../toolchain/check-tools.sh) runs the checks of the
parts by name. [`commands/check.sh`](../toolchain/commands/check.sh) and
[`package-tests/check.sh`](../toolchain/package-tests/check.sh) compare
the finished program with transcripts of the Rust one.

| Rust | Makoto | State on January 1, 2027 |
| --- | --- | --- |
| `makoto-syntax`, `makoto-base`, `harae` | [Lexer, parser, formatter](../toolchain/syntax), [diagnostics](../toolchain/base), [linter](../toolchain/lint) | Compared. The checks pass on macOS |
| `makoto-front` | [Front end](../toolchain/front) | Both language versions. The complete check passed: 29 packages have the stored Core digest, 883 changed packages are accepted and 1,465 refused like in the reference, and the interpreter runs 758 programs with the same results |
| `makoto-core`, `makoto-validate`, `makoto-interp` | [Core](../toolchain/core), [reader](../toolchain/image), [validator](../toolchain/validate), [interpreter](../toolchain/interp) | The complete checks passed with the interpreter of January 1, which has no limit on nested values any more. The validator still stops at 256 nested map keys and 1,024 nested types |
| `makoto-core` closure models for equivalence proofs | [Contract models](../toolchain/contract_model) | Ported: closure, state, scalar, control, loops, fusion and reservations. `toolchain/contract_model/check.sh` compares 90 digests and 271 answers with recorded ones of the Rust program. It is the contract part of the second implementation in the next row |
| `makoto-core` equivalence and refinement proofs | [Equivalence](../toolchain/equivalence) | Ported: the nine modes, `all-success` and refinement, without the Lean export. `toolchain/equivalence/check.sh` compares 2,926 certificates and 9,873 refusals with recorded ones of the Rust program. `toolchain/equivalence/prove.sh` proves the bounds, overflows and loops of the decision diagrams, but not that a diagram means what it should. The other modules are not proved. `kamotsu learn` uses [a separate implementation](../toolchain/learn/equivalence). [One check](../toolchain/learn/equivalence/recordings/check.sh) gives that one the recorded requests of this row, and it answers all 12,799 alike |
| `makoto-core` Lean text of `equivalence/lean` | [Lean text](../toolchain/equivalence_lean) | The text is ported, and a command passes it to the pinned Lean. `toolchain/equivalence_lean/check.sh` compares 212 texts and 8 refusals byte for byte with recorded ones of the Rust program, and with `LEAN` set also 11 verdicts of Lean. The checks before the text (signature, safety) and the report are not ported, so nothing here says that two functions are equal. `kamotsu learn` has its own writer in [`learn/equivalence`](../toolchain/learn/equivalence) |
| `makoto-cgen` | [C and Metal emitters](../toolchain/cgen), [recipes](../toolchain/recipe) | On macOS the recipes and the programs built with them are byte for byte those of the Rust compiler, and changed tools, headers and libraries are refused. The Linux recipe has not run on Linux and the Windows recipe has not run on Windows |
| `ukehi`, native proofs of `kamotsu` | [Obligations](../toolchain/obligations), [checker](../toolchain/nativeproof), [search](../toolchain/nativesearch), [proof stage](../toolchain/prove) | The proof stage finds the archived evidence of all seven acceptance packages byte for byte and replays it. Changed, exchanged and missing objects leave exactly their own goals open. A complete run over the pinned Norito proves all 2,804 goals. Compared by ID with the reference, no goal digest, result or strategy differs |
| `saniwa`, Lean part of `prove.rs` | [Lean backend](../toolchain/lean) | With the pinned Lean 4.30.0 it accepts the stored evidence and refuses exchanged, changed and cut objects. All 16 parts of `toolchain/lean/check.sh` passed in one run, with producers, budgets, watchdogs and the worker protocol. The host waited up to 1,800 seconds for a producer because the machine was busy (`SANIWA_PRODUCER_SECONDS`). With the modules of January 2, 2027 the parts for recursion, bytes and live input passed again, and so did the unit tests of the backend, a [release whose kernel was approved](../toolchain/package-tests/lean-recheck.sh) and the command parts with a second kernel |
| `ofuda` and `kamotsu` review, release, verification | [Certificates and policy](../toolchain/certify), [releases](../toolchain/release) | All seven acceptance packages and the five of Makoto 0.2 are released, verified and rebuilt from their lock byte for byte. Each obligation has the same ID and result as in the reference. A changed program byte and a changed goal digest are refused. Each difference from a Rust release comes from the digest of the toolchain itself, and the programs are equal |
| `kamotsu` sources, registry, bundles, workspaces, updates, `compat` | [Sources](../toolchain/sources), [commands](../toolchain/commands), [comparison of versions](../toolchain/driver/dr_compat.mkt) | All commands are connected. `compat` gives the reference's answer and certificate for 98 pairs of packages. The [replay check](../toolchain/commands/replay) repeats 1,094 commands of the reference with the same output and status, except for the differences listed beside it |
| `kamotsu generate` and its `wasmi` dependency | [Wasm interpreter](../toolchain/wasm) | The checks pass on macOS |
| Native tests of `kamotsu test` | [Test harness](../toolchain/harness) | All 32 suites produce the same C. Native runs of four packages, among them runs with the address and thread sanitizers, give the lines and the status of the reference. With the present program all 32 suites with 175 cases are byte-equal, and all 16 native runs give the same lines and status |
| `kamotsu learn`, `makoto-learn` | [Learn](../toolchain/learn) | All modes are connected: inspection, training, evaluation, comparison, synthesis, minimization and the replay of certificates. The maps of the [command](learn-command-tests.md), [package](learn-package-tests.md), [library](learn-library-tests.md) and [equivalence](learn-equivalence-tests.md) tests name the Makoto counterpart of each Rust test |
| `makotoc emit-c --inline-rust` | Not ported, by the [repository rules](../AGENTS.md) | No caller is left outside the compiler crates. Its paragraphs in the specification are removed |
| `scripts/package-toolchain.py` | [Packager](../toolchain/package.sh) | A package of finished programs passes the [installer tests](../site/tests/test_install.py), with `new`, `run`, `audit`, `explain` and the two rejected programs. On 2 January 2027 the source form built all ten programs on arm64 macOS and Linux. On each host a second build from the source archive reproduced both archives byte for byte. The installer verified the registry pin, ran the byte and end-of-input cases and rejected two invalid packages through 11 commands each |
| Historical Rust examples and five archived source downloads on the language site | [Makoto examples](../site/makoto-lang.org/rust/index.html) and [pinned downloads](../site/README.md#historical-source-downloads) | Four Makoto examples and two changed branches gave the expected results. Each download matched its published SHA-256. The site passed 18 page, 21 catalogue and seven installer tests |

The [decision log](../kotowari/DECISIONS.md) records two decisions that
go with this change. The toolchain emits no Rust (D-219), and conformance
is judged by the Makoto toolchain (D-220).

### Rust-free build checks on 2 January 2027

The standalone kit bootstrapped from the snapshot and reproduced the
seed C byte for byte. An independent run of the [tool builder](../toolchain/tools.sh)
also rebuilt the package driver byte for byte, reproduced the seed C from
the locked compiler sources and recovered the original kernel source
after removing proof clauses. The arm64 macOS and Linux musl packages, built from
the same 1,329 inputs, reported the same Kamotsu build identity,
`sha256:c079b5ae39f9f9e46f1859507966619599f4e1fa0cc75f51aee18c725ad59c9e`.
The two source bundles contained identical files. Each row below gives
the SHA-256 of the original and rebuilt archive for that host.

| Arm64 platform | Archive | SHA-256 |
| --- | --- | --- |
| macOS | Programs | `83647b9478e05e85a29af4c278e5487ab82add77d6b5f73dce2e95b96f1aa71a` |
| macOS | Source | `457fa2e0da6efaeaf4b1b920d2c3c3ff5c507ec251e47c5bc3785e2e36b37004` |
| Linux musl | Programs | `3db3597872057a5b57f2d01bcf27648e6fbba5a09167a019a01d47576ef6ba04` |
| Linux musl | Source | `1353a28f46096eca8c6391cae0d55f42daa8185cc48b690770233e9775ca975b` |

The installed macOS programs passed the CLI, compiler and makotoc
checks (154, 59 and 119 commands). The [Learn checks](learn-command-tests.md#running-the-command-suite)
used the same installation.

On Ubuntu 24.04 arm64 the [service tests](../toolchain/package-tests/service-seeds-linux.sh)
ran all seven packages with scheduler seeds 0 through 15. The interpreter
and the native musl builds ran the same 119 cases at each seed, without
skips or duplicates. The [recorded case list](../toolchain/package-tests/service-seeds.txt)
also matched. All eight commands of `service-wording` passed. The
Linux installer ran the byte and end-of-input cases and rejected both
invalid packages through 11 commands each.

The [host interoperability check](../toolchain/package-tests/host-crypto.sh)
passed on arm64 macOS with Homebrew OpenSSL 3.5.10 and the C and assembly
sources from the pinned `blst` 0.3.17 archive. Both runs reproduced all
1,766 output bytes for 6,713 input bytes, including the run with the
empty algorithm configuration. The [host release checks](../toolchain/package-tests/host-release.sh)
passed seven commands and the local [TLS checks](../toolchain/package-tests/host-tls.sh)
passed three with `/usr/sbin` on the path for `netstat`. The separate
[static provider check](unix-services.md#build-a-provider) in unqualified mode
reproduced the arm64 macOS OpenSSL provider
`sha256:5f2dfab22aaa4cb100d7eb1ac9a12884361085d6c07bb358220e9a2bf470677c`
and confirmed that release builds refused to link it. Independent
qualification remains open.

The [linked text audit](../formal/lean/audit/NativeProof/linked_text/test.sh)
on Linux accepted the unchanged library before and after the controls.
It rejected four edits of the library and five altered observations,
each for the expected reason.

All eight groups of the [native Linux tests](../toolchain/native/linux/check.sh)
passed together on Ubuntu 24.04 arm64 with 4 KiB pages. The native compiler
reproduced all 9,400,195 bytes of the pinned C snapshot. Its output,
diagnostics and status matched the C build on 1,016 programs and 395
refusals. The checks rejected 96 altered files and detected all 19 changes
to the backend.

Reproduction depends on the test tools. The first run with Ubuntu’s
default tools failed `objects`, `mutations` and `linking`. LLVM 18 omits
the `purecode` legend from its ELF report. Under Dash, the verifier also rejected
a modified file in a control that depends on Bash importing functions.
For the full rerun, `sh` on the test PATH was Bash 5.2.21 and
`sysroot/bin/llvm-readelf` used LLVM 22.1.2. Clang, LLD and musl stayed
the same. The tests and expected output were unchanged. An independent
check on macOS with LLVM 22.1.8 read the same ELF object bytes.

The packaged [proof stage](../toolchain/prove/stage-check.sh) matched the
archived witness bytes for all 317 obligations of the seven acceptance
packages, including replay from the store and from the supplied objects.
The [Norito](../toolchain/package-tests/proof-norito.sh) and
[example](../toolchain/package-tests/proof-norito-examples.sh) checks
each ran ten commands, including verification, locked rebuilds and
refusals. Across the two archived revisions the ordered IDs, goal digests,
classes and evidence bytes matched for 2,747 and 2,804 obligations.
The executables matched too. These were local `--unreviewed` rehearsals.
The toolchain identity and hashes bound to it changed. No release was signed.

### Independent checks after removing embedded Rust

The [JSON conformance tests](../libraries/serde_json/NOTES.md#checking-the-independent-json-data)
use the original error texts and two independent representations of
Unicode 17. The [Makoto audit](../libraries/serde_json/conformance/audit.mkt)
verified the ten upstream inputs and all three extracts. It rejected
missing inputs, substituted links and edited fixtures. The library replayed
4,871 obligations and all 256 examples agreed natively. The comparisons
matched 1,114,119 escape decisions, 302,373 debug records, 55,360 message
records, the larger 209,704-message run and 207,955 typed records.

The [Norito checksum reader](../formal/lean/audit/Norito/checksum/src/main.mkt)
accepted the original Iroha input. Before removing the embedded body,
we compared its 241 normalized bytes with that input. The [Makoto fixture](../formal/lean/audit/Norito/checksum/fixture.mkt)
passed four known answers in both back ends. The reader rejected 13
mutations and refused either source in the other mode. Both definition
digests matched. This checks the source correspondence separately from
the Lean proof.

The [S1 certificate reader](../formal/native/s1_data/README.md) streams
the published generator from Git. It checked all 158,389 bytes from
`7013f4fc5` and rejected missing, substituted and trailing input. With
the eleven certificate modules and an empty compiler inventory for this
comparison, independent hashes matched for the archived generator, the
current generator, the VM and the historical driver. All 2,107 examples
of the reader agreed between the interpreter and native execution.

The [S1 data cases](../formal/lean/audit/S1/data_cases/check.sh) checked
50 Lean edits, 20 Makoto validator edits, 16 observation edits and three
changed certificates. With `--require-history` the reader reproduced
20 historical validator digests by hashing spans of the original input
from Git. It refused missing, altered, truncated and trailing data. The
reader replayed 3,743 obligations. The [batch test](../formal/native/raw_runs/generate/test.sh)
replayed 9,111 obligations in the raw run reader and matched the published
counts for values, loans, slices and vectors. The historical checks ran
in a SHA-256 checkout. The SHA-1 path used simulated Git responses.

The [loan audit](../formal/lean/audit/S1/loan_lengths.sh) streamed the
1,035-byte driver and the 2,850-byte observer from `75826d8b` into the
[joint reader](../formal/native/s1_joint/test.sh). Both digest fields
matched the published plan. The reader replayed all 8,975 obligations.
Seven controls rejected invalid inputs. The size checks also accepted
4,096 bytes and refused zero and 4,097 bytes with their correct hashes.

The [frame audit](../formal/lean/audit/S1/FRAME-REPLAY.md) checked all
538,842 bytes of the retired inputs. Independent reads of the same Git
revision reproduced all 80 source digests, the normalized driver digest
and the four helper digests. The original proof and mutation logs are
still needed to replay the complete historical report.

The Makoto frame reader replayed 6,177 obligations. The fresh audit passed
five source checks and all 46 modules under Lean 4.30.0 and `leanchecker`.
The reader now requires all 91 extraction refusals in the control list.
It also checked 17 changed models, two unchanged models and five rejected
proofs. Both runs produced identical logs. Independent checks matched 362
source files, the launcher and all seven logs. The report SHA-256 is
`5a96a31e4ec7260c5329afa7562198dca48ae58fd2b262c6d5ca6f2d55a42c17`.
The [reviewed digest](../formal/lean/audit/S1/frame_replay/current.sha256)
still covers the former Rust host. The final digest check and archive
admission refused the new report.

The [kernel model](../formal/lean/audit/NativeProof/kernel_model/test.sh)
checked the original 7,630-byte hosts from `d049ba5e` and `b8d551045`.
The [replay](../formal/lean/audit/S1/data_replay.sh) writes only a Makoto
declaration for the historical pin. Lowering both kernels independently
reproduced the reviewed Core digests `35206dc8…` and `db6860d9…`. The
current Core matched the fixture byte for byte. Each kernel refused the
other pin without publishing output. All 1,499 kernel model examples
agreed natively. The [scalar checks](../formal/lean/audit/NativeProof/scalar_sources/test.sh)
reproduced eight contextual modules and rejected changes to all 16 field
premises. The [ledger checks](../formal/ledger/check.sh) passed on all
42 entries and the three-entry test document. All 360 examples agreed
natively. These checks cover the readers and their inputs. The original
S1 packets are still needed for a complete archive replay.

The [library study runners](../libraries/studies/prover.sh) no longer
set a Rust thread stack size. The comparators passed 221 proof cases
and 32 configuration cases. The [configuration study](../libraries/studies/configuration/check.sh)
replayed all 6,674 goals in order. Six items and 14 controls passed.
The [field studies](../libraries/studies/host-callers/fields/check.sh)
replayed 1,035 of 1,042 goals for blst, 1,109 of 1,110 for BLAKE2 and
983 of 987 for curve25519_dalek. The 12 open test assertions remain
open. All 24 test bodies ran successfully and the mutation checks passed.

These study runs used private copies from the recorded Git revisions.
The source hashes included the external Rust references and manifests
without writing them into the test packages. This exercised the study
runners on the verified inputs. It did not exercise the export step.

## Next ports and completion criteria

Stage compiler changes in a private copy. Keep the qualified compiler
and package inputs, seed image, verification rules and release evidence
unchanged.

For saved functions, the [Learn dispatcher](../toolchain/driver/dr_main.mkt)
selects the [package evaluator](../toolchain/learn/evaluate_command/leval_command.mkt).
The [metered evaluator](../toolchain/learn/evaluate/meter/decide.mkt)
can settle an unknown operand or binding and gives false entry
preconditions priority. A [43-case comparison](../toolchain/learn/evaluate/meter/contract-check.sh)
checked nested failures and domain errors against the
[interpreter](../toolchain/interp/int_eval.mkt) and the
[package diagnostic order](../toolchain/learn/evaluate_command/leval_execute.mkt).
Both evaluators returned values in five cases and refused 32. Of those
refusals, 21 gave identical diagnostics. In the other eleven the interpreter
identified a Core site and the meter gave a more general error. For six
undecidable checks outside entry preconditions the [interpreter](../toolchain/interp/int_run.mkt)
returned a value and the meter withheld it. The installed command refused
an unproved division even on a safe input and published no report.
Keep undecidable checks out of proof and release evidence. Extend
counts to proof blocks, complex pattern bindings and ownership
operations. Match admission and the exact Core sites for
branches, nested checks and arithmetic faults before switching callers.
The standalone evaluator uses `makoto-evaluate/1`. The
[package evaluator](../toolchain/learn/evaluate_command/leval_command.mkt)
loads both graphs and emits `makoto.learn.evaluate.v1`. On the complete
seed-10 driver, the [linked check](../toolchain/learn/evaluate_command/linked-check.sh)
matched the reference report. The dependency imported `std::cmp`. The lock
recorded both the dependency and the standard library. The unreviewed local
release verified, and its locked rebuild reproduced the artifact, Ofuda,
lock and evaluation report. Changing the dependency's implementation
left its postcondition open. Both the original and `--model` evaluations
refused it without a report, and a locked build refused the stale lock
without rewriting it. The [command replay](../toolchain/learn/evaluate_command/command_check.sh)
matched 199 cases on the installed driver. These include 18 option,
38 comparison, 61 shape, 34 limit, 31 saved-model, 11 path and six size
cases. The harness ignores cache counters, compares the first error
line for usage refusals and checks status, output line count, checksum
and error lines for large inputs.
The legacy command, its dispatch branch, module registration and
single-row reader are gone.

The [BLAKE3 host study](../libraries/studies/host-callers/diagnostics/README.md#blake3-stream-checks)
can now check streaming output and counter behavior with
`sh toolchain/maintainer/vectors.sh --blake3-stream "$BLAKE3_PACKAGE"`.
The consumer replayed 666 of 678 obligations. The remaining twelve test
assertions need proofs connecting nonempty prefixes and derived contexts
to the final state.

1. Run the [Learn checks](../toolchain/learn/commands-check.sh) on the
   installed programs. The [command](learn-command-tests.md) and
   [package](learn-package-tests.md) maps identify the corresponding checks.
   Preserve the independent fixtures, Lean inputs and native timing harnesses.
   The [shape checks](../toolchain/learn/training/shapes-check.sh)
   cover direct field and endpoint access. The [composition check](../toolchain/learn/training/composition/check.sh)
   replays graph, sequence and network examples without the fit report.
   Preserve the [box cases](../toolchain/learn/big/box_tests.mkt),
   [candidate histories](../toolchain/learn/big/checked_candidate_tests.mkt)
   and independent [prefix checks](../toolchain/learn/big/prefix-check.sh).
   The [minimizer](../toolchain/learn/minimize_command/lmin_command.mkt)
   checks a package before starting its worker. Keep original indices for
   rows with identical features. The [linked example](../examples/learn-minimize/search.sh)
   and package command use distinct teacher identities.
2. The example drivers, service comparisons and host studies are Makoto
   programs. Keep the independent oracles for results, errors and wire
   formats.
   The [configuration diagnostic](../libraries/studies/configuration/diagnostics.sh)
   runs in the self-hosted interpreter under its default limits. It requires
   227 cases and 139,756 held checks for `toml`, 250 cases and 146,625 held
   checks for `iroha_config_base`, and refuses failed, unknown or ill-defined
   checks and unexplored ghost branches.
3. Repeat a clean snapshot bootstrap, the standalone kit, the test suite
   and the releases of the acceptance packages after each change of the
   compiler or the proof programs. Compare the obligations by ID.
4. Check proof generation, independent verification and the formal observers
   against the [native proof tasks](native-proof-tasks.md). Preserve signed
   Ofuda replay, rejection cases and the independent soundness audits.
5. What has not run is in the list of [open confirmations](#open-confirmations).

## Open confirmations

GitHub has built the complete programs from the seed, packed them and
unpacked them as an installation on macOS, Linux and Windows, the last two
on x86-64 and ARM64 (jobs `programs` at `b1a4049f4` and `windows-programs`
at `e4871a7b1`, both on January 1, 2027). Those commits still contained
Rust files that no job built, except `learn-legacy`.

The following checks still need confirmation. The Learn matrix now sends
the four pinned kernel checks to arm64 macOS and keeps the other 15 parts
on Ubuntu. The local checks of this matrix covered the YAML, the runner’s
list of parts and the platform-specific dependencies. The updated workflow
still needs a GitHub run.

The frozen build still needs a Windows port of the [minimizer’s worker channel](../toolchain/learn/minimize_command/lmin_channel.mkt)
and [checkpoint file handling](../toolchain/learn/big/posix.h).
The generated network code includes `netdb.h`, and the POSIX bindings
use `socketpair`, `fork`, `waitpid` and directory-relative file operations.
A Windows implementation must preserve child shutdown on interruption,
private saves and the permissions of a resumed checkpoint. Check the
[memory and interruption cases](../toolchain/learn/minimize_command/check.sh)
and [checkpoint controls](../examples/learn-minimize/scaling/big/checkpoint-check.sh)
on a Windows host before qualifying that build.

A separate build applied the four minimizer files from
[`9979acea7`](https://github.com/soramitsu/makoto/commit/9979acea71efb247dedf31d4912da93e794dadd80642f2bda922cb2d34661e8e)
to a private copy of the tested sources. Zig cross-linked the helper for
x86-64 and arm64 Windows. With the Windows API stand-in on macOS, an
unknown objective failed validation. A valid one returned `K0603` in
both human and JSON output and wrote no checkpoint because the worker
was unavailable. The POSIX helper passed all 307 cases in the 20 stage
groups, including interruption and resume.

A second private build based on `e65694dfd` ran a Makoto interpreter
worker over two anonymous pipes. Before writing a checkpoint,
the processes compare the Core, objective, input pool, report mode
and launcher lock state. The Windows bindings create private
checkpoints and read back their owner and access control list. Makoto
checks those permissions and the file identity again before replacement.

On arm64 macOS the POSIX helper and the Windows API stand-in each passed
307 cases in 20 groups. Seven missing-file refusals used the Windows
error text in temporary expectations. The recordings were unchanged.
Releasing the launcher lock and forcibly stopping the helper both ended
the observed worker. Each run resumed to the same bytes and permissions
as the uninterrupted 40-probe search. Five faulty worker replies or
exits produced no success report. Changing permissions during a search
blocked publication and preserved the existing file and its new mode.

The private macOS installation passed 394 cases in 22 groups. The build
reused the seed translation after comparing its entire input byte for
byte, then rebuilt the driver with the final helper digest and source
inventory. Substituting the frozen release helper in this installation
gave `K0101`, exit 3 and no checkpoint. Restoring the matching helper
replayed all 29 obligations and saved the search. Zig cross-linked the
helper and interruption test for x86-64 and arm64 Windows. The frozen
release is unchanged. Native Windows execution, including the owner
and access checks, remains open.

| Needed | What is open |
| --- | --- |
| GitHub | The workflows without `learn-legacy`, and the new or changed jobs and entries `learn-commands`, `generated-runs`, `general`, `replay`, `source-bundle-pasta`, `windows_images`, the tests of the library study scripts and the linked text step. In the last complete run (`2176adb6e`) 27 jobs failed, most of them in `package-parts`, `tool-checks` and the Linux and Windows release and service jobs. Later commits repair the causes that were found, and their runs had not finished on January 2 |
| A Windows computer | The private `learn-minimize` candidate with its installed driver (including interruption and checkpoint permissions), the learning commands without the `learn-legacy` runners, and a second look at the written instructions |
| Frame audit review | Independently review the [Makoto host report](../formal/lean/audit/S1/FRAME-REPLAY.md#measured-checks) and its source closure before admitting it |
| The signing key | Signed releases. The tests sign with keys that they make themselves |
| Release provider | [Independent qualification of the static OpenSSL provider](unix-services.md#build-a-provider) |
| Archived evidence that is not on this computer | Scripts that read the archived reconciliation packets, the signed image `7d46fe7a…` and the recorded S1 programs |

The table in `toolchain/tools/standard.mkt` keeps an older text of
[22 library modules](../toolchain/maintainer/standard-older.txt). Commit
`cbd18b117` kept them on purpose. A refresh in `c012559b2` replaced them, and
`source-big-bits-test.sh` and `source-linked-lemma-test.sh` stopped the
bootstrap. The older text and its pins were restored on January 2, 2027.

Some checks ended with the Rust program. Line coverage of the Rust tests
with its limit of 90 percent is gone, because there is no Rust code. The
comparisons of `itoa`, `sm3`, `http`, `sm4` and `num_bigint` with Rust
crates stay in their own repositories, and nothing here starts them.

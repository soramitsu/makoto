# Definition of done of the services profile: checklist

`kotowari/09-services.md` §7, item by item, with the check that decides it. A path in
`toolchain/package-tests` is a part of [its check](../../toolchain/package-tests/check.sh).
Run the part `NAME.sh` with `sh toolchain/package-tests/check.sh --program target/makoto/bin/kamotsu NAME`.
Its part `service-checklist`
checks that every test named here exists.

The [current measurements](../../docs/native-proof-tasks.md#services-profile-02)
cover Apple ARM64, Linux guests and Windows. A part that the host cannot run says
which prerequisite is missing. The fixtures are under
`toolchain/package-tests/fixtures`. The additional `settlement`
boundary test does not count towards the seven required packages.

`toolchain/package-tests/service-packages.sh`
exercises at least eight tests and 34 examples in the interpreter. All three packages have passed local
release, independent verification and a locked rebuild on Apple ARM64.

| # | Item (09 §7) | Decided by | Status |
| --- | --- | --- | --- |
| 1 | the toolchain builds from its snapshot and passes its checks, `toolchain/check-tools.sh`, `toolchain/commands/check.sh` and `toolchain/package-tests/check.sh` | [Build and check commands](../../README.md#unit-tests-and-line-coverage), before the change to Makoto the [warning-denied build and test commands](../../docs/native-proof-tasks.md#local-results-on-2026-12-13) | The [Apple ARM64 workspace run](../../docs/native-proof-tasks.md#host-contracts-and-configuration-on-2026-12-13) built with warnings denied and passed 2,124 tests with 138 ignored. Opt-in results are recorded separately. |
| 2 | Lean project builds for both preludes; forbidden-token check passes | `formal/lean/check.sh`, [host observation checks](../../formal/lean/audit/HostObservations.lean) | Both preludes built and replayed with Lean 4.30.0. The complete audit passed, including 160 reference goals, all nine host observations and the forbidden-token controls. |
| 3 | S2-22: the ch. 06 suite and `libraries/norito` keep byte-identical Core digests | `toolchain/package-tests/service-digests.sh` | All eight Core digests and 0.1 manifests matched. The test records the open specification question about drop elaboration. |
| 4a | `amount` checks, releases and verifies under `makoto-linear/4`, Lean hidden, nothing open | `toolchain/package-tests/service-packages.sh` | [502/502 replayed and verified](../../docs/native-proof-tasks.md#frontend-and-runtime-qualification) on Apple ARM64. The lock and all 504 release files matched on a clean locked rebuild. Two tests and 16 examples passed in the interpreter. |
| 4b | `split` likewise | `toolchain/package-tests/service-packages.sh`, `toolchain/package-tests/service-merge.sh` | 394/394 replayed and verified on Apple ARM64 using `cc-macos-arm64/1` without the host runtime. The locked rebuild matched byte for byte. |
| 4c | `sorted` likewise | `toolchain/package-tests/service-packages.sh` | [907/907 replayed and verified](../../docs/native-proof-tasks.md#frontend-and-runtime-qualification) on Apple ARM64. The locked rebuild matched. All three tests and 16 examples passed, including two examples of the derived clone method. |
| 4d | `router` likewise | `toolchain/package-tests/service-packages.sh` | [101/101 replayed and verified](../../docs/native-proof-tasks.md#frontend-and-runtime-qualification) on Apple ARM64. The locked rebuild matched byte for byte. Both tests and all four examples agreed with the interpreter. |
| 4e | `kvstore` likewise | `toolchain/package-tests/service-packages-store.sh`, `toolchain/package-tests/service-store.sh`, `toolchain/package-tests/service-store-history.sh`, `toolchain/package-tests/service-collision.sh`, `toolchain/package-tests/service-release-collections.sh` | [2,031/2,031 replayed](../../docs/native-proof-tasks.md#lookup-and-undo-in-the-linked-store) on Apple ARM64, including insertion, deletion, collision handling and rollback. All three tests and 34 linked examples passed in the interpreter. The standalone table release verified 1,617/1,617. |
| 4f | `fees` likewise | `toolchain/package-tests/service-packages.sh` | 151/151 and verified on Apple ARM64, including the per-charge waiver regression |
| 4g | `echo` likewise (`allow_partial = true`) | `toolchain/package-tests/service-packages-echo.sh`, `toolchain/package-tests/service-frame.sh`, `toolchain/package-tests/service-trace.sh` | [233/233 source obligations](../../docs/native-proof-tasks.md#echo-contract-review), 18/18 native cases, five loopback scenarios and a locked rebuild passed on Windows x86-64. All four review mutations were rejected. Finite histories are proved in the model. General correspondence with compiled executions remains open. |
| 4h | every rejection fixture refused at the stated point | `toolchain/package-tests/service-mutants.sh`, `toolchain/package-tests/service-sorted.sh`, `toolchain/package-tests/service-store.sh`, `toolchain/package-tests/service-echo-review.sh`, `toolchain/package-tests/service-packages-echo.sh`. Each change must find its text exactly once | A leading plus left four `amount` goals open. In the linked store, removing the reservation reopened the push precondition. Copying zero instead of the source byte reopened the prefix invariant. The overlapping loans in `split` reopened `disjoint` and blocked release. Fees overflow and a false split-payment claim were refused. A status-zero handler left only the router coercion postcondition open and blocked release. |
| 4i | every gate-level test refused at the stated point | `toolchain/package-tests/service-gate.sh`, `toolchain/package-tests/service-gate-reader.sh` | The [host contract, file and test world checks](../../docs/native-proof-tasks.md#host-contracts-and-mixed-profile-dependencies) bring the suite to 11 passing tests on Apple ARM64 with a [separate 0.1 reader](../../docs/native-proof-tasks.md#local-results-on-2026-12-13), including refusal of the 0.2 certificate at step 1. |
| 4j | every source fixture reaches its required acceptance or refusal point | `toolchain/package-tests/service-refused.sh`, `toolchain/package-tests/service-open.sh`, `toolchain/package-tests/service-open-more.sh`, `toolchain/package-tests/service-native.sh`, `toolchain/package-tests/service-traits.sh`, `toolchain/package-tests/service-snapshot.sh` | The [full fixture run](../../docs/native-proof-tasks.md#source-soundness-fixtures) passed 54/54 on Apple ARM64 including S2-10, S2-18b, S2-25, S2-32a and the four opt-in host tests. |
| 4k | every soundness fixture refused at the stated point (Core fixtures) | `toolchain/package-tests/service-core.sh` | All Core controls enabled |
| 4l | the three host recipes | the tests of 4a to 4k on an arm64 macOS host and on each Linux `/2` recipe host | Apple ARM64 passed. The [Linux workflow](../../.github/workflows/kamotsu-package-tests.yml) runs the acceptance, environment, TCP and release checks on both architectures. The full combined qualification remains open. |
| 5 | `test --native` agrees with the interpreter for seeds 0 to 15; `kvstore` under allocation failure at every index | `toolchain/package-tests/service-seeds.sh`, `toolchain/package-tests/service-seeds-linux.sh`, `toolchain/package-tests/service-sanitizers.sh`, `toolchain/package-tests/service-store-faults.sh` | All seven passed each of the 16 seeds on Apple ARM64 and in the ARM64 Linux guest. The latter ran `crates/kamotsu/tests/services_acceptance.rs::linux_native_seed_sweep` on toolchain `98e3abbb…2dbf8661`. All 112 comparisons matched with no skipped cases. The x86-64 sweep is enabled in CI. [The store](../../docs/native-proof-tasks.md#local-results-on-2026-12-13) ran the same 37 cases in both modes and passed all 12 allocation failure positions. The [demo](kvstore/README.md#check-the-failure-paths) also matched in the interpreter and both compiled modes on a clean run and at all 28 failure positions. |
| 6 | `test --native --sanitize` clean on every package | `toolchain/package-tests/service-sanitizers.sh` | All seven passed ASan and TSan on Apple ARM64. Both sanitizer builds of `kvstore` ran three tests and 34 examples without skips. |
| 7 | two release builds of `echo` byte-identical on each Linux recipe | `toolchain/package-tests/service-packages-echo.sh`, [signed replay](#linux-reproduction) | Both Linux `/2` recipes reproduced the lock, executable, Ofuda and all 233 witnesses with frozen toolchain `a4436ba8…8714ab3f`. The Debian guests used native ARM64 execution and Rosetta for the x86-64 tools and executables. Each test-signed release passed independent verification, 559 wire controls and two rounds of loopback checks. |
| 8 | AGENTS.md native-proof qualification of every trusted-component change | the qualification of each trusted lane (L6, L8, L10a, L10b) | Partial. [Focused checks](../../docs/native-proof-soundness.md) passed for the wire format, emitted carrier defaults and trait statements. Full qualification of the combined compiler remains open. |
| 9 | every library that called a host operation migrated off `uses io` and passes `kamotsu check` | [Pinned library release check](../../scripts/check-services-libraries.py) | [All eight direct callers](../../docs/native-proof-tasks.md#library-host-effects) have pinned services exports. The [client, peer and configuration](../../docs/native-proof-tasks.md#linked-contract-models-on-2026-12-18) replayed 61,089/61,089 obligations under `makoto-linear/4`. All 197 formerly open IDs passed. The three roots share 182 pinned pure algorithms covering all admissible inputs. Their receipts contain 555 model proofs and no finite contracts. Host calls use the specific 0.2 effects. Makoto 0.2 charges `alloc` to the caller for `scratch_bytes`. The releases are unreviewed S0 rehearsals. The separate [closed-test run](../../docs/native-proof-tasks.md#linked-closed-tests-on-2026-12-17) replays 58,074 linked obligations under `makoto-linear/5`. The [arithmetic and BLAKE2 trial](../../docs/native-proof-tasks.md#linked-arithmetic-and-blake2-on-2026-12-16) recovered ten original assertions across all three exports. The isolated RS16 and BLAKE2 releases verified 600 and 1,168 goals respectively. The [committee and reader changes](../../docs/native-proof-tasks.md#committee-certificates-and-streamed-blocks-on-2026-12-16) recovered 16 shared assertions. The isolated certificate and record releases verified 328 and 2,980 obligations respectively. The [client request changes](../../docs/native-proof-tasks.md#client-requests-and-long-http-headers-on-2026-12-16) recovered five original assertions. The isolated row comparison verified 263 obligations and reproduced 266 files. No previously proved ID reopened. All public functions have paired examples. [The earlier seven services exports](../../libraries/README.md#exporting-a-services-library) replayed 14,851 obligations, ran 602 cases in the interpreter and three native modes, and reproduced 14,872 files including locks. Counts include linked dependencies per export. [SM3 and Keccak](../../docs/native-proof-tasks.md#sm3-keccak-blake2-and-transfers-on-2026-12-15) verified 555 obligations and reproduced 561 files. [Hex, HTTP, ChaCha20 and SM4](../../docs/native-proof-tasks.md#hex-http-chacha20-and-sm4-on-2026-12-15) verified 1,021 obligations and reproduced 1,033 files. The [decimal writer](../../docs/native-proof-tasks.md#exact-decimal-formatting-and-linked-examples-on-2026-12-15) verifies all 420 goals. [Signed arithmetic](../../docs/native-proof-tasks.md#signed-lengths-and-erasure-coding-on-2026-12-13) replays all 531 obligations in both slice domains. |
| 10 | framework packages meet §5 | `soramitsu/makoto-tokio`, `soramitsu/makoto-actix-web`, `soramitsu/makoto-serde-json` | [In-tree releases](../../docs/native-proof-tasks.md#services-frameworks-and-linux-on-2026-12-20) replayed 10,044 linked obligations and reproduced 10,053 files on Apple and Linux ARM64. All 16 Tokio interpreter seeds passed on both. The [native applications](../../scripts/check-services-frameworks.py) passed 7,575 JSON records, a 10,000-task stress run and 90 HTTP checks on Apple ARM64. The two Linux targets passed JSON and the [supplementary glibc tests](#linux-reproduction). [Apple ARM64 native examples](../../docs/services-native-examples.md) matched all 821 linked cases in the interpreter, checked native execution, ASan and TSan. The static Linux TLS builds, full Linux native comparison, generic Rust writer parity on 146 documents, general §5 proofs and full target qualification remain open. |
| 11 | X-1: export headers byte-identical to 0.1; C and Rust callers link and run | `toolchain/package-tests/service-export.sh`, `toolchain/package-tests/service-export-string.sh`; C caller: `toolchain/commands/tests/compiler.sh` | export package runs now; the Norito string header baseline uses the [patched release export](../../docs/native-proof-tasks.md#frontend-and-runtime-qualification); Rust caller passes for both export names in `crates/makotoc/tests/services_export.rs::x1_rust_caller_links_both_library_names` |
| 12 | host-contract conformance suite on the three recipes | [Runtime harness](../../crates/makoto-cgen/tests/runtime/run.sh) with `MAKOTO_BLST_PREFIX` set | Apple ARM64 and both Linux guests passed the host contracts in thread and task modes, plain, ASan with UBSan, and TSan, including TLS and BLS. Linux used glibc. ARM64 ran the [full harness](../../crates/makoto-cgen/tests/runtime/linux-contracts.sh), and QEMU ran the cross-compiled x86-64 contract binaries. Both architectures passed the [separate static scheduler checks](../../crates/makoto-cgen/tests/runtime/linux-musl.sh) with musl and mimalloc. The sanitizer results cover the runtime harness only. |
| 13 | Proof economy, including selective search after edits and identical release evidence | [Cache results](../../docs/native-proof-tasks.md#reusing-evidence-after-edits) | All seven measured. One test edit required 2 searches for 502 goals in `amount`, 2 for 151 in `fees`, 9 for 394 in `split`, 1 for 142 in `echo`, 1 for 101 in `router`, 7 for 907 in `sorted` and 4 for 2,023 in the December 13 version of `kvstore`. Every unchanged check used zero searches. Warm rebuilds and fresh rebuilds after edits matched their respective releases byte for byte. |
| 14 | wording rules of ch. 00 §3 and ch. 05 §11.5 | `toolchain/package-tests/service-wording.sh` | The [status checks](../../toolchain/package-tests/service-wording.sh) passed for partial, total and refused entries. [User guidance](../../README.md#trying-the-02-services-profile) and [CLI notes](../../crates/kamotsu/NOTES.md#messages-and-exit-status) cover the scope of the guarantee. |

Proposed fixtures beyond 09 §4 (each listed as a spec addition in the lane report):
S2-33 to S2-42 (source, `tests/fixtures/services/`), S2-43a, S2-43b and S2-44 (Core,
`services_core.rs`).

## Linux reproduction

Run these checks on each Linux architecture with the [workflow dependencies](../../.github/workflows/kamotsu-package-tests.yml).
The part `service-packages-echo` builds in two fresh directories. The Python check uses a temporary
review key and rebuilds from the first lock with the witness cache disabled.
Omit `--package echo` to include all seven services and the gate fixture.

```sh
sh toolchain/bootstrap.sh --snapshot
CC=musl-gcc sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
sh toolchain/package-tests/check.sh --program target/makoto/bin/kamotsu service-packages-echo
/usr/bin/python3 -B scripts/check-services-linux.py --package echo --observer target/makoto/bin/makotoc
sh toolchain/check-tools.sh target/toolchain/makoto-seed recipe
sh toolchain/recipe/check.sh target/toolchain/makoto-seed directory   # the measured static runtime
bash crates/makoto-cgen/tests/runtime/linux-musl.sh
bash crates/makoto-cgen/tests/runtime/linux-contracts.sh
```

The measured static runtime test compares two builds and checks that a directory
opens successfully in mode 7, a final symlink returns `-ELOOP`, and an ordinary
file returns `-ENOTDIR`. The glibc harness verifies the [provider archives](../../crates/makoto-cgen/src/recipe/windows/providers.json)
before building blst and, on systems with OpenSSL older than 3.5, OpenSSL.
For an offline run, set `MAKOTO_BLST_ARCHIVE` and `MAKOTO_OPENSSL_ARCHIVE` to the downloaded files.
An explicit `MAKOTO_OPENSSL_PREFIX` takes priority over the archive, which in turn
takes priority over a system OpenSSL installation.

Both Linux guests replayed the JSON application's 2,512 obligations. Its native
output matched 7,575 records across 1,259 documents, including 806 accepted and
453 refused. Run `/usr/bin/python3 -B scripts/check-services-frameworks.py --conformance --package serde_json`
after building Kamotsu to repeat that comparison.

The original [service writer comparison](../../docs/native-proof-tasks.md#services-frameworks-and-linux-on-2026-12-20)
used the pinned Kasumi and Niue Payments sources on Apple ARM64.
Parsing agreed on all 1,259 documents. The generic Rust writers
accepted some inputs rejected by Makoto's duplicate-key and numeric
checks. The self-hosted `python3.12 -IB scripts/check-services-json.py --require-parity`
reproduces the 266 differences on 146 distinct documents and exits with status 1.

With `kamotsu build`, both guests replayed all 1,849 obligations for the Tokio
synchronization application, then stopped before linking with `K0102` and `C0712`. The linked
socket module uses TLS. The [static Linux recipe](../../crates/makoto-cgen/src/recipe/linux/services.rs)
accepts only the embedded runtime and cannot include an installed OpenSSL archive.
The same dependency is present in Actix Web.

The [supplementary glibc check](../../scripts/check-services-glibc.py) builds
checked C with the in-tree scheduler, system allocator and OpenSSL. In the
ARM64 Linux guest, Tokio joined 10,000 tasks, delivered 32,000 channel messages
in order and returned all 1,000 one-shot replies. Actix Web passed 90 HTTP cases.
The x86-64 Linux smoke test ran the same applications under Rosetta using C emitted
on macOS. These runs do not qualify the static `/2` release recipe.

```sh
CC=musl-gcc sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
/usr/bin/python3 -B scripts/check-services-glibc.py
```

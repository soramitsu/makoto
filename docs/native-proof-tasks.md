# Native source proof tasks

The compiler uses the embedded Makoto arithmetic witness checker for ordinary source
verification. Checking, emitting code, building and running require complete replay and
an empty assumption ledger. For packages using the Lean profile, the compiler sends
the remaining obligations to `saniwa/0.1` after native replay. If the embedded
checker cannot admit the definitions, Lean checks the entire regenerated package.
An unlocked package without a profile uses the embedded checker. Release packaging keeps
its selected profile and records the evidence for independent verification. The ARM64
instruction and refinement proofs in `formal/native` have their own Lean dependencies.

## Handoff checklist

- [x] Require compiler proof replay before ordinary check, emission, build, run and test. Verify all seven acceptance packages with Lean hidden and reject false contracts, unsafe operations, unproven dependencies and unused assumptions before execution or publication.
- [x] Implement native proof production, independent replay, locked releases and profile selection for new packages.
- [x] Reject a changed witness even after recomputing its digest. Enforce the package policy, artifact digest, and executable reproduction in the native verification path.
- [x] Check arithmetic, fixed-width operations, sequence reads and updates, scoped quantifiers, option contracts and signed division against positive and negative cases.
- [x] Admit the recursive unsigned list sum only after checking its actual domain, body, arguments, default, and decreasing measure. Exercise mutations to each condition.
- [x] Qualify every acceptance package through a Lean-free release, independent verification, locked rebuild and its deliberate source mutation.
- [x] Smoke-test the locally packaged ARM64 macOS installer in a fresh home. Create and certify the starter, then independently replay all 28 transfer obligations using the installed binary with Lean, Lake and elan absent.
- [x] Check guarded integer countdowns in both validated Core and the regenerated declaration, including the right-hand side of each local binding. This admits 16 of the 26 recursive definitions in the Norito source closure.
- [x] Extend recursion checks to interval measures such as `end - start`. Six pinned declarations use this form, including `sha2::zeroed`. Check every path and the actual integer-to-natural termination measure.
- [x] Cover the other four recursion cases. Resolve the scoped decrement alias in `frame::word`, establish strict decrease for the division by 128 in `payload::groups` and `payload::var_bytes`, and verify the list-length measure in `literal::crc`.
- [x] Replay every obligation on both immutable Norito revisions. The signed package passed 2,747/2,747 and the catalogue pin passed 2,791/2,791 with Lean and elan outside the tool search path.
- [x] Pass full policy checks, release, separate replay and locked reproduction on both signed Norito revisions (2,747 and 2,804 obligations). Reject the modified witness, incorrect frame alignment and wrong text write destination.
- [x] Independently replay the updated signed release with the native and Lean verifiers, then compare every original source proposition, identifier and status. All 2,804 ordered obligations matched. The seven acceptance packages also matched on all 317 obligations across fourteen releases. [Paired verification](../formal/lean/audit/NativeProof/cross_profile.py)
- [ ] Independently establish soundness of the trusted goal translation, recursive schemas, witness kernel and its interpreter against the source logic. [Independent audit and remaining correspondence proofs](native-proof-soundness.md)
- [x] Run the scalar and paired-input pointwise mixing benchmarks through `--prove-result` with the native checker. The two public runs checked 34/34 and 39/39 goals and compared 65,535 output words with Rust. Changing the last multiplier, input index or loop increment reopened the prefix obligation in both variants. [Runner and commands](../examples/norito/benchmark/README.md)
- [x] Qualify both public typed Norito benchmarks with `makoto-linear/2`. Checked and release runs on signed Norito `00df9543`, SHA-2 `cd075577` and SIMD UTF-8 `09845600` replayed all 2,838 String obligations and all 2,845 Receipt obligations with an absent Elan home. Returning 1 on a failed String write and returning 1 for an empty prepared Receipt batch each left the changed postcondition open. The historical `cf2f34d6` String runner reproduced its archived executable, SHA-256 `5608736b3e351b362fde0dac316b3a5bd5a7648d5f92d7faebdada26df708e4d`. [String benchmark](../examples/norito/benchmark/typed.md) · [Receipt benchmark](../examples/norito/benchmark/typed_batch.md)
- [x] Inventory the separate ARM64 qualification proofs and their use of Lean. The [qualification inventory](arm64-qualification-inventory.md) identifies the per-entry, whole-image, release and benchmark checkers and their retained evidence.

### Remaining source-soundness work

The package release and installer gates are complete. The open assurance item concerns arbitrary source goals. The independent audit describes each proved statement and the assumptions it still needs. [Audit and reproduction commands](native-proof-soundness.md#open-correspondence-obligations)

| Area | Starting point for the next change |
| --- | --- |
| Regenerated source goals | Draft collection, duplicate refusal and statement inputs pass the independent [goal inventory proof](../formal/lean/audit/NativeProof/GoalInventory.lean). Assertion snapshots and guarded joins have a [branch proof](../formal/lean/audit/NativeProof/BranchGoal.lean). The [loop proof](../formal/lean/audit/NativeProof/LoopGoal.lean) checks clause order, both guards and ranking. Connect statement evaluation, binder types, definitions and the facts used at a loop cut to source semantics. Test changes against an original goal and a deliberately false one. [Ukehi](../crates/ukehi/src/enumerate.rs) |
| Translation rules | Connect each rule’s production term matcher to a proved source implication. Revision `00df9543` used 42 top-level selectors. It chose `direct` for 1,185 witnesses, `contextual` for 444, and `bounds` for 368. The Ofuda and evidence objects identify the exact goal and rule. [Rule dispatch](../crates/kamotsu/src/native_proof/mod.rs) |
| Recursive declarations | The [Core projection](../formal/lean/audit/NativeProof/CountdownProjection.lean) and [emitted traversal](../formal/lean/audit/NativeProof/CountdownEmitted.lean) preserve their recursive call occurrences. [Measure selection](../formal/lean/audit/NativeProof/CountdownMeasure.lean) connects the checked single rank to the original formals. Relate the typed symbol keys and guard interpretations at those occurrences to the emitted equations, then connect each recursive domain and return schema. [Countdown admission](../crates/ukehi/src/countdown.rs) |
| Runtime correspondence | Keep the exact Core digest, typed decoder, host adapter and interpreter proofs in agreement. The optional audit exercises both successful execution and refusals. [Kernel audit](../formal/lean/audit/NativeProof/core_witness.py) |

### Signed Norito qualification

Signed Norito `00df9543`, with SHA-2 `cd075577` and SIMD UTF-8 `09845600`, passed all 2,804 source obligations across 409 source files. Independent Lean-profile and native-profile verification regenerated identical Core and source goals with an empty assumption ledger. The frozen native compiler (`3b226f23…b2495b`, Kamotsu) reproduced all 2,807 files in its locked release. The released library Core is `sha256:f578fa16548253868a9e55483144320685cb8c29185eaa7d3a96c55f2ba6c79b`. The public catalogue update depends on publication of the signed SHA-2 revision. Its predecessor lacks the declaration examples required by the public-function admission check. [Optimized ARM64 evidence](../formal/native/README.md#optimized-release-qualification)

The installer build `8c868ef3…d0068` independently reproduced the updated signed library and its 2,804 evidence objects, certificate and lock. Rehashing a false witness, changing frame alignment and moving the text write each failed the regression. The example also passed release, independent replay of 2,814 witnesses and execution. Its verifier reproduced the ARM64 executable `4c6447d06ecadf217298edb5717e60799b8bec5989306622e585c398b8894d48`. The library Ofuda was `40fe2308f7c05a9bbe00083631de454e4152d71a1458c4fdbe38a560636d8e31` and the example Ofuda was `0cee0dfd4cab1da5d3daea9b0c54aa3a957d348835fa98daaa1fd9a5e9f0a8f0`.

The `makoto-linear/2` build with the audited Core digest check and the binder-name fix, `8c868ef3a8bfc01b0b98a42e43cbc6f6588a36bcd0823a152cdf21b00a5d0068`, passed the complete signed release regression, including both verification processes, the locked rebuild and all three mutations. It also replayed the 2,791-obligation catalogue and all 317 obligations in the seven acceptance packages. Each acceptance release, locked rebuild and negative source control passed. The signed binary example released with 2,757 witnesses and its independent verifier reproduced the executable. Its Ofuda digest was `7cbf1affeb0cd93988a2d905929be1a11fb5f116c253ff7d18a831f27e531f12`. All 2,757 goal IDs, proposition digests and replay statuses matched the build before the binder fix. All 2,791 catalogue obligation records also matched.

All 26 recursive declarations and all 2,747 obligations at the earlier signed Norito revision `5d44e692` passed native replay. The complete run includes the linked SHA-2 and SIMD UTF-8 code and every source example and assertion. Advancing a map entry to the key’s end instead of the value’s end left `collections::next_entry#s38.postcondition.1` open. Reading a signed byte as unsigned left `payload::read_signed#s19.postcondition.1` open.

- [x] Replay the prefix reader and writer and both array-reader returns. The signed prefix routines replayed 29/29 and 51/51. Returning zero after decoding or storing zero for the terminal quotient reopened the corresponding successful return.
- [x] Replay all 32 obligations for `payload::write_array`. Changing the length header from 1 to 2 left its loop invariant open.
- [x] Replay `payload::put_tagged`. Moving its tag store one byte forward into the prefix reopened its successful return.
- [x] Replay the backpatch invariant and successful return of `payload::finish_field`, including the overlapping copy and zero-shift paths.
- [x] Replay the signed malformed-frame, streamed-header, literal CRC and text assertions.
- [x] Replay all seven obligations comparing prepared and in-place frames. Changing the second payload byte from 9 to 8 reopened the buffer equality.
- [x] Replay the successful return of `frame::write_frame`. The checker verifies the shift between the payload and frame checksum intervals, the bytes copied at each offset and the preserved bytes outside the frame.
- [x] Confirm complete linked SHA-2, SIMD UTF-8 and collection coverage in the full signed package run, including the map-entry boundary assertions.
- [x] Qualify both signed revisions with `cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored`. Each test exports its three pinned source repositories and checks the inventory and all obligations, verifies the released Ofuda in separate processes before and after a byte-for-byte locked rebuild, and exercises evidence and source mutations.

## Compiler admission and native execution

- Ordinary compiler commands enforce public specification and example requirements, proof-kernel restrictions, capability ceilings and the requested assurance stage across the linked source packages. [Compiler admission](../crates/kamotsu/src/compiler.rs) · [CLI regressions](../crates/makotoc/tests/cli.rs)
- `read_byte` is verified for every byte or EOF response. Call-scoped scratch buffers start with their exact zero-filled contents. Native certificates record the corresponding input-progress and storage assumptions for packages that use them. `os_wipe` has a compiler-owned byte-store implementation. [Input checks](../crates/kamotsu/tests/binary_input.rs) · [Scratch and wipe checks](../crates/kamotsu/tests/host.rs)
- External file, socket, TLS and crypto operations still require effect contracts and a native runtime covered by the artifact guarantee. The compiler identifies and refuses those operations during goal generation. [Host ABI](../crates/makoto-core/src/host.rs)
- Eligible pointwise loops can execute across cores after source proof replay, dependency analysis and runtime range checks. Lean checks chunk coverage, preservation of read values, the pointwise output contract for every worker order, the worker's unsigned chunk arithmetic and the byte-distance comparison used to rule out overlapping writes across iterations. The S0 recognizer and machine-code translation remain trusted. [Checked-map theorem](../formal/lean/audit/ParallelMap.lean) · [Guard and schedule proofs](../formal/lean/Makoto/NativeLoops.lean) · [Chunk arithmetic proof](../formal/lean/audit/ParallelChunkWords.lean) · [End-to-end native test](../crates/kamotsu/tests/parallel_loops.rs)

- The Darwin ARM64 Norito streaming proofs cover the protocol-default and bounded header, the arbitrary-seed CRC range with its generated source specification, and bounded field backpatch execution. The benchmark results and per-image inventories identify the exact binaries and outstanding native obligations. [Norito release proofs](../formal/native/README.md) · [Prevalidated string measurements](../examples/norito/benchmark/typed.md)

## Acceptance fixtures

Cross-checkout witness reuse is exercised by `cargo test --locked --offline -p kamotsu --test shared_witnesses` on arm64 macOS. A warm native release of `transfer` replayed all 28 obligations with zero searches and reproduced the cold release bytes. [Two-checkout measurements](design/kamotsu-package-management.md#transfer-release-in-two-checkouts)

| Package | Obligations | Deliberate mutation |
| --- | ---: | --- |
| transfer | 28 | Remove the credit overflow guard |
| mask | 11 | Replace XOR with OR |
| fill | 54 | Write one element past the requested range |
| codec | 52 | Swap the byte positions in the decoder |
| divrem | 42 | Remove the signed minimum divided by minus one guard |
| search | 53 | Stall an iteration of binary search |
| ledger | 77 | Credit one extra unit |

All seven packages release and independently verify with native proofs, covering 317 of 317 obligations. The integration tests run in disposable package directories with an absent
`ELAN_HOME`. On the supported Apple silicon build host they verify executable artifacts.
Other hosts use the library artifact where the executable build recipe is unavailable.
[Native release tests](../crates/kamotsu/tests/native_proofs.rs)

The legacy Lean codec profile also replayed all 52 goals. Independent verification
accepted the artifact before and after a locked rebuild. Swapping the decoder's
byte positions left its postcondition open and prevented release.

## Linked Norito coverage

Coverage replays each actual witness. The JSON report records the selected translation for each accepted obligation and the first refusal for each open obligation.
Native compiler acceptance requires both base admission and complete replay. The checker
replayed **2,747 of 2,747 obligations** on the signed Norito revision
`5d44e69281dcc1b52056e0fe1913ba0489f5c8ad`, source tree
`sha256:96f72271f72daf68df85f85274468884a716c06266a41fbafa200ba87a462f23`. All 26 recursive declarations pass admission.
Ten independent source mutations to the interval, alias, quotient and sequence
measures each caused the changed declaration to be refused. The native coverage report SHA-256 was `f1cda518a3bde6362b0afddc1993d5923b4bb3954ade317e9b7ba08e19932cf4`. The binary in `examples/norito` has ten additional entry-point obligations.

Targeted native replay subsequently accepted all 94 `sha2::compress` obligations, all 82 `sha512::compress` obligations and all 60 `simdutf8::utf8_words` obligations. The selected `sha512::finalize` run accepted all 34 obligations, including the postcondition relating the loop's eight-word state to the specified final state. The separate SIMD UTF-8 package subsequently proved all 305 obligations and independently verified the released artifact, including all 148 for `valid_utf8`. Its locked rebuild reproduced all 305 witness files, the lock, the Ofuda and the library artifact byte for byte. Changing the three-byte lead to require three continuation bytes left `s43.postcondition.7` and `s78.invariant_entry.8` open. Both payload digit lemmas passed in full, with 34 obligations for `append_digit` and 20 for `digits_le`. Incrementing the recursive quotient left `digits_le#s4.assert.1` open. Swapping the high and low length words left `sha512::finalize#s51.postcondition.3` open. Use a disposable package copy for selected-item runs because `prove` updates its lock.

The signed `literal::prefix_crc` item replayed all 40 obligations. Changing the input byte shift from 8 to 7 left the inner loop entry invariant at statement 12 open.

## Current Norito library pin

Standalone native coverage replayed **2,791 of 2,791 obligations** for revision
`cf2f34d629a25e3f4bf0e9151d8e8cd38c62d571`. All linked definitions passed admission.
Native replay accepted every source goal. The catalogue’s separate public-example policy is described below.
The linked source tree was
`sha256:72939f75202fbaece2d6c4f98a87645c2293f4db9bffef732dba587b80903ae2`.
The run used disposable Git exports of the pinned Norito revision, SHA-2 revision
`b6d8dbc248bc61a219b3a70238fa664677696983` and SIMD UTF-8 revision
`09845600b07faa44e04d6ef9d793fef046bf02f1`.

To compare this source inventory and compiler Core with a relocated exact-pin bundle,
run `cargo test --release --locked --offline -p kamotsu --test source_bundles -- --ignored --nocapture`
with the three repositories available under `libraries/`. The package-management
qualification records the bundle's lock digest and the independent Git archive comparison.
[Relocated Norito source bundle](design/kamotsu-package-management.md#relocated-norito-source-bundle)

The frozen Kamotsu build was
`sha256:38c6dc2033b7b66dd40e6703627106b9727d570fc600bcce05aff54f0e261f16`.
The native coverage command regenerates the goals without indexing Lean proof scripts.
Native release and verification still bind those files as part of the source inventory.
The per-goal report SHA-256 was `9a5878d1a331e575cb6ca8f66fc33e6b2ffdaacf34afd2a2f9f0b2bf75f5f4d5`.

A later item-level run on the same pin proved all 12 obligations for
`text::write`, including the return postcondition. Changing the text copy
destination from the first byte after the length prefix to the start of the
prefix left exactly `text::write#s35.postcondition.1` open. Both runs used
build `sha256:de9910dfccd3088ec62871e8c387318b5cc2711028935411af3156c193e3279b`
with Lean and elan outside the tool search path.

A separate guarded read-equality run proved 84 of 85 obligations for
`frame::write_header`. It recovered `#s40.invariant_entry.5` from the previous
item run. Moving the flag write from index 39 to `start` left that invariant
open. The binary also proved `frame::write_word#s1.invariant_preserved.3`.
Moving each word store one slot past its intended destination left this
outside-write invariant open. These item runs used build
`sha256:e4292c026a5a2e49299db8c49b46e2d805f32ceabc487ca74d09bf80b9ea8e23`.

The checked byte-store and recurrence build
`sha256:f9b6eed30326a7a9d52f8967a64a80df990b2f4841f59da9de786681a4b8cb4b`
proved all **85** `frame::write_header`, **35** `frame::write_word` and
**19** `frame::crc64_xz` obligations on that same source tree with Lean hidden.
Moving each byte store one slot forward reopened both byte-content loop
invariants and an index bound. Flipping an extra bit when adding a byte to
the checksum left exactly `frame::crc64_xz#s3.invariant_preserved.2` open.
An earlier build also rejected changing the header’s fixed-layout flag to 1
and changing the word model’s byte shift from eight bits to seven.

Build `sha256:7cff69ca977b72df67ba1a9c91e91778156281bcbdd0a9136101240e846aa955`
proved all **36** `frame::inspect_header_bounded`, **21** `frame::seal_frame`
and **10** `payload::write_wide` obligations. Allowing flag 3 in place of 2
reopened both the rejected-header and successful-header postconditions.
Flipping one checksum bit before sealing reopened both successful-return
postconditions. Overlapping the high and low word stores by one byte left
exactly `payload::write_wide#s11.postcondition.1` open. On the same source
tree, reversing the padding-byte check reduced `frame::open_frame` from
**16/16** to **14/16** in build
`sha256:7ce05dfd4a596fd2b442746237c9b8bf6b76357c8850d6b9e3469868b44758ae`.

Build `sha256:5236fb4a595d343a8ed08403a08273b3b9c95eb666645d5956a282e3e37d018e`
proved **27/28** `payload::finish_field` obligations, including the shifted
copy invariant. XORing its stored byte with one reopened that invariant and
left the successful return open, for **26/28** proved.

Build `sha256:92c8d63888669ddc9ac6c8b425af3906e9bbc10823119a9172b78d259fc2cb7e`
proved **6/6** `payload::put_tagged` obligations. Moving the tag store from
`at` to `at + 1` overwrote a prefix byte and left the successful postcondition
open, with **6/7** proved.

Build `sha256:5a0d5e8b754ad6045dbb819aa9861ccfe4a1af9beefd823fa1a576a484686bee`
proved **28/28** `payload::finish_field` obligations. The same XOR mutation
left precisely the shifted-copy invariant open, with **27/28** proved.
Returning one byte beyond the actual end left precisely the successful
postcondition open, with **28/29** proved.

### Installed toolchain measurement

Distribution `0.1.0-proof-compiler.3` uses `makoto-linear/3`. Its build is
`sha256:7fed1ca09a40fa7146a59b7845fb1c637226d77858f78f91233194634bffcfb1`.
On ARM64 macOS, the installed compiler checked all seven acceptance fixtures
(317 obligations) and the parallel-map executable (63). Each package passed
separate verification before and after a byte-identical locked rebuild. The
installed map executable invokes `dispatch_apply_f`. Both timed mixing variants
also ran with Lean and elan absent and an empty evidence cache. The compiler
replayed all 34 scalar and all 39 paired-input obligations while emitting Core
and C. The resulting workers matched all 65,535 words from serial Makoto and Rust.
[Benchmark commands](../examples/norito/benchmark/README.md#single-core-and-automatic-parallel-execution)

The independent dispatch audit links the production grain and C callback arguments
to a partition of the input. Its theorem preserves the scalar output contract for
all callback orders under the checked memory-range conditions and synchronous
dispatch semantics. Reproduce it with `python3 formal/lean/audit/parallel_dispatch.py`
after building the Lean library. [Dispatch proof](../formal/lean/audit/ParallelDispatch.lean)

The Apple silicon installer archive with SHA-256 `7b9436fd4b074a5194ea3805aa24f9a8ad0fa0b9b1e561e9d1b665db31699903` contains compiler build `474380aa3b3795914055f452ad096651728113b34f17cbeefc563ba98cc4bd8b`. In a fresh home without Elan, Lean or Lake, its installed binaries checked and ran the starter and released a package with no manifest profile. That package passed independent verification and a locked rebuild. The installed compiler also checked the scalar and paired map programs (34 and 39 obligations) and rejected a changed multiplier.

The earlier locally built Apple silicon archive with SHA-256 `0f19d32adabdc43cc5c20a298701a8394ee85bac93767f9ff9725ac26122bd76` passed the real installer’s `--from-dir` path in a fresh home. With the proof tool search path limited to `/usr/bin:/bin`, its default starter completed `check`, `run`, native release and separate verification. The starter’s Ofuda selected `makoto-linear/2`. The same installed build released a disposable copy of `transfer` and the verifier replayed all 28 stored proof objects with the evidence cache disabled.

#### Earlier packaged compiler

The ARM64 macOS compiler in `0.1.0-proof-compiler.2` reports build
`sha256:751f006cefced96fa5a3c36d8d112d4025036e1a8c0d3933335e7938f5736156`.
With Lean hidden and the evidence cache disabled, ordinary `check` replayed all
**2,804** obligations for the corrected local Norito library using
`makoto-linear/2`. Ordinary `build` replayed all **2,814** for the binary
and the executable decoded its 51-byte frame. The same compiler replayed the
seven acceptance packages (317 goals) and the parallel map (63 goals).
Removing one addition from the map left its loop invariant open and stopped
code generation. Version 2 checks the derivation fields specified in
[Appendix A3](../kotowari/A3-native-linear.md).

Independent verification accepted the corrected library's Ofuda
`f405711c695621abefe5ca650bc418a830f6bbdd68880f671451cf8becde53e3`
before and after a locked rebuild. The rebuild reproduced the library artifact,
the certificate, the lock and all 2,804 evidence files byte for byte. The parallel
map also reproduced its 63 evidence files and executable, which imports
`dispatch_apply_f` and returns success.

The ARM64 macOS archive in distribution `0.1.0-proof-compiler.1` reported build
`sha256:ace440b3a19511a111da72da01f8583d9d973a548d569d86c5089385a3160e7c`.
It replayed **2,451 of 2,791 obligations** for the same catalogue pin and source tree,
with **340 obligations open** and all recursive definitions admitted. The packaged build
uses an earlier frozen solver snapshot than the source-tree measurement above.

The installed `makotoc obligations` enumerated all 2,791 goals. `kamotsu explain`
reported the first open goal, `sha2::rotr#d.spec_wf.2`, and `kamotsu audit` passed with
the legacy Lean sidecars present. The commands preserved the package lock. The native
coverage report SHA-256 was `cb860778d363352e186657f6adc4038b730ad715035ed590dd3e35b6be0d6596`.

With the corrected local Norito and SHA-2 sources, this same installed compiler
passed ordinary `kamotsu check` for all 2,804 obligations. It replayed 2,464
natively and 340 with Lean, preserving all three package locks. The SHA-512
padding proof unfolds the prefix model used by the current implementation.

### Local library examples

The corrected local package passed a native release and independent verification of **2,804/2,804** obligations. The binary built against it passed **2,814/2,814**. The verifier reproduced the executable byte for byte, and it printed `Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` Both releases used the `makoto-linear/2` build `c064d7ee6451cb9457f1346dff15b8a3334ad9f14a0955ecae7f8022c6ed6a4e` with the evidence cache disabled and Lean and elan outside the search path. The released Ofuda digests were `ca3879f425955c8148fd7a1545a672f704dc3882125fd4d96cbccde42d658fca` for the library and `647bf072a5f4b4681941c5be9e45bdbd2d7c37c025a2010fbf36f487f45ddc10` for the example. Follow the release and verification commands below with a disposable copy of the corrected sources.

The earlier archived Lean compiler (`acf10288…30542`) has the same Core, definitions, source tree and obligation IDs for `5d44e692`. It generated 1,731 different proposition digests. For example, its `sha2::update#s3.div_zero.1` hypothesis bounds the input byte slice at 65,535, while the newer compiler uses 67,108,864. The paired native/Lean qualification above checks the same propositions on the updated signed revision.

#### Earlier mixed-profile measurements

The catalogue pins lack both required examples for `frame::inspect_header_bounded`,
`frame::extend_crc_range` and `sha512::update_prefix`. The local Norito and SHA-2
working copies supply these pairs. All 13 new obligations replayed natively with Lean
hidden. The catalogue still identifies the immutable revisions measured above.
The local working copies also update the Lean scripts for the streamed-header, CRC and
SHA-512 prefix obligations. The compiler's audited Lean base replayed serialized proofs
for the 11 migrated goals left open by build
`sha256:e0f99e3fd6b92fbb7fb4bef7b89e1cc0a57949e01655503d60b13793949f50e0`.

Ordinary compilation of the corrected local library accepted **all 2,804 obligations**.
Build `41d0e3b296fbedd7a61cc4632b87bf482554610a4aa895187a71543ba6adf4b5`
replayed 2,787 with the embedded checker and 17 with Lean 4.30.0. The run started
in a fresh package directory with the evidence cache disabled. It checked 153 functions,
86 specification functions, two lemmas and 172 examples. The existing lock retained
its original bytes. Core SHA-256 was `f578fa16548253868a9e55483144320685cb8c29185eaa7d3a96c55f2ba6c79b`.
Reproduce from the checkout containing the corrected Norito and SHA-2 sources with
`KAMOTSU_EVIDENCE_CACHE=off kamotsu --package libraries/norito check`.

The same compiler built `examples/norito` against those working copies through
ordinary `kamotsu build`. It accepted **all 2,814 obligations** (2,797 native,
17 Lean). The 33,768-byte executable printed
`Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` and exited successfully.

The frame writer proofs now follow the header specification through its
`bounded_metadata` helper. Saniwa independently replayed the two return
postconditions for `seal_frame` and `write_frame`, the loop-entry and
preservation obligations for `write_header`, and the loop-preservation obligation
for `write_frame` against this Core. On an earlier compiler build
(`d84568f467d54fdf32f96f9dd30d1fefed482beec74a9891f813cd2bbfad151d`),
ordinary `check` had reported the header loop's entry obligation as open. Repeating
that command with the repaired scripts accepted all 2,804 goals (2,764 native,
40 Lean).

## Source proofs for the signed Norito revision

The signed library completed the policy audit, ordinary check, native release, verification and locked rebuild regression. All 2,747 stored witnesses and the resulting library artifact, certificate and lock reproduced byte for byte. Independent verification rejected a changed mathematical witness after its digest was recomputed. The two source mutations left their expected obligations open. The binary example using this signed library separately released and verified **2,757/2,757** obligations. Its 33,656-byte ARM64 executable printed `Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` The release used build `8c868ef3a8bfc01b0b98a42e43cbc6f6588a36bcd0823a152cdf21b00a5d0068`. [Release regression](../crates/kamotsu/tests/native_proofs.rs)

The earlier archived Lean compiler (`acf10288…30542`) has the same Core, definitions, source tree and obligation IDs for `5d44e692`. It generated 1,731 different proposition digests. For example, its `sha2::update#s3.div_zero.1` hypothesis bounds the input byte slice at 65,535, while the newer compiler uses 67,108,864. The paired native/Lean qualification above checks the same propositions on the updated signed revision.

#### Earlier mixed-profile measurements

On Norito `5d44e69281dcc1b52056e0fe1913ba0489f5c8ad`, the larger Makoto slice
limit exposed an implicit assumption in the proof of `text::write`. A caller can
now pass an output slice longer than the 65,535-byte owned text buffer. At the
successful return, the function's own capacity check establishes that the
requested count fits the text buffer. The revised proof derives this fact from
the checked branch. Saniwa independently replayed its serialized evidence against
the signed source goal `778c5ec7c55d76fe498d60bb9a2094ea99b7bd6296748fe1faac1629e207f4fc`
and the current local library goal `96880872a314372e4ac5d4c6211a01522c33aafc797ff85e6e5bee7459181954`.

With the revised proof script and the signed library's original source and
contracts, ordinary `kamotsu --package libraries/norito check` accepted all
**2,747 obligations**. The frozen compiler `2835b653d8e23240a2ea4f4b1799539ed232f1634f7fb772750fc30e4a8d9314`
replayed 2,329 natively and 418 with Lean. The checked package contained 147
functions, 83 specification functions, 2 lemmas and 166 examples. Its Core
digest was `c4c98a9336d27b6b71d94e35dfc861864cf3534996db67dce8f5e918b8212620`.

The binary example's entry point generates ten obligations. Its proof for the
decoded byte uses the successful decoder's end bound, the checked length of
the text and the loop's index guard. All ten entry-point proofs passed the
Lean producer and replay. [Entry-point proof](../examples/norito/proofs/main/main.proof)

With that entry point and the same signed library, ordinary `kamotsu build`
accepted all **2,757 obligations** (2,338 native, 419 Lean) for Core
`977bd18b6180e468b55366a6d1253ce3dab9250ca060cd1a3a0631126130095d`.
The compiler linked a 33,768-byte S0 debug executable. Running it printed
`Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` and exited with status 0.

The SHA-512 test vector `sha512::widths_and_padding#s20.assert.1` exceeded
the 600-second producer watchdog on the loaded host. The library and binary
generated the same proposition under different declaration names. For this
measurement, the library term was supplied as a candidate with the binary's
declaration name and envelope. Saniwa checked it against the binary's own
definitions and goal, and the full build replayed those bytes again. A
separate source proof run also produced fresh
evidence for that binary goal using the original SHA-2 script. All four
test-vector obligations passed. To reproduce the source run in a temporary
package copy, use the following command.

```sh
KAMOTSU_JOBS=1 SANIWA_PRODUCER_SECONDS=1800 \
  kamotsu --package examples/norito prove --lean-proofs --item sha512::widths_and_padding
```

## Reproduce

Run from the Makoto repository root with the libraries checked out at the revisions in
`libraries/sources.toml`. The first command builds Kamotsu and its embedded kernel.

```sh
cargo build --locked --offline --release -p kamotsu
cargo test --locked --offline -p kamotsu --lib --test native_proofs --test manifest_profile
cargo test --locked --offline -p ukehi -p ofuda
k="$PWD/target/release/kamotsu"
out="$PWD/target/native-proof-coverage"
mkdir -p "$out"
for p in transfer mask fill codec divrem search ledger; do
  ELAN_HOME="$out/absent-elan" "$k" --package "examples/$p" check || exit
  "$k" --package "examples/$p" proof-coverage --report "$out/$p.json"
done
"$k" --package libraries/norito proof-coverage --report "$out/norito.json"
```

To measure the current Norito library pin while a library checkout has local edits,
export every dependency at the revision in the manifest. Keep all three
directories as siblings so the package resolves its normal path dependencies.

```sh
work=$(mktemp -d)
for p in sha2 simdutf8 norito; do
  rev=$(python3 -c 'import sys,tomllib; print(tomllib.load(open("libraries/sources.toml","rb"))["libraries"][sys.argv[1]]["revision"])' "$p")
  mkdir "$work/$p"
  git -C "libraries/$p" archive "$rev" | tar -x -C "$work/$p" || exit
done
ELAN_HOME="$work/absent-elan" PATH=/usr/bin:/bin KAMOTSU_EVIDENCE_CACHE=off \
  "$k" --package "$work/norito" proof-coverage --report "$out/norito-current.json"
```

To verify a release from a separate process, use the supported executable host and a
temporary working copy. The locked rebuild uses the profile selected by the first release.

```sh
work=$(mktemp -d)
mkdir "$work/transfer"
cp -R examples/transfer/src examples/transfer/Kamotsu.toml examples/transfer/Kotowari.toml "$work/transfer/"
export ELAN_HOME="$work/absent-elan"
"$k" --package "$work/transfer" check
"$k" --package "$work/transfer" run
"$k" --package "$work/transfer" build --release --native-proofs
"$k" --package "$work/transfer" build --release --locked
(cd "$work/transfer" && "$k" verify target/release/transfer.ofuda target/release/transfer)
```

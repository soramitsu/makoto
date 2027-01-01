# Checking the linked Norito ARM64 code

The verifier takes a Darwin arm64 Mach-O library and the Norito source certificate. It regenerates canonical Core, reproduces the linked image byte for byte, replays the source proofs, and checks properties of the instructions in that image. Its coverage report lists every Core entry, its normal-return proofs and the properties still open. A separate input accepts the executable used in the Rust comparison.

For signed Norito revision `00df954352c51397df1f71b945fa8a89d22876c5`, the loadable optimized library reproduces with SHA-256 `25b4ccf4b1b1364ea2479dfe7aae998ab6f159b6ad8a9695d0fa4e6066e268cb`. The aggregate release gate replayed all 2,804 source obligations, normal-return proofs for all 153 Core entries, and 85 portable native proof objects across seven bundles. It also replayed the separate 99-object call graph and checked the three compiler-generated routines. The 156 linked routines contain 11,288 instructions. Their call graph permits at most four nested internal calls and 131,488 bytes of combined internal stack. The release receipt reports whole-package functional refinement as open. [Qualification inventory](../../docs/arm64-qualification-inventory.md) · [Benchmark method and timings](../../examples/norito/benchmark/typed.md)

The Darwin build retains a deterministic linker UUID, sets the install name to `@rpath/library.dylib`, signs the finished image and loads it in a fresh process. A strict comparison against the archived pre-UUID proof image `a6eb2198…e4cb50` checked all nine file-backed sections, 156 function addresses, fixups, bindings and loader policy. Six altered images were refused. Saniwa binds portable objects to the entire image digest, so the UUID-enabled release has its own proof objects. [Loader identity check](release/loadable_image.sh)

## Reproduce the checks

On Darwin arm64, use the compiler and Kamotsu build that produced the Ofuda, the signed library checkout, Apple Clang, Python 3.11 or newer, and the Lean toolchain pinned by the repository. Build the Lean libraries with `(cd formal/lean && lake build Makoto Makoto.Crc64Fold Makoto.NativeLoops Makoto.SourceAudit Makoto.Utf8Pairs)`. The [Norito source verification guide](https://github.com/soramitsu/makoto-norito/blob/00df954352c51397df1f71b945fa8a89d22876c5/README.md) gives the commands for producing the certificate and Core artifact.

Run the following at the Makoto repository root. Set `compiler` and
`kamotsu` to the archived executables for the certificate you are
reproducing. Set `benchmarks` to the directory containing the original
String benchmark images, Core and logs for this qualification. The
[current driver](../../examples/norito/benchmark/typed.md) uses an
independent Makoto reference. Its executable and comparison timings have
a different identity.

```sh
work=target/norito-native
compiler=/path/to/archived/makotoc
kamotsu=/path/to/archived/kamotsu
sh formal/native/linked_library.sh --compiler "$compiler" --out "$work/rebuild"
cp "$benchmarks/string-benchmark" "$benchmarks/string.log" "$work/"
sh formal/native/norito.sh verify --compiler "$compiler" --kamotsu "$kamotsu" \
  --image "$work/rebuild/library.dylib" --benchmark-image "$work/string-benchmark" \
  --benchmark-log "$work/string.log" --require-entries --out "$work/verified"
```

The [linked library builder](linked_library/) checks the ordered source obligations and retained entry table. Pass `--image CANDIDATE` to compare an existing library before publishing the build receipt.

The [checked replay driver](checked_replay/) uses Kamotsu built from this
checkout for the Makoto readers. Set `KAMOTSU` to its absolute path or
put it on PATH. The separate `--kamotsu` argument selects the source
verifier for the signed Ofuda. The [proof workers](checked_workers/) bind callee proofs in Makoto.
The [Core observer](core_observer/README.md), the [closed fixture
observer](closed_fixtures/README.md) and the [encoder frame
interpreter](encoder_frame.sh) supply the independent symbolic execution.

`coverage.json` binds the report to the presented image, Core and Ofuda. A successful ordinary run means every recorded check passed. `--require-entries` checks coverage of all concrete Core entries. An optional `--benchmark-log` checks every case on both clocks against the saved executable digest. `--replay-core` accepts a prior `core-proofs/core-results.json`, and `--replay-frame` accepts a prior `prepared-frame` directory. Both modes regenerate the obligations and check retained refutations against the new CNFs.

`--require-complete` additionally requires package-wide functional refinement and returns a failure while it is open. The report identifies a separate proof directory for each successful run. It contains the concrete library, source certificate, source evidence directory, canonical Core, individual proof modules, portable native evidence and verification-source digests. The artifact check runs offline and adds no instructions to the timed code.

## Replay native evidence in Saniwa

The [portable goal tools](portable_goals/README.md) build with a current
Kamotsu from this checkout. Put that compiler on PATH or set `KAMOTSU`
to its absolute path. Use the matching archived verifier for the signed
source evidence. The [entry reader](saniwa/native_entries/README.md)
binds the retained ranges and guard observations to the signed Core.
The independent [Core observer](core_observer/README.md) lifts the requested scalar,
width and CRC terms. Makoto emits the Lean propositions that Saniwa
checks against each proof object.

Saniwa checks the exported entry adapter and each closed, capability-free Unit routine that compiles to two instructions. It decodes both words and verifies the return register, status, stack and caller memory. Eight symbolic proofs compare canonical Core with the linked instructions for byte equality, iterator bounds, boolean writes, fit and width predicates, Unicode scalar validity, array stride and Text length. The boolean writer compares the final byte at an arbitrary caller-memory address. The base bundle contains 22 entry objects for the signed release image and 18 for the checked image. Each includes hexadecimal digit conversion for every 16-bit checksum and index. Changing its ASCII adjustment from 55 to 54 fails on each image. For release SHA-256 and SHA-512 rotations, Saniwa checks the full symbolic result against the two linked instructions. The proof covers every source-defined count and accounts for the register mask used by AArch64 RORV. Replacing the count register with the data register makes input (1, 2) disagree for both widths. The entry reader matches each pair of symbolic terms to the requested Core function before generating its statement. Saniwa independently elaborates them and checks every supplied proof term against its own base. Each object's identity binds its goal, final image, canonical Core and source Ofuda. These objects establish part of the package's native witness.

To independently replay an archive from the combined command above, run the following from the repository root. Kamotsu first regenerates and rechecks the source obligations using the adjacent `norito.evidence` directory. Saniwa then checks the native proof terms with a freshly constructed base.

```sh
proof=$(jq -er .proof_directory "$work/verified/coverage.json")
archive="$work/verified/$proof"
sh formal/native/saniwa/verify.sh replay --kamotsu "$kamotsu" \
  --image "$archive/library.dylib" --core "$archive/norito.core" --ofuda "$archive/norito.ofuda" \
  --evidence "$archive/saniwa-native/native.a2.json"
```

The signed release has additional bundles for its 33 protected epilogues, four full width and alignment functions, 16 inlined length-counter loops, four SHA padding helpers, four exported tail calls and two stateful encoder callers. Their replay commands appear below.

The same command with `produce` writes a new bundle after every proof passes. A full qualification can consume a saved bundle with `--replay-native-a2 PATH`. Run the [scalar controls](saniwa/scalar_checks/src/main.mkt) on the same image, canonical Core, Ofuda and evidence after successful replay.

```sh
sh formal/native/saniwa/verify.sh --scalar-controls \
  --image "$archive/library.dylib" --core "$archive/norito.core" --ofuda "$archive/norito.ofuda" \
  --evidence "$archive/saniwa-native/native.a2.json"
```

The checker prepares private image edits and Lean counterexamples for the digit encoder and the two short rotation routines when present. The host lifts each changed image independently, then runs Lean and leanchecker. Saniwa must reject a changed entry even after updating its image digest, a swapped proof, an omitted entry and a return through a different register.

## What the verifier checks

* The library exports a retained address table for every concrete Core function. The reader checks the export trie, table bytes, rebases, symbol addresses and function boundaries. The immutable instruction and constant sections have no loader fixups. The separately linked benchmark has its own image digest and specialized instruction paths.
* For every library routine, the Lean flow checker decodes the instruction words, follows all normal branches, checks call destinations, and establishes a 16-byte aligned stack invariant. It verifies restoration at each normal return and tail call. A second kernel-checked invariant bounds total stack consumption along any chain of internal direct calls and tail calls. It combines each instruction’s live stack depth with its actual callee’s bound. This property covers arbitrary-length paths. It depends on returning callees obeying the ABI.
* The generic translation validator interprets Core and lifts ARM64 instructions into symbolic equations for values and memory. It reports the input domain of each result. Decoder checks include malformed encodings and result discriminants where their source contract admits those inputs. Several routines have independent proofs from two methods. [Core translation and proof replay](core_proofs.md)
* The dedicated checks cover CRC folding, literal CRC-16, NEON UTF-8, owned text, binary framing, collections, backpatches, and SHA-2 initialization, compression, streaming and finalization. They check the corresponding linked instructions, data tables, calls and ABI layouts. CRC64 is bound to the Ukehi definition of Norito’s wire checksum. The output records which routines and specialized paths each check covers.
* All eight public functions of the signed `frame` module have optimized machine-to-source contracts. The reader checks its 35 return paths, all 24 option bytes, and preservation of the two immutable slices in caller memory. Both frame writers use the checksum and copied bytes from the linked CRC helper for positive payloads and check the empty-payload path separately. These contracts use valid Darwin ABI loans and normal callee execution. [Frame contract driver](release/frame_contracts.sh) · [Reader heap theorem](release/frame_open_memory.lean.inc)
* The timed encoder has a separate proof from entry to return. Its preflight covers all 64-bit stored lengths, alignments and capacities. On valid disjoint buffer loans, the successful instruction paths write the compact length prefix, text, schema, layout flags, zero padding and CRC64-XZ and return the exact frame size. Both rejection paths return zero and preserve caller memory. The verifier checks the two specialized callees in the measured executable.
* All 103 checked diagnostic blocks submit their certified message and span to Darwin `fwrite` on stderr and pass the expected status to `exit`. The blocks name 83 distinct Core obligations. Lean checks the paired calls, rejects jumps into the middle of a diagnostic and proves that a finite run issues at most one diagnostic write. A normally returning run issues zero.
* The checked Darwin arm64 image of signed Norito revision `00df954352c51397df1f71b945fa8a89d22876c5` has entry or entry-prefix proofs for all 103 diagnostic blocks and all 83 distinct Core obligations. The receipt identifies each source obligation, diagnostic address, theorem and ABI assumptions. [Diagnostic checker](faults/verify.sh) · [Core operands and branch selection](fault_guards/src/selection.mkt) · [Control paths](fault_guards/src/live.mkt)
  * Scalar, wide, character and tag writers derive their cursor arithmetic from their argument descriptors, capacity checks and loop backedges. Array and copy proofs cover layout strides, first-failing accesses, vector prefixes and scalar tails. Field finalization checks every reverse-copy iteration and both linked prefix calls. Iterator proofs track the saved count through shared-slice calls. The closed map fixture assumes the returning callee preserves shared bytes and callee-saved registers. [Scalar cursor proofs](faults/ScalarWindows.lean) · [Word loops](faults/WordWindows.lean) · [Arrays](faults/ArrayGuards.lean) · [Field finalization](faults/FieldWindows.lean) · [Iterator decrements](faults/IteratorWindows.lean)
  * The prefix reader bounds the cursor from every successful fixed or compact decode. Collection opening and span reading use this bound before subtraction and addition. The prefix writer counts and stores the same number of continuation bytes across both ARM64 loops. Text and span writing use its returned cursor through each copy route. [Prefix reads](faults/OpenWindows.lean) · [Span reads](faults/SpanReadFaults.lean) · [Prefix writes](faults/PrefixWriteFaults.lean) · [Writer callers](faults/SpanWriteFaults.lean)
  * Header proofs cover the schema copy, word writer, metadata and padding. Frame copying covers the scalar and vector paths. CRC range dispatch identifies the first invalid byte index. The public UTF validator checks its incoming range twice on the rejected path. A machine-checked control-flow invariant proves that the optimized scalar and SIMD paths cannot reach the five cold diagnostics. The separate `utf8_words` proof assumes source and native `utf8_block` return the same predicate. The literal parser preserves its incoming tag length over both validation calls. When the valid mutable output slice is disjoint from each shared input slice, the literal formatter checks its public wrapper and private worker from entry through both copy dispatches, the CRC call and the final hexadecimal stores. [Header](faults/HeaderWriteFaults.lean) · [Frame copy](faults/FrameCopyFaults.lean) · [CRC range](faults/CrcWindow.lean) · [UTF entry](faults/UtfEntryFaults.lean) · [UTF loop](faults/UtfPath.lean) · [Literal parser](faults/LiteralParseFault.lean) · [Literal formatter](faults/FormatFaults.lean)
* The exported library entry adapter returns the signed synthetic Unit entry’s status of zero and preserves caller memory, SP and X1–X30.

Each check uses the instruction and ABI semantics in this directory. Some specialized checkers match reviewed instruction sequences or signed Core shapes. Others translate each reached operation or symbolically execute it. The trusted base includes these lifters, the Mach-O reader, Lean’s kernel and the specified Darwin ABI, library-call and memory semantics. Source contracts and valid loans supply bounds and disjointness. Hardware must implement the modeled instructions. The qualification applies to the reproduced Darwin arm64 image. Package-wide S3 also requires a single theorem composing entry domains, return effects, normal progress and matching source-fault observations, and Saniwa replay of the complete native witness for the shipped artifact. The source certificate remains at S0.

## Release-mode library

The release checker regenerates the same canonical Core, builds a separate library with `makotoc emit-c --release` and replays the source Ofuda. It computes the release call graph from the linked words and checks return and memory effects on the stated domains. The proofs include the optimized prefix and field writers, span and collection readers, SHA functions, UTF-8 fast paths, CRC loops, and the private literal validation cache. The source Ofuda's assurance stage is S0.

```sh
sh formal/native/release/verify.sh --compiler "$compiler" --kamotsu "$kamotsu" \
  --require-entries --out "$work/release-verified"
```

The [release qualification checker](release/qualification/) combines the source, image and effect observations. Supply `--image PATH` to require byte-for-byte reproduction of a presented release image. The optimized verifier checks all seven native Saniwa bundles. It accepts archived bundles through `--replay-native-a2`, `--replay-guard-a2`, `--replay-widths-a2`, `--replay-loops-a2`, `--replay-padding-a2`, `--replay-tails-a2` and `--replay-spans-a2`. Each option regenerates the propositions and checks the submitted terms against the rebuilt image, canonical Core and source Ofuda. `--replay-scalar` and `--replay-encoder` select scalar manifests. `--replay-call-graph` selects the whole-image call-graph proof. The `proof_directory` in `release.json` contains the source evidence, linked library, generated C, proof modules and per-entry dependencies. The signed release library SHA-256 is `a6eb2198ed629c6dd3d4d9576e585e035143ba0105a8d9c0aa337c7484e4cb50`.

The release replay accepted all 2,804 source obligations and checked normal returns for all 153 Core entries on their recorded input domains. It identified and verified all three compiler-generated routines. The native library contained 11,288 instructions. The call-graph kernel replay checked 99 evidence objects, including the 255 direct calls and tail transfers across routine boundaries or into Darwin stubs. The width computations for compact prefixes reach RET within 41 instructions on every 64-bit input.

The interprocedural verifier reproduces the release image, checks its source certificate again, and derives its call-site inventory directly from the linked words. It records which argument, loan, loop and failure properties each proof establishes. Local instruction bounds count instructions executed by the named routine. Transitive bounds also count its internal callees. Both use the specified Darwin import contracts.

```sh
archive=$(jq -er .proof_directory \
  "$work/release-verified/release.json")
bash formal/native/release/composition.sh --library "$work/release-verified/$archive" \
  --compiler "$compiler" --kamotsu "$kamotsu" --out "$work/release-composition"
```

The verifier requires evidence for every decoded transfer. At 175 of the 192 internal sites the caller satisfies the callee’s domain, and 17 sites are unreachable on their admitted domains. Of the 58 direct Darwin transfers, 17 have proved memory operands, 10 are unreachable and 31 select the stack-check failure handler on a guard mismatch. Both indirect stack probes request the exact allocation their callers subsequently make. A separate Lean theorem proves that all 31 guarded routines preserve each of the eight saved canary bytes under their recorded stack and loan contracts. It includes writes through borrowed pointers, private stack frames, and memory calls. The final replay instantiates those write proofs at all 31 epilogues. Across 41 admitted variants, the actual reload, compare and conditional branch reach the normal successor under a stable process guard and restored frame pointer. Darwin libc semantics and the validity of incoming memory loans are hypotheses. The archive records the caller, callee, instruction address and proof family in `calls.json` and `imports.json`.

The progress report identifies each entry by its address in the release image and lists the entries that still need an entry-to-exit proof. It distinguishes bounds on the entire call from bounds on instructions in the caller while its callees run. On the 153-entry streaming package, the current pin and the optimized library each have entry-to-return proofs covering the frame reader, both frame writers and the encoder that seals a frame. The reader checks every byte of padding. The writers prove the actual arguments passed to the header and CRC routines and include their termination. Seven compiled frame tests exercise the linked calls. [Frame reader proof](release/parse_paths/README.md#frame-reader) · [Frame writer proofs](release/frame_progress/README.md) · [Frame test proofs](release/frame_paths/README.md)

* The instruction-level control-flow proof bounds entire call chains for 42 Core entries. For 94 Core entries it bounds the caller’s own instructions when callees return or take their specified terminal exit.
* [SHA-256 and SHA-512 compression](release/sha_ranks/README.md) return after exactly 2,945 and 4,801 instructions, including RET. Fourteen streaming byte phases include the cost of their compressor calls. The complete SHA-256 finalizer takes at most 5,959 linked instructions, including both possible compression calls and its final return or Darwin failure transfer. Five complete callers include the byte phase and every reached compressor or finalizer, from function entry to return or terminal exit. They cover both streaming updates, both SHA-256 digest widths and the Norito schema hash. Reversing the header’s zero test invalidates the phase certificate. Replacing the first loop branch in either compressor creates a reachable infinite loop.
* Twenty encoder and payload leaf routines return within 70 to 184 instructions on every input satisfying their Core contracts. Lean checks the coverage of the symbolic paths, and their unsatisfiability certificates replay independently. For each of three compact-width routines, 41 instructions suffice even at the largest 64-bit input.
* The SIMD UTF-8 validator covers every 64-bit choice of slice bounds. Its bound is 88 times the nonnegative span length plus 404 instructions, including the scalar tail of at most 297 instructions. The public payload wrapper adds ten instructions.
* Eighteen reader and collection entry proofs follow the real branch and call targets, including nested map decoding. The prefix decoder has a separate 131-instruction bound across all input bytes and branches. Freezing the shift used by the compact decoder invalidates its progress certificate.
* On bounded disjoint slices, `payload::copy_bytes` uses 14 linked instructions for an empty copy and 22 otherwise. `text::copy` uses 11 and 23 respectively. The counts include the call to Darwin’s returning `memcpy` and the final RET.
* The owned Text assignment returns within 5,767,519 instructions, including UTF-8 validation. The proof covers oversized and invalid input, empty strings and successful copies on disjoint input and output loans. Finishing a reserved encoder field takes at most 271 instructions, including the payload backpatch. The array reader covers all three layouts and takes at most 123 instructions per output element plus 37. [Text assignment](release/copy_paths/README.md) · [Encoder backpatch](release/field_paths/README.md) · [Array reader](release/array_read_progress.sh)
* Both CRC-16 prefix routines terminate for every valid prefix length, including the PMULL and scalar loops. The release library’s CRC64-XZ entry also terminates, including all 12 loops of its 1,025-instruction hardware helper. Changing one byte-loop branch produces an infinite loop for a ten-byte input.

Package-wide S3 still requires a proof connecting the admitted inputs, memory effects, termination and source faults, and independent replay of the complete native witness.

```sh
image="$work/release-verified/$archive/build/library.dylib"
core="$work/release-verified/$archive/build/library.core.json"
sh formal/native/release/guard_package.sh "$image" "$core" "$work/release-guard-package"
bash formal/native/release/library_progress.sh "$image" "$core" "$work/library-progress"
```

To index existing same-image proofs against an independent source replay,
use the [composition index](release/guard_inventory/README.md#composition-index).
The ordinary index and the optional Git revision check run without Python.
With protected guards, the host still observes the independent Lean modules
and replays the exclusion theorem.

```sh
bash formal/native/release/composition_index.sh "$image" "$core" "$manifest" "$work/index"
sh formal/native/release/composition_mutations.sh --index-replays "$manifest" --image "$image" --core "$core"
```

The [progress index](release/progress_index/src/main.mkt) binds each family
to the selected image's Core entry table and private function symbols.
It expands the [replay schedule](release/progress_index/schedule.json)
into command arguments for [the linked driver](release/library_progress.sh).
Makoto selects the 49 or 51 workers, checks the selected scalar archives
and joins the guard and SHA receipts. The [reader and writer driver](release/acyclic_progress.sh)
rechecks both progress families against the linked Core and image.
The scalar path terms and the closed fixture traces still come from the
independent interpreter. Add
`--replay-scalars DIR` to reuse the per-entry scalar SAT proofs. To index
archived reports, pass `--index-replays MANIFEST` instead. The JSON object
maps each family to `file`, `sha256` and optionally `core`, with paths
relative to the manifest. Add `--allow-partial-index` to list missing
families and entries. Indexing checks the report digests and bindings
without replaying the proofs. Run `bash formal/native/release/progress_index/test.sh`
for a small archive-independent fixture.

The [CRC16 prefix proof](ccitt_machine/README.md) compares the linked scalar and vector paths with a bit recurrence for both checked and optimized libraries.

The [CRC64 machine proof](crc64_machine/README.md) checks the linked
library helper and the separate String benchmark update ABI.
The [termination proof](release/crc_rank/README.md) checks the loop
bounds and replays current and historical progress receipts.
The [caller domain proof](release/crc_loans/README.md) checks the source
and destination spans at each static transfer to the CRC64-XZ helper.
The [CRC64 copy proof](release/link_marks/README.md#crc64-copy-stores)
checks the vector and scalar stores against the writable destination
and the saved return address.
The [memory proof](release/crc_bindings/README.md#crc64-copy-and-returned-checksum)
checks the copied bytes and returned checksum against the same source.
The [finite bounds checker](release/progress_goals/README.md#finite-execution-bounds)
checks caller-only and transitive instruction counts independently.
The [linked guard checks](release/guard_goals/README.md) verify the
prologues and failure calls, then replay the normal guard exits.
The [failure exclusion proof](release/guard_inventory/README.md#failure-exclusion)
checks every instruction in the linked image. It binds the entry and failure
tables to the actual calls covered by the six guard reports.
To replay individual stack guard proofs, use the
[constructor and update checks](release/guard_writes/README.md),
[closed Unit, SHA and frame fixture checks](release/guard_units/README.md) or
[SHA finalizer, digest and Text checks](release/guard_windows/README.md).
The finalizer and digest checks compare the output and memory traces and verify the
observed write ranges against the saved canary.

On signed revision `cf2f34d6`, the linked Darwin library has 153 Core entries and SHA-256 `e124efbea0406bb3457e01b7db446853883571bd9bd63668af6733b966b618dc`. The streaming-header proof checks all 32 bytes of its native result for every header and inclusive payload limit. The seeded CRC range proof checks both rejections, empty ranges, each byte read and termination of every positive range. Its positive path executes exactly `20 + 11 * (end - start)` instructions. Both proofs use the bytes of this library. The strict progress index covers all 153 Core entries and all three compiler-generated routines in this library. It checks the entry addresses and rejects a missing whole-entry proof. To list incomplete work, the inventory accepts a partial set of same-image receipts with `--index-replays MANIFEST --allow-partial-index` and lists every pending family. [Bounded header checker](release/frame_paths/README.md#bounded-header-reader) · [Segmented CRC checker](release/streaming_crc/README.md)

For the same streaming pin, the seeded CRC theorem also relates the linked reply to Ukehi’s generated `sf_continued` definition for arbitrary initial CRC, prefix, selected bytes and suffix. The source bridge independently replays the generated definitions and the native range proof. The native field-backpatch proof covers 48 input classes and takes at most 236 caller instructions under the Darwin memory contract. The header writer takes at most 142 instructions without padding and 145 with padding, including its linked little-endian word writer. The seven compiled frame fixtures return the expected Unit value, including the two streaming fixtures. The release frame reader’s 35 path predicates cover the admitted inputs and check that the actual call passes the protocol maximum of 67,108,864 bytes. [CRC source bridge](release/frame_checks/README.md) · [Field progress](release/field_paths/) · [Linked frame replay](frame_trace/)

The current pin’s measured executable has 332,220 bytes of instruction text identical to the executable from the earlier proof. The equivalence checker compares file-backed sections, zero-fill layout, loader bindings, the ARM64 code bytes and the Core preflight proposition. It verifies both Darwin signatures. The only file differences it accepts are the UUID, local compiler symbol number spellings and the signature blob. The prior proof of frame contents and termination therefore carries over to all ten input partitions under the same ABI contract. Changing one encoder instruction, one CRC table byte or the padding import invalidates the comparison. [Executable-equivalence checker](release/benchmark_equivalence.sh)


The [release launcher](release/benchmark.sh) needs a Kamotsu built from
this checkout on PATH or supplied with `--kamotsu`. It stages the executable,
logs and Core files together. The [Makoto driver](release/bench/src/main.mkt)
binds the independent verifier outputs to those bytes before publishing
`benchmark.json`. The [encoder checker](release/encoder/src/main.mkt)
checks the image and Core identities, partition coverage, and the counts
returned by the independent machine proofs. The [timing verifier](timings/src/main.mkt)
checks each log against the staged image. Its speedup ranges use decimal
ratios, so the last figures can differ from older binary64 reports.
`--record-all` permits measured ties and losses while preserving the
image, sweep and proof checks.

The [image reader](image/src/main.mkt) checks linked ARM64 Mach-O images
with classic dyld fixups. It reads up to 256 MiB per input. The index
reports string ranges and original file offsets so callers can recover
exact symbol and function bytes. The entry check uses ordered intrinsic
markers from the Core file and checks the exported table, pointer values,
function symbols and fixups. The separate layout command only checks the
executable's headers and mappings. The kvstore verifier uses it with
chained fixups and checks those fixups separately. The
[linked store audit](kvstore/README.md) gives the release, Core trace,
mutation and Lean replay commands for the 29 allocation outcomes.

```sh
formal/native/image/test.sh
formal/native/image.sh index "$work/rebuild/library.dylib"
printf '%s\n' '["_mk_fn0","*mk_fn2"]' >"$work/symbols.json"
formal/native/image.sh code "$work/rebuild/library.dylib" "$work/symbols.json"
formal/native/image.sh text "$run/measure" formal/native/reconciliation/seed_words/spans.json >"$work/seed.bin"
formal/native/image.sh model "$archive/string-benchmark"
formal/native/image.sh export "$work/rebuild/library.dylib" _makoto_core_entries
formal/native/image.sh entries "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
formal/native/image.sh ranges "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
```

The `code` command takes a nonempty array of exact symbol names or
suffixes prefixed with `*`. Choose symbols present in the image. The
reader returns ordered pairs of unslid address and hexadecimal bytes.
It requires distinct, unambiguous ARM64 function starts, mapped instruction
ranges and no overlapping loader patches.

The `text` command takes a nonempty list of pairs of unslid address and
positive byte count. It concatenates the selected bytes in request order.
Every slice must lie in the unique immutable file-backed `__TEXT` segment
and avoid all loader fixups. The total length may not exceed the file size.
The example uses the measured reconciliation run and reads its generator
and six constants as data.

The ranges command adds the checked file offset and byte count to each
retained function ID and address. The [checked prefix reader](length_read/)
uses these ranges to recover three AArch64 bodies and their fixed-width
callee. Run `sh formal/native/length_read.sh "$checked" "$core" --output "$work/prefix"`
with a checked library and its Core. The [Core selector](core_tables/src/main.mkt)
accepts `select CORE PLAN [RANGES IMAGE]`. The local [plan](length_read/core.json)
names the functions and data types in the binding digest. Extra targets
identify callees outside that digest. Always obtain ranges from the same
private image and Core snapshots used for selection. A plan with
`specifications` pins those definitions in Core order. Adding
`specification_module` requires that list to cover the entire module.
The [UTF-8 selection](utf8_machine/selection.json) uses this check.

Run the [UTF-8 machine](utf8_machine/), [CRC16 prefix](ccitt_machine/)
and [CRC64 edge and wrapper](crc64_machine/) fixtures from the repository root.

```sh
sh formal/native/utf8_machine/test.sh
sh formal/native/ccitt_machine/test.sh
sh formal/native/crc64_machine/test.sh
```

To compare a pre-UUID library with its loadable build, supply the original
receipt's independently recorded SHA-256. The [command reader](image/src/commands.mkt)
compares ordered load commands and the [signature reader](image/src/signature.mkt)
checks both ad-hoc profiles and every signed page. The Makoto checker also
requires the six mutations to fail for their expected reasons. The Darwin
launcher verifies both staged files with `codesign --verify --strict`, loads
only the accepted candidate in a fresh process and publishes the report.
`check_source_sha256` covers the launcher, image manifest and Makoto sources
in bytewise filename order. For a comparison without loading either image,
use `formal/native/image.sh compare REFERENCE CANDIDATE`.

```sh
formal/native/release/loadable_image.sh --reference "$reference/library.dylib" \
    --candidate "$work/rebuild/library.dylib" --reference-receipt "$reference/build.json" \
    --reference-receipt-sha256 "$receipt_sha256" --out "$work/loadable-image.json"
```

The [Core transfer check](release/core_equivalence.sh) allows renumbered
examples, new examples and new private constants. It checks every existing
example with its multiplicity, requires identical executable and contract
tables, and binds both Core files to the same retained function pointers
in byte-identical libraries. The report hashes the original files. The
driver uses jq with exact integer literals to sort JSON keys. The linked
fixture in the test uses Apple Clang on Darwin.

```sh
formal/native/release/core_equivalence_tests.sh
formal/native/release/core_equivalence.sh "$reference/library.dylib" "$reference/library.core.json" \
    "$work/rebuild/library.dylib" "$work/rebuild/library.core.json" "$work/transfer.json"
```

The [Core checker](core_tables/src/main.mkt) resolves the call tables and
binds source receipts. The [revision checker](release/revision/README.md)
connects the linked entries to the same Core bytes. When a composition
manifest supplies a revision receipt, it checks every Ofuda source digest
against the pinned Git blobs. The [inventory checker](inventory/src/main.mkt)
matches evidence to entry names, addresses and machine bytes. It checks
that every dependency has a grounded proof and follows direct branches
through compiler helpers to the first Core callees. This pass accepts up to
4,096 routine starts and 64 MiB per input. In linked mode the
[Makoto projection](inventory/src/projection.mkt) joins retained pointers
to file offsets, checks the original image bytes and returns the proof
metadata, grounded dependencies and call lists by qualified name.
The [coverage report](inventory/src/summary.mkt) follows the original
Core order and counts open entries and unchecked callees. In `suite`
mode it also verifies the three helper bindings, the original artifact's
framed and raw hashes and the A2 and diagnostic report identities.
Full entry coverage leaves whole-package functional refinement open.
The Python bridge passes the image reader's index, Core names and
checker observations. Each checker builds once per process from a private
copy of its sources. `kamotsu build` also proves the obligations of the
checker and an open one stops the run. The bridge uses the program named
by `KAMOTSU`, otherwise `target/makoto/bin/kamotsu`.
Build it with `sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto`.
Set `KAMOTSU` to a current compiler when passing a historical verifier
separately. Python still interfaces with the Mach-O loader and symbolic
executors. Lean checks the machine proofs.

The [diagnostic generator](diagnostics/README.md) checks Core fingerprints,
diagnostic sites and the linked word ranges for 26 proof windows. It emits
the candidate Lean source and report rows together. The [guard
generator](fault_guards/README.md) checks entry and prefix execution.
The [block verifier](fault_blocks/README.md) connects those rows to
certified Core spans and requires exact coverage of all diagnostic sites.
The [driver](faults/verify.sh) runs Lean and leanchecker before publishing. Both proof inventories include the Makoto source, templates
and reviewed profile.

The [checked library replay](checked_diagnostics/README.md) reproduces the
checked executable bytes, validates the two archived proof inventories and
rechecks 103 status edits in Lean. It also observes six isolated calls on
the rebuilt library. The [mutation driver](fault_mutations/README.md)
checks 65 changed images against independent verifier diagnostics.

```sh
formal/native/timings/test.sh
formal/native/release/encoder/test.sh
formal/native/core_tables/test.sh
formal/native/binding_controls/test.sh
formal/native/copy_loop/test.sh
formal/native/core_controls/test.sh
formal/native/binding_controls/run.sh
formal/native/frame_obligations/test.sh
formal/native/inventory/test.sh
formal/native/image_controls/test.sh
formal/native/signed_abi/test.sh
formal/native/encoder_controls/test.sh
formal/native/encoder_frames/test.sh
formal/native/encoder_preflight/test.sh
formal/native/core_equivalence/test.sh
formal/native/diagnostics/test.sh
formal/native/batch_controls/test.sh
formal/native/portable_goals/test.sh
formal/native/saniwa/scalar_checks/test.sh
formal/native/saniwa/span_checks/test.sh
formal/native/length_loops/test.sh
formal/native/tail_goals/test.sh
formal/native/release/core_equivalence_tests.sh
formal/native/release/prepared_timings/test.sh
formal/native/reconciliation/replay/test.sh
```

The separately linked release benchmark inlines the prefix write. Its native verifier checks all 64-bit input sizes, capacities and alignments, then checks eight success partitions and both rejection paths against the exact timed executable. It follows the actual stores of each compact-prefix byte, all header fields and the final CRC, and verifies the hardware CRC-and-copy helper. Every admitted path returns. Successful encodes execute at most 299 caller instructions and one or two terminating CRC calls. Rejections take at most 110 caller instructions and make no CRC calls. These counts exclude time inside Darwin’s padding call. The build log identifies both the linked image and the benchmark program’s Core. Regenerating the native preflight proposition from that program yields the same proposition as the signed library Core. The optimized benchmark executable has SHA-256 `aa1ac21d6aefc920517bb39c8489666a7c9772abdecb7debb424494e494e6e42`. Its CRC helper has 974 instruction words and nine proved loops. The separately linked library has 984 helper words and nine proved loops. The ordinary signed-source build reproduced every byte of that executable. In the repeat run, median thread CPU speedups across the 44 size-and-text cases were 3.20×–4.54× for 0–63 bytes and 1.48×–3.49× for 64–65,492 bytes. Makoto won all 272 process/case comparisons on both CPU and elapsed time. The preceding run of the same binary won all 272 on CPU and 268 on elapsed time. [Measurement details](../../examples/norito/benchmark/typed.md#release-mode-prevalidated-strings)

```sh
cp "$benchmarks/release-string-benchmark" "$benchmarks/benchmark.core.json" \
  "$benchmarks/release-string.log" "$benchmarks/short-string.log" "$work/"
formal/native/release/benchmark.sh --image "$work/release-string-benchmark" \
  --core "$core" --benchmark-core "$work/benchmark.core.json" \
  --log "$work/release-string.log" --short-log "$work/short-string.log" \
  --record-all --out "$work/release-string-qualified"
```

## Dynamically loaded compact String encoders

The dynamic-library benchmark exercises a C entry that supplies a 16-byte schema to the same proved Makoto program as the executable. Its linker emits distinct ARM64 bytes. The library checker rebuilds the shared object, resolves the exported address in the Mach-O export trie, loads it through dyld and checks the complete encoder on those bytes. The source replay binds the signed package to the emitted Core. Both emission steps replay the consumer’s 2,838 obligations. A separate receipt compares the timed and proved libraries byte for byte and recomputes the paired measurements from their original CSV files. [Library checker](release/prepared_adapter/README.md) · [Measurement binding](release/prepared_timings/src/main.mkt) · [Build and timing commands](../../examples/norito/benchmark/typed.md#prepared-string-entry-points-on-darwin-arm64)

```sh
sh formal/native/release/prepared_library_timings.sh --seed target/toolchain/makoto-seed \
  --proof "$proofs/prepared-library.json" --timings "$timings/fixed-prevalidated.json" \
  --out "$proofs/verified-timings.json"
```

In this command, `proofs` and `timings` name the output directories from the library checker and fixed-schema timing driver. The launcher uses `jq` and the seed to stage the receipts and build the Makoto reader. Use `--kamotsu PATH` for a package build. It reads both libraries as data. The reader checks every process and pair across 26 cases for each route. It divides each pair of binary64 times before taking the median and preserves ties and losses.

The self-hosted runs bind the same Makoto driver input, CRC source and seed identity to the two measurements. The checker verifies each guard sum and the original three-call report alongside the fixed-schema receipt. Historical Rust measurements keep their own reference identity and columns. Mixing the two formats fails. Run `sh formal/native/release/prepared_timings/test.sh --seed target/toolchain/makoto-seed` for disposable fixtures and negative controls.

Speedups are measured properties of the selected host, corpus and call interface. The native proof establishes the returned length, frame bytes, checksum, memory effects and termination throughout its ABI domain.

## Optimized release qualification

For signed Norito `00df9543`, SHA-2 `cd075577` and SIMD UTF-8 `09845600`, the independent source verifier accepted all 2,804 obligations and reproduced canonical Core `f578fa16…ba6c79b`. The emitting compiler's ordered goal IDs, propositions, classes, source locations, dependencies, definitions and empty assumption ledger match the source certificate.

The instruction image shared by the loadable ARM64 library and the archived pre-UUID build has 11,288 instructions. On their stated ABI domains, all 153 Core entries and three generated routines have entry progress and normal-return/effect checks. The call-site proofs cover all 195 internal transfers, 60 direct imports and two Darwin stack probes. Saniwa independently replays a source-bound object for each of the 33 protected routines. The objects check the actual process-guard and spill loads, compare operands, both conditional branch destinations and the call target on failure. Changing a comparison to test the same register twice, inverting its condition or redirecting the fatal call invalidates the proposition. [Native entry and effect checker](release/normal_effects.sh) · [Portable guard propositions](portable_goals/src/main.mkt)

The signed byte-slice string proofs use the public UTF-8 validator for the same linked image. The span writer checker follows every prefix width, the actual Darwin `memcpy` call and both return registers. Under mapped, disjoint slice loans and a returning `memcpy`, it checks the source postcondition and every caller-visible byte. The string checker connects that helper, the prefix reader and the validator to the signed success and rejection clauses for `payload::read_string` and `payload::write_string`. It checks all 24 bytes of the reader result. Four fixed-width bounds comparisons exclude 24 modulo-index fallback instructions in `payload::get_prefix` for all 64-bit cursors. The receipt records those branch offsets and excluded words. [Span writer checker](release/span_writer_result.sh) · [String result checker](release/string_results.sh)

The field and byte checks cover the private span reader and the four public field/byte readers and writers. They verify the layout selected at the linked call, all returned registers or bytes, failure atomicity and the memory outside the result. The proof receipts bind the Lean sources and compiled objects through their resolved project imports. A control substitutes a different compiled module beside the original source and requires rejection. The UTF-8 checker takes the signed snapshot directory containing `core`, `artifact`, `ofuda`, `definitions`, `image` and `source-replay.jsonl`. [Field and byte readers](release/reader_paths/) · [Field and byte writers](release/span_writer_result.sh)

```sh
signed=target/norito-native/source-migration-candidate/signed-source
frames="$signed/frame-contracts-all-public"
archive=$(jq -er .proof_directory "$frames/frame-contracts.json")
inputs="$frames/$archive/inputs"
# The standalone block check is also included in the public result.
sh formal/native/release/utf8_block_source.sh "$inputs" "$signed/utf8-block"
sh formal/native/release/utf8_result.sh "$inputs" "$signed/utf8-module-qualified"
validator="$signed/utf8-module-qualified/utf8-result.json"
bash formal/native/release/span_writer_result.sh "$validator" "$signed/span-module-qualified"
span="$signed/span-module-qualified/span-writer.json"
bash formal/native/release/string_results.sh "$validator" "$span" "$signed/strings-module-qualified"
bash formal/native/release/string_results.sh --readers "$validator" "$span" "$signed/span-readers-module-qualified"
bash formal/native/release/span_writer_result.sh --callers "$validator" "$span" "$signed/span-callers-module-qualified"
bash formal/native/release/string_results.sh --lengths "$validator" "$span" "$signed/length-readers-module-qualified"
strings="$signed/strings-module-qualified/string-results.json"
bash formal/native/release/string_results.sh --tagged "$strings" "$validator" "$span" "$signed/tagged-results-module-qualified"
sh formal/native/release/encoder_span_result.sh --string "$validator" "$span" "$strings" "$signed/encoder-string-module-qualified"
```

The owned `Text` entry loads its length from the eight bytes at object offset 65,536. Its proof checks the signed result for every stored length, including out-of-range values, and all caller-visible output bytes for disjoint nonwrapping buffers. The stateful encoder's linked call then checks when the cursor advances, when failure suppresses writes and when compact layout sets the marker. The prevalidated benchmark links its own specialized encoder and has a separate image proof. [Owned Text](release/span_writer_result.sh) · [Stateful encoder](release/encoder_text_result.lean.inc) · [Timed executable](release/benchmark_equivalence.sh)

```sh
bash formal/native/release/span_writer_result.sh --text "$validator" "$signed/owned-text-module-qualified"
text="$signed/owned-text-module-qualified/text-writer.json"
benchmark="$signed/prevalidated-reference-4cbu9s85/strict-benchmark.json"
program="$signed/native-benchmark/benchmark.core.json"
sh formal/native/release/encoder_start_result.sh "$validator" "$text" "$benchmark" \
  "$signed/encoder-start-module-qualified" --benchmark-core "$program"
sh formal/native/release/encoder_seal_result.sh "$inputs" "$signed/encoder-seal-module-qualified"
sh formal/native/release/prepared_seal.sh "$validator" "$text" \
  "$signed/encoder-start-module-qualified/encoder-start.json" "$signed/encoder-seal-module-qualified/encoder-seal.json" \
  "$benchmark" "$program" "$signed/prepared-entry-module-qualified"
```

The assignment proof checks the signed UTF-8, ASCII and two-byte clauses against the input slice read from the caller’s descriptor. It also checks every byte of the owned object after success and the original heap after refusal. The 85-object aggregate includes two caller-control objects that assume `put_span` returns. For the UUID-enabled library, a separate Saniwa qualification replays the concrete heap and cursor effects of both callers and their linked `put_span`. The replay independently reconstructs the proof base and admits each supplied A2 term against its complete closed goal. The qualification inventory gives the image identity, byte-level result and assumptions. [Assignment proof](release/text_assign_result.sh) · [Stateful writers in the qualification inventory](../../docs/arm64-qualification-inventory.md#optimized-signed-release)

```sh
sh formal/native/release/text_assign_result.sh "$validator" "$signed/owned-text-assign-qualified"
sh formal/native/release/encoder_span_result.sh "$validator" "$signed/span-module-qualified/span-writer.json" \
  "$signed/span-callers-module-qualified/span-callers.json" "$signed/encoder-spans-words-qualified"
bash formal/native/saniwa/span_concrete.sh "$signed/portable-span-transfers-uuid/span-transfer.json" \
  "$signed/uuid-span-byte-model/utf8-result.json" "$signed/portable-concrete-spans-uuid"
```

To replay saved objects in a fresh verifier base, add `--evidence PATH` to `span_concrete.sh`. Use the `evidence/` directory in the proof directory named by `span-concrete.json`.

The public Core entry returns the cursor from `Some` or zero from `None`. The proof follows that return through all three library calls for every alignment, stored length and mapped, disjoint, nonwrapping output capacity. Its admission condition uses the signed payload offset and compact length. A refusal returns zero and preserves the entire original caller heap. On success the proof checks the returned frame size and all output bytes using the original schema, the base-128 length prefix and the original owned text. The linked CRC proof constructs a normal execution for every admitted payload and proves the value of every return from the decoded scalar and vector paths. The assignment-to-frame theorem carries the successful assignment heap and Text pointer into this encoder. Its expected bytes use the caller’s original validated input slice and schema. The sealed executable used for timing has its own proof over ten input partitions. [Public return and refusal](release/prepared_seal.sh) · [Complete frame and hardware CRC](release/prepared_crc_machine.sh) · [Timing executable](release/benchmark_equivalence.sh)

```sh
prepared="$signed/prepared-entry-module-qualified/prepared-seal.json"
frame="$signed/frame-contracts-all-public/frame-contracts.json"
sh formal/native/release/frame_success_imports.sh "$frame" "$prepared" "$signed/frame-success-entry-qualified"
sh formal/native/release/prepared_frame.sh "$validator" "$text" \
  "$signed/encoder-start-module-qualified/encoder-start.json" "$signed/encoder-seal-module-qualified/encoder-seal.json" \
  "$prepared" "$signed/frame-success-entry-qualified/frame-success-imports.json" "$signed/prepared-frame-total-qualified"
sh formal/native/release/prepared_assign.sh "$signed/owned-text-assign-qualified/text-assign-result.json" \
  "$signed/prepared-frame-total-qualified/prepared-frame.json" "$signed/frame-success-entry-qualified/frame-success-imports.json" \
  "$signed/prepared-assign-qualified"
```

The following gate checks the hardware CRC call in the same library. It reads the argument registers at the writer’s branch, seeds the physical SIMD registers from the payload bytes, follows the count and data instructions through each selected fold width, and returns the checksum to the writer. It checks the final byte loop against the linked table and the normal return against the original text, schema and output heap. This covers 0 through 65,535 text bytes, every stored-length rejection and every alignment and capacity permitted by the loan model. The proof assumes mapped nonwrapping loans, a private stack and the modeled Darwin ABI. Assignment also uses the byte contract of a normally returning Darwin `memcpy`. [Physical CRC execution](release/crc_full_read.lean.inc) · [Public caller proof](release/prepared_crc_machine.lean.inc)

```sh
frame_imports="$signed/frame-success-entry-qualified/frame-success-imports.json"
prepared_frame="$signed/prepared-frame-total-qualified/prepared-frame.json"
assignment="$signed/prepared-assign-qualified/prepared-assign.json"
image="$inputs/image"
sh formal/native/release/crc_read_schedule.sh "$image" "$frame_imports" "$signed/crc-read-schedule-qualified"
schedule="$signed/crc-read-schedule-qualified/crc-read-schedule.json"
sh formal/native/release/crc_read_lane_tail.sh "$image" "$frame_imports" "$schedule" "$signed/crc-read-lane-tail-qualified"
lane="$signed/crc-read-lane-tail-qualified/crc-read-lane-tail.json"
sh formal/native/release/crc_read_entry.sh "$image" "$frame_imports" "$schedule" "$lane" "$signed/crc-read-entry-qualified"
entry="$signed/crc-read-entry-qualified/crc-read-entry.json"
sh formal/native/release/crc_read_wide.sh "$image" "$frame_imports" "$lane" "$signed/crc-read-wide-qualified"
wide="$signed/crc-read-wide-qualified/crc-read-wide.json"
sh formal/native/release/crc_read_suffix.sh "$image" "$frame_imports" "$lane" "$entry" "$signed/crc-read-suffix-qualified"
suffix="$signed/crc-read-suffix-qualified/crc-read-suffix.json"
sh formal/native/release/prepared_crc_call.sh "$inputs" "$prepared_frame" "$frame_imports" "$signed/prepared-crc-call-qualified"
caller="$signed/prepared-crc-call-qualified/prepared-crc-call.json"
sh formal/native/release/prepared_crc_machine.sh "$inputs" "$prepared_frame" "$assignment" "$caller" \
  "$entry" "$lane" "$wide" "$suffix" "$frame_imports" "$signed/prepared-crc-machine-full-qualified"
```

To replay the assignment and wire result on the loadable library, add `--loadable-image "$loadable"` to the last command. The checker verifies the loader comparison, lifts the CRC call and helper register projections from the supplied image, recompiles the endpoint and checks it with `leanchecker`. The `fromInput` theorem covers clients that call the writer after successful assignment. Invalid text leaves the original heap unchanged. An alignment or capacity refusal preserves the heap left by assignment. On success every CRC return and every frame byte are determined by the original inputs. Two independently delivered Saniwa terms cover the complete 984-instruction read-only CRC helper. One constructs its execution and the other proves that every modeled return has the expected checksum and memory effect. The replay base excludes both endpoint proofs. [Hardware CRC A2 verifier](saniwa/crc_read_a2.sh)

The prepared writer also has a kernel proof for the native little-endian word store at fixed and variable offsets, byte assembly in the header and UTF-8 input, and selection of the frame offset. The offset proof relates the emitted XOR-and-compare alignment test to the source’s power-of-two test for every 64-bit argument. The checker re-elaborates the transitive importers of the replaced proofs, replays the two dependent store refutations and compares the final theorem’s axiom inventories. It accepts substitutions only for the pinned release module sources and objects. [Kernel recheck](release/prepared_kernel_words.sh)

```sh
sh formal/native/release/prepared_kernel_words.sh \
  --image "$loadable" --proof "$prepared_input/prepared-crc-machine.json" --out "$work/prepared-kernel-words"
```

Here `prepared_input` is the output directory of the loadable prepared-input check above. The receipt lists the remaining reflected assertions and the source and object digests of the full endpoint dependency closure.

The reader's `OpenPhysical.returned` theorem covers all 35 paths through `frame::open_frame`, including empty payloads and CRC mismatches. It checks all 24 bytes of the returned option on the original input and schema. [Prepared writer](release/prepared_crc_machine.sh) · [Physical frame reader](release/frame_open_physical.sh) · [Native caller and reader projections](release/term_projection/README.md)

The [Makoto reader](release/open_reader/src/main.mkt) checks the two archives,
the signed postcondition and the emitted header and CRC projections. It selects
13 reader modules and their SAT files for replay. The [observer](release/open_reader/observe.sh)
projects the instructions and clauses from the signed inputs. The
[replay driver](release/open_reader/replay.sh) recompiles the selected
sources and asks Lean for the resolved import closure. Makoto
checks that closure and the new register proof before publishing the receipt.
Run `sh formal/native/release/open_reader/test.sh` for a small synthetic
archive check without Lean. The following command uses real proof inputs.

```sh
aggregate="$signed/release-uuid-portable-85"
generation=$(jq -er .proof_directory "$aggregate/release.json")
loadable="$aggregate/library.dylib"
artifact="$aggregate/$generation/source/norito.core"
ofuda="$aggregate/$generation/source/norito.ofuda"
package="$signed/norito"
sh formal/native/release/frame_open_physical.sh "$frames/frame-contracts.json" \
  "$signed/loadable-prepared-crc-25b4ccf4/prepared-crc-machine.json" "$loadable" "$work/open-frame"
bash formal/native/saniwa/crc_read_a2.sh --image "$loadable" --core "$artifact" --ofuda "$ofuda" \
  --proof "$signed/loadable-input-crc-25b4ccf4/prepared-crc-machine.json" --out "$work/crc-a2"
crcgen=$(jq -er .proof_directory "$work/crc-a2/crc-read-a2.json")
bash formal/native/saniwa/crc_read_a2.sh --image "$loadable" --core "$artifact" --ofuda "$ofuda" \
  --proof "$signed/loadable-input-crc-25b4ccf4/prepared-crc-machine.json" --out "$work/crc-replayed" \
  --evidence "$work/crc-a2/$crcgen/evidence"
sh formal/native/saniwa/verify.sh produce --crc-step --image "$loadable" \
  --core "$artifact" --ofuda "$ofuda" --evidence "$work/crc-byte.a2.json" --package "$package" --kamotsu "$kamotsu"
sh formal/native/saniwa/verify.sh replay --crc-step --image "$loadable" \
  --core "$artifact" --ofuda "$ofuda" --evidence "$work/crc-byte.a2.json" --package "$package" --kamotsu "$kamotsu"
```

The portable tail-call proofs independently translate the Core argument and the linked AArch64 instructions for `frame::inspect_header`, `literal::checksum`, `payload::read_length` and `payload::read_count`. Each object covers the argument registers, destination PC, stack pointer and unchanged memory up to the callee entry. Six instruction changes and one source change have kernel-checked counterexamples. The translator also rejects stack-passed arguments and unsupported layouts. [Tail translation](saniwa/tail_goals.sh) · [Controls](saniwa/counterexamples/README.md)

For the saved return-address bytes, use the linked release library, its emitted Core and the same image's stack-guard proofs. The footprint report records the source-bound release, byte counts, instruction addresses, per-family proof digests and any outstanding sites. The receipt distinguishes live stores from instructions unreachable under the source layout or ABI. [Package checker](release/slot_package/README.md) · [Return addresses and SHA compressor stores](release/link_marks/README.md) · [Physical stores](release/store_effects.lean.inc)

The linked call theorem checks all 87 fixed-size arguments at 81 call sites. Six calls may write two arguments simultaneously. Twelve controls drop one of those arguments and fail the register-coverage check. The theorem derives the saved-byte observation from the callee’s memory effects on the private stack and the union of its writable loans. Supply the progress archive containing `physical-returns/` to replay the join. [Call footprint proof](release/slot_call_joint.lean.inc) · [Physical call steps](release/physical_call_loans.lean.inc)

```sh
sh formal/native/release/guard_package.sh "$image" "$core" "$work/guards"
sh formal/native/release/link_slot_memory_package.sh "$image" "$core" \
  "$work/guards" "$work/saved-link-slot" --release "$release/release.json" \
  --progress "$progress_archive" --require-complete
```


The return-address checks cover 274 returns, 189 internal calls and six tail calls in that image. Lean checks all 83 saves and 139 reloads of X30 against the little-endian bytes at entry SP minus eight. A finite normal trace through any sequence of linked tail calls returns to the original continuation. The theorem allows arbitrary register contents after a returning call and arbitrary spill bytes while the slot is dead. A live slot requires isolation from other stores and caller loans. The checker rejects a changed displacement, a lost load, a changed instruction index and a transfer into the wrong routine. [Return-address invariant](release/link_marks/src/main.mkt) · [Paired stack operations](release/return_sites/src/main.mkt) · [Linked call continuations](release/return_sites.sh)


```sh
sh formal/native/saniwa/verify.sh replay --guards --package "$package" --kamotsu "$kamotsu" \
  --image "$image" --core "$package/target/release/norito" --ofuda "$package/target/release/norito.ofuda" \
  --evidence "$work/guards.a2.json"
sh formal/native/saniwa/verify.sh --controls guards "$image" "$core" "$work/guard-controls"
```

The width and alignment bundle compares the complete native returns of `payload::varint_width`, `payload::length_size`, `payload::prefix_width` and `frame::payload_start` with signed Core on their ABI domains. It covers every 64-bit length and alignment. An induction proves that the native XOR comparison recognizes exactly the nonzero powers of two tested by the source alignment guard. The separate loop bundle decodes the two shifts, increment and conditional branch at every optimized occurrence across 13 release routines. Each proof determines the next PC and every general-purpose register and proves termination of repeated backedges. Ten physical instruction mutations have kernel-checked counterexamples, including redirecting the loop, changing fixed-layout widths and replacing the alignment XOR with OR. [Whole-entry propositions](portable_goals/src/main.mkt) · [Loop propositions](saniwa/length_loop.sh) · [Mutation checker](saniwa/counterexamples/README.md)


The padding bundle verifies the caller-visible byte effects of `clear_tail` and `write_length` in both `sha2` and `sha512`. It covers all 60 linked instructions, arbitrary initial block bytes, every length-word value and all 65 or 129 permitted start positions. The length writers must store the source-selected big-endian bytes and leave every other caller byte intact. The zero-tail proofs check both branch destinations, the private stack save and reload, the actual Darwin `bzero` import, and its exact destination and count under the valid block-loan and isolated-stack assumptions. Six altered binaries change an observed caller byte. Two more invalidate the import or return target. [Padding propositions](padding_goals/src/main.mkt) · [Padding counterexamples](saniwa/counterexamples/README.md)

```sh
for family in widths loops padding tails; do
  sh formal/native/saniwa/verify.sh replay "--$family" --package "$package" --kamotsu "$kamotsu" \
    --image "$image" --core "$core" --ofuda "$ofuda" --evidence "$work/$family.a2.json"
done
sh formal/native/saniwa/verify.sh --controls widths "$image" "$core" "$work/width-controls"
sh formal/native/saniwa/verify.sh --controls padding "$image" "$core" "$work/padding-controls"
```

## Negative controls

The [span replay checks](saniwa/span_checks/README.md) compare caller rows,
source updates and both exchanged proof objects. Use `saniwa/verify.sh`
with `--span-replay` or `--span-transfer-replay` for the corresponding archive.

The [Saniwa control generator](saniwa/counterexamples/README.md) covers
the guard, entry, width, tail, padding and streaming CRC refutations. Its
[driver](saniwa/counterexamples/check.sh) reruns the matching decoders and Lean on each change. The [Unit generator](unit_proofs/README.md)
checks the entry and leaf observations before kernel replay. Run
`formal/native/unit_proofs/test.sh` for the focused controls.

The [image controls](image_controls/src/main.mkt) and
[encoder controls](encoder_controls/src/main.mkt) generate private copies
of linked code and metadata. The existing symbolic executors and Lean
check the changed programs. Use a matching build for each control.
The historical closed-call check expects fixed instruction sequences
and the package check expects a direct call to `payload::get_span`.
The optimized `text::copy` layout can also differ at instruction 36.
The [caller controls](image_controls/src/callers.mkt) enumerate 50 changes
and 17,760 argument tuples. [Checked calls](checked_calls/README.md)
interprets the linked callers and captures arguments before each call.
[Checked buffers](checked_buffers/README.md) checks the array and nested
field paths and prepares the mutation inputs. The [driver](span_calls.sh)
first checks each original routine.
An unsupported original or an edit outside the function stops the check.
`image_controls/test.sh` compares all 50 packets against the original
driver on a fixed table, independent of which library build is available.
See the [measured results](../../docs/native-proof-tasks.md#store-replay-and-linked-image-controls-on-2026-12-28).

```sh
sh formal/native/text_copy.sh --mutations --image "$work/rebuild/library.dylib" --core "$work/rebuild/library.core.json"
bash formal/native/core_closed.sh edits "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
sh formal/native/span_calls.sh --mutations "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
bash formal/native/core_verify.sh --mutations --core "$work/rebuild/library.core.json" --object "$work/rebuild/library.dylib"
sh formal/native/prepared.sh --mutations --image "$work/string-benchmark" --core "$work/rebuild/library.core.json"
sh formal/native/encoder_frame.sh --mutations "$work/string-benchmark"
sh formal/native/prepared.sh --mutations --release --image "$work/release-string-benchmark" --core "$work/rebuild/library.core.json"
sh formal/native/encoder_frame.sh --mutations --release "$work/release-string-benchmark"
sh formal/native/sha_mutations.sh "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
bash formal/native/core_closed.sh mutations "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
sh formal/native/faults/mutations.sh --image "$archive/library.dylib" \
  --core "$archive/norito.core" --ofuda "$archive/norito.ofuda"
composition_archive=$(jq -er .proof_directory \
  "$work/release-composition/composition.json")
sh formal/native/release/composition_mutations.sh "$work/release-composition/$composition_archive"
sh formal/native/rup_check/test.sh
```

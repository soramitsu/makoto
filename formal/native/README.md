# Checking the linked Norito ARM64 code

The verifier takes a Darwin arm64 Mach-O library and the Norito source certificate. It regenerates canonical Core, reproduces the linked image byte for byte, replays the source proofs, and checks properties of the instructions in that image. Its coverage report lists every Core entry, its normal-return proofs and the properties still open. A separate input accepts the executable used in the Rust comparison.

For signed Norito revision `5d44e69281dcc1b52056e0fe1913ba0489f5c8ad`, the archived combined run accepted the 2,747 source obligations, normal-return evidence for 147 of 147 concrete Core entries, and the three compiler-generated routines. The 150 linked routines contained 11,400 instructions. Their call graph permits at most four nested internal calls and 131,504 bytes of combined internal stack. The library SHA-256 was `8b7d60b4db8da6fb86848be448c5a9b19cabe80372f3c04439911d63d0360f44`. With the measured executable supplied, the run also checked the complete compact String encoder and its prefix and CRC64 callees. All 182 benchmark case/process medians favored Makoto on both clocks. [Current source proof coverage](../../docs/native-proof-tasks.md) · [Benchmark method and timings](../../examples/norito/benchmark/typed.md)

## Reproduce the checks

On Darwin arm64, use the compiler and Kamotsu build that produced the Ofuda, the signed library checkout, Apple Clang, Python 3.11 or newer, and the Lean toolchain pinned by the repository. Build the Lean libraries with `(cd formal/lean && lake build Makoto Makoto.Crc64Fold Makoto.NativeLoops Makoto.SourceAudit Makoto.Utf8Pairs)`. The [Norito source verification guide](../../libraries/norito/README.md) gives the commands for producing the certificate and Core artifact.

Run the following at the Makoto repository root. Set `compiler` and `kamotsu` to the archived executables for the certificate you are reproducing.

```sh
work=target/norito-native
compiler=/path/to/archived/makotoc
kamotsu=/path/to/archived/kamotsu
python3 formal/native/norito.py build --compiler "$compiler" --out "$work/rebuild"
python3 examples/norito/benchmark/typed.py --iroha ../iroha --target-slot norito-conformance \
  --archived-compiler "$compiler" --processes 7 --samples 31 --mib 4 --prevalidated-sweep \
  --save-binary "$work/string-benchmark" 2>&1 | tee "$work/string.log"
python3 formal/native/norito.py verify --compiler "$compiler" --kamotsu "$kamotsu" \
  --image "$work/rebuild/library.dylib" --benchmark-image "$work/string-benchmark" \
  --benchmark-log "$work/string.log" --require-entries --out "$work/verified"
```

`coverage.json` binds the report to the presented image, Core and Ofuda. A successful ordinary run means every recorded check passed. `--require-entries` checks coverage of all concrete Core entries. An optional `--benchmark-log` checks every case on both clocks against the saved executable digest. `--replay-core` accepts a prior `core-proofs/core-results.json`, and `--replay-frame` accepts a prior `prepared-frame` directory. Both modes regenerate the obligations and check retained refutations against the new CNFs.

`--require-complete` additionally requires package-wide functional refinement and returns a failure while it is open. The report identifies a separate proof directory for each successful run. It contains the concrete library, source certificate, source evidence directory, canonical Core, individual proof modules, portable native evidence and verification-source digests. The artifact check runs offline and adds no instructions to the timed code.

## Replay native evidence in Saniwa

Saniwa checks the exported entry adapter and each closed, capability-free Unit routine that compiles to two instructions. It decodes both words and verifies the return register, status, stack and caller memory. Eight symbolic proofs compare canonical Core with the linked instructions for byte equality, iterator bounds, boolean writes, fit and width predicates, Unicode scalar validity, array stride and Text length. The boolean writer compares the final byte at an arbitrary caller-memory address. On the signed library, Saniwa also checks the hexadecimal digit conversion for every 16-bit checksum and index. Its strict producer and independent replayer accepted 20 entry objects on the release image and 16 on the checked image. Changing its ASCII adjustment from 55 to 54 fails on each image. For release SHA-256 and SHA-512 rotations, Saniwa checks the full symbolic result against the two linked instructions. The proof covers every source-defined count and accounts for the register mask used by AArch64 RORV. Replacing the count register with the data register makes input (1, 2) disagree for both widths. The two symbolic interpreters and the Mach-O reader generate the statements. Saniwa independently elaborates them and checks every supplied proof term against its own base. Each object's identity binds its goal, final image, canonical Core and source Ofuda. These objects establish part of the package's native witness.

To independently replay an archive from the combined command above, run the following from the repository root. Kamotsu first regenerates and rechecks the source obligations using the adjacent `norito.evidence` directory. Saniwa then checks the native proof terms with a freshly constructed base.

```sh
proof=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["proof_directory"])' "$work/verified/coverage.json")
archive="$work/verified/$proof"
python3 formal/native/saniwa/verify.py replay --kamotsu "$kamotsu" \
  --image "$archive/library.dylib" --core "$archive/norito.core" --ofuda "$archive/norito.ofuda" \
  --evidence "$archive/saniwa-native/native.a2.json"
```

The same command with `produce` writes a new bundle after every proof passes. A full qualification can consume a saved bundle with `--replay-native-a2 PATH`. To run the negative controls against the native proofs, invoke `formal/native/saniwa/mutations.py` with the same image, canonical Core, Ofuda and evidence arguments.

## What the verifier checks

* The library exports a retained address table for every concrete Core function. The reader checks the export trie, table bytes, rebases, symbol addresses and function boundaries. The immutable instruction and constant sections have no loader fixups. The separately linked benchmark has its own image digest and specialized instruction paths.
* For every library routine, the Lean flow checker decodes the instruction words, follows all normal branches, checks call destinations, and establishes a 16-byte aligned stack invariant. It verifies restoration at each normal return and tail call. A second kernel-checked invariant bounds total stack consumption along any chain of internal direct calls and tail calls. It combines each instruction’s live stack depth with its actual callee’s bound. This property covers arbitrary-length paths. It depends on returning callees obeying the ABI.
* The generic translation validator interprets Core and lifts ARM64 instructions into symbolic equations for values and memory. It reports the input domain of each result. Decoder checks include malformed encodings and result discriminants where their source contract admits those inputs. Several routines have independent proofs from two methods. [Core translation and proof replay](core_proofs.md)
* The dedicated checks cover CRC folding, literal CRC-16, NEON UTF-8, owned text, binary framing, collections, backpatches, and SHA-2 initialization, compression, streaming and finalization. They check the corresponding linked instructions, data tables, calls and ABI layouts. CRC64 is bound to the Ukehi definition of Norito’s wire checksum. The output records which routines and specialized paths each check covers.
* The timed encoder has a separate proof from entry to return. Its preflight covers all 64-bit stored lengths, alignments and capacities. On valid disjoint buffer loans, the successful instruction paths write the compact length prefix, text, schema, layout flags, zero padding and CRC64-XZ and return the exact frame size. Both rejection paths return zero and preserve caller memory. The verifier checks the two specialized callees in the measured executable.
* All 103 checked diagnostic blocks submit their certified message and span to Darwin `fwrite` on stderr and pass the expected status to `exit`. The blocks name 83 distinct Core obligations. Lean checks the paired calls, rejects jumps into the middle of a diagnostic and proves that a finite run issues at most one diagnostic write. A normally returning run issues zero.
* The checked Darwin arm64 image of signed Norito revision `00df954352c51397df1f71b945fa8a89d22876c5` has guard correspondence for all 103 diagnostic blocks and all 83 distinct Core obligations. Sixty blocks have proofs from entry or an entry prefix, including scalar reads, wide reads and writes, field setup, byte copies, array reads and writes and the closed map fixture. For the four fixed-width character and tag writers, every path from entry to cursor overflow requires both four available bytes and a wrapping cursor addition. The proof recovers length and cursor from the slice and encoder ABI, including the tag writer’s vector descriptor spill. The public array readers and writers check capacity by dividing by the layout stride. The proofs derive the reader’s wrapped one-byte lag from the ABI cursor, including cursor zero, and show that every writer iteration has space for the entire header and payload byte. The copy proofs cover all offsets and counts, the scalar and vector prefixes and the first failing slice when both bounds coincide. The closed map proof relies on its returning callee preserving shared bytes and callee-saved registers. The UTF proof covers eleven diagnostics across arbitrarily many chunks and the descending tail. It checks the normal fast region, the loop-carried cursor and the linked helper target, assuming the source and native `utf8_block` calls return the same predicate result. The remaining 43 require explicit Core operand/register or loop-counter bindings at the decoded guard. Deriving each such binding from the function ABI remains open. Run `formal/native/faults/verify.py` with the checked image, canonical Core and source Ofuda. The companion `mutations.py` changes real instructions, branch targets, message spans and exit arguments. [Diagnostic checker](faults/verify.py) · [Core and operand bindings](faults/selection.py) · [Derived registers and control paths](faults/remaining.py) · [Lean control proofs](faults/Decisions.lean)
* The exported library entry adapter returns the signed synthetic Unit entry’s status of zero and preserves caller memory, SP and X1–X30.

Each check uses the instruction and ABI semantics in this directory. Some specialized checkers match reviewed instruction sequences or signed Core shapes. Others translate each reached operation or symbolically execute it. The trusted base includes these lifters, the Mach-O reader, Lean’s kernel and the specified Darwin ABI, library-call and memory semantics. Source contracts and valid loans supply bounds and disjointness. Hardware must implement the modeled instructions. The qualification applies to the reproduced Darwin arm64 image. Package-wide S3 also requires a single theorem composing entry domains, return effects, normal progress and matching source-fault observations, and Saniwa replay of the complete native witness for the shipped artifact. The source certificate remains at S0.

## Release-mode library

The release checker regenerates the same canonical Core, builds a separate library with `makotoc emit-c --release` and replays the source Ofuda. It computes the release call graph from the linked words and checks return and memory effects on the stated domains. The proofs include the optimized prefix and field writers, span and collection readers, SHA functions, UTF-8 fast paths, CRC loops, and the private literal validation cache. The source Ofuda's assurance stage is S0.

```sh
python3 formal/native/release/verify.py --compiler "$compiler" --kamotsu "$kamotsu" \
  --require-entries --out "$work/release-verified"
```

Supply `--image PATH` to require byte-for-byte reproduction of a presented release image. To replay existing objects, use `--replay-scalar` and `--replay-encoder` for the scalar manifests, `--replay-native-a2` for the Core-bound entries, and `--replay-call-graph` for the whole-image call graph. The `proof_directory` in `release.json` contains the source evidence, linked library, generated C, proof modules and per-entry dependencies. The release library SHA-256 for these measurements was `7995f3124b32156b99df2491570ee8afc434de10da7570d2467cb9b6b93213a3`.

The release replay accepted all 2,747 source obligations and every one of the 147 Core entries on its recorded input domain. It identified and verified all three compiler-generated routines. The native library contained 11,141 instructions. The call-graph kernel replay checked 97 evidence objects, including the 250 direct calls and tail transfers across routine boundaries or into Darwin stubs. The width computations for compact prefixes reach RET within 41 instructions on every 64-bit input.

The interprocedural verifier reproduces the release image, checks its source certificate again, and derives its call-site inventory directly from the linked words. It records which argument, loan, loop and failure properties each proof establishes. Local instruction bounds count instructions executed by the named routine. Transitive bounds also count its internal callees. Both use the specified Darwin import contracts.

```sh
archive=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["proof_directory"])' \
  "$work/release-verified/release.json")
python3 formal/native/release/composition.py --library "$work/release-verified/$archive" \
  --compiler "$compiler" --kamotsu "$kamotsu" --out "$work/release-composition"
```

The verifier requires evidence for every decoded transfer. At 175 of the 192 internal sites the caller satisfies the callee’s domain, and 17 sites are unreachable on their admitted domains. Of the 58 direct Darwin transfers, 17 have proved memory operands, 10 are unreachable and 31 select the stack-check failure handler on a guard mismatch. Both indirect stack probes request the exact allocation their callers subsequently make. A separate Lean theorem proves that all 31 guarded routines preserve each of the eight saved canary bytes under their recorded stack and loan contracts. It includes writes through borrowed pointers, private stack frames, and memory calls. The final replay instantiates those write proofs at all 31 epilogues. Across 41 admitted variants, the actual reload, compare and conditional branch reach the normal successor under a stable process guard and restored frame pointer. Darwin libc semantics and the validity of incoming memory loans are hypotheses. The archive records the caller, callee, instruction address and proof family in `calls.json` and `imports.json`.

The progress report identifies each entry by its address in the release image and lists the entries that still need an entry-to-exit proof. It distinguishes bounds on the entire call from bounds on instructions in the caller while its callees run. On the 153-entry streaming package, the current pin and the optimized library each have entry-to-return proofs covering the frame reader, both frame writers and the encoder that seals a frame. The reader checks every byte of padding. The writers prove the actual arguments passed to the header and CRC routines and include their termination. Seven compiled frame tests exercise the linked calls. [Frame reader proof](release/frame_open_progress.py) · [Frame writer proofs](release/frame_seal_progress.py) · [Frame test proofs](release/frame_fixture_progress.py)

* The instruction-level control-flow proof bounds entire call chains for 42 Core entries. For 94 Core entries it bounds the caller’s own instructions when callees return or take their specified terminal exit.
* SHA-256 and SHA-512 compression return after exactly 2,945 and 4,801 instructions, including RET. Fourteen streaming byte phases include the cost of their compressor calls. The complete SHA-256 finalizer takes at most 5,959 linked instructions, including both possible compression calls and its final return or Darwin failure transfer. Five complete callers include the byte phase and every reached compressor or finalizer, from function entry to return or terminal exit. They cover both streaming updates, both SHA-256 digest widths and the Norito schema hash. Reversing the header’s zero test invalidates the phase certificate. Replacing the first loop branch in either compressor creates a reachable infinite loop.
* Twenty encoder and payload leaf routines return within 70 to 184 instructions on every input satisfying their Core contracts. Lean checks the coverage of the symbolic paths, and their unsatisfiability certificates replay independently. For each of three compact-width routines, 41 instructions suffice even at the largest 64-bit input.
* The SIMD UTF-8 validator covers every 64-bit choice of slice bounds. Its bound is 88 times the nonnegative span length plus 404 instructions, including the scalar tail of at most 297 instructions. The public payload wrapper adds ten instructions.
* Eighteen reader and collection entry proofs follow the real branch and call targets, including nested map decoding. The prefix decoder has a separate 131-instruction bound across all input bytes and branches. Freezing the shift used by the compact decoder invalidates its progress certificate.
* On bounded disjoint slices, `payload::copy_bytes` uses 14 linked instructions for an empty copy and 22 otherwise. `text::copy` uses 11 and 23 respectively. The counts include the call to Darwin’s returning `memcpy` and the final RET.
* The owned Text assignment returns within 5,767,519 instructions, including UTF-8 validation. The proof covers oversized and invalid input, empty strings and successful copies on disjoint input and output loans. Finishing a reserved encoder field takes at most 271 instructions, including the payload backpatch. The array reader covers all three layouts and takes at most 123 instructions per output element plus 37. [Text assignment](release/text_assign_progress.py) · [Encoder backpatch](release/field_wrapper_progress.py) · [Array reader](release/array_read_progress.py)
* Both CRC-16 prefix routines terminate for every valid prefix length, including the PMULL and scalar loops. The release library’s CRC64-XZ entry also terminates, including all 12 loops of its 1,025-instruction hardware helper. Changing one byte-loop branch produces an infinite loop for a ten-byte input.

Package-wide S3 still requires a proof connecting the admitted inputs, memory effects, termination and source faults, and independent replay of the complete native witness.

```sh
image="$work/release-verified/$archive/build/library.dylib"
core="$work/release-verified/$archive/build/library.core.json"
python3 formal/native/release/guard_package.py "$image" "$core" "$work/release-guard-package"
python3 formal/native/release/library_progress.py "$image" "$core" "$work/library-progress"
```

On signed revision `cf2f34d6`, the linked Darwin library has 153 Core entries and SHA-256 `e124efbea0406bb3457e01b7db446853883571bd9bd63668af6733b966b618dc`. The streaming-header proof checks all 32 bytes of its native result for every header and inclusive payload limit. The seeded CRC range proof checks both rejections, empty ranges, each byte read and termination of every positive range. Its positive path executes exactly `20 + 11 * (end - start)` instructions. Both proofs use the bytes of this library. The strict progress index covers all 153 Core entries and all three compiler-generated routines in this library. It checks the entry addresses and rejects a missing whole-entry proof. To list incomplete work, the inventory accepts a partial set of same-image receipts with `--index-replays MANIFEST --allow-partial-index` and lists every pending family. [Bounded header checker](release/streaming_header.py) · [Segmented CRC checker](release/streaming_range.py)

For the same streaming pin, the seeded CRC theorem also relates the linked reply to Ukehi’s generated `sf_continued` definition for arbitrary initial CRC, prefix, selected bytes and suffix. The source bridge independently replays the generated definitions and the native range proof. The native field-backpatch proof covers 48 input classes and takes at most 236 caller instructions under the Darwin memory contract. The header writer takes at most 142 instructions without padding and 145 with padding, including its linked little-endian word writer. The seven compiled frame fixtures return the expected Unit value, including the two streaming fixtures. The release frame reader’s 35 path predicates cover the admitted inputs and check that the actual call passes the protocol maximum of 67,108,864 bytes. [CRC source bridge](release/streaming_range_contract.py) · [Field progress](release/field_progress.py) · [Frame reader](frame_read.py)

The current pin’s measured executable has 332,220 bytes of instruction text identical to the executable from the earlier proof. The equivalence checker compares file-backed sections, zero-fill layout, loader bindings, the ARM64 code bytes and the Core preflight proposition. It verifies both Darwin signatures. The only file differences it accepts are the UUID, local compiler symbol number spellings and the signature blob. The prior proof of frame contents and termination therefore carries over to all ten input partitions under the same ABI contract. Changing one encoder instruction, one CRC table byte or the padding import invalidates the comparison. [Executable-equivalence checker](release/benchmark_equivalence.py)


The separately linked release benchmark inlines the prefix write. Its native verifier checks all 64-bit input sizes, capacities and alignments, then checks eight success partitions and both rejection paths against the exact timed executable. It follows the actual stores of each compact-prefix byte, all header fields and the final CRC, and verifies the hardware CRC-and-copy helper. Every admitted path returns. Successful encodes execute at most 299 caller instructions and one or two terminating CRC calls. Rejections take at most 110 caller instructions and make no CRC calls. These counts exclude time inside Darwin’s padding call. The build log identifies both the linked image and the benchmark program’s Core. Regenerating the native preflight proposition from that program yields the same proposition as the signed library Core. The optimized benchmark executable has SHA-256 `aa1ac21d6aefc920517bb39c8489666a7c9772abdecb7debb424494e494e6e42`. Its CRC helper has 974 instruction words and nine proved loops. The separately linked library has 984 helper words and nine proved loops. The ordinary signed-source build reproduced every byte of that executable. In the repeat run, median thread CPU speedups across the 44 size-and-text cases were 3.20×–4.54× for 0–63 bytes and 1.48×–3.49× for 64–65,492 bytes. Makoto won all 272 process/case comparisons on both CPU and elapsed time. The preceding run of the same binary won all 272 on CPU and 268 on elapsed time. [Measurement details](../../examples/norito/benchmark/typed.md#release-mode-prevalidated-strings)

```sh
python3 examples/norito/benchmark/typed.py --iroha ../iroha --target-slot norito-conformance \
  --archived-compiler "$compiler" --release --processes 7 --samples 31 --mib 4 --prevalidated-sweep \
  --save-binary "$work/release-string-benchmark" --save-core "$work/benchmark.core.json" 2>&1 | tee "$work/release-string.log"
python3 examples/norito/benchmark/typed.py --run-binary "$work/release-string-benchmark" \
  --prevalidated-sweep short --processes 5 --samples 15 --mib 1 > "$work/short-string.log"
python3 formal/native/release/benchmark.py --image "$work/release-string-benchmark" \
  --core "$core" --benchmark-core "$work/benchmark.core.json" \
  --log "$work/release-string.log" --short-log "$work/short-string.log" \
  --record-all --out "$work/release-string-qualified"
```

## Optimized release qualification

For signed Norito `00df9543`, SHA-2 `cd075577` and SIMD UTF-8 `09845600`, the independent source verifier accepted all 2,804 obligations and reproduced canonical Core `f578fa16…ba6c79b`. The emitting compiler's ordered goal IDs, propositions, classes, source locations, dependencies, definitions and empty assumption ledger match the source certificate.

The optimized ARM64 library `a6eb2198…e4cb50` has 11,288 instructions. On their stated ABI domains, all 153 Core entries and three generated routines have entry progress and normal-return/effect checks. The call-site proofs cover all 195 internal transfers, 60 direct imports and two Darwin stack probes. Saniwa independently replays a source-bound object for each of the 33 protected routines. The objects check the actual process-guard and spill loads, compare operands, both conditional branch destinations and the call target on failure. Changing a comparison to test the same register twice, inverting its condition or redirecting the fatal call invalidates the proposition. [Native entry and effect checker](release/normal_effects.py) · [Portable guard propositions](saniwa/guard_goals.py)

The return-address checks cover 274 returns, 189 internal calls and six tail calls in that image. Lean checks all 83 saves and 139 reloads of X30 against the little-endian bytes at entry SP minus eight. A finite normal trace through any sequence of linked tail calls returns to the original continuation. The theorem allows arbitrary register contents after a returning call and arbitrary spill bytes while the slot is dead. A live slot requires isolation from other stores and caller loans. The checker rejects a changed displacement, a lost load, a changed instruction index and a transfer into the wrong routine. [Return-address invariant](release/link_register.py) · [Paired stack operations](release/link_pairs.py) · [Linked call continuations](release/call_frames.py)


```sh
python3 formal/native/saniwa/verify.py replay --guards --package "$package" --kamotsu "$kamotsu" \
  --image "$image" --core "$package/target/release/norito" --ofuda "$package/target/release/norito.ofuda" \
  --evidence "$work/guards.a2.json"
python3 formal/native/saniwa/guard_mutations.py "$image" "$core" "$work/guard-controls"
```

## Negative controls

The controls change linked code or metadata and require the appropriate checker to reject the change. They operate on temporary copies. The following exercise the library image and the timed encoder.

```sh
python3 formal/native/image_tests.py "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
python3 formal/native/core_mutations.py --core "$work/rebuild/library.core.json" --object "$work/rebuild/library.dylib"
python3 formal/native/prepared_mutations.py "$work/string-benchmark" "$work/rebuild/library.core.json"
python3 formal/native/frame_mutations.py "$work/string-benchmark"
python3 formal/native/sha_mutations.py "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
python3 formal/native/package_closed_mutations.py "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
python3 formal/native/faults/mutations.py --image "$archive/library.dylib" \
  --core "$archive/norito.core" --ofuda "$archive/norito.ofuda"
composition_archive=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["proof_directory"])' \
  "$work/release-composition/composition.json")
python3 formal/native/release/composition_mutations.py "$work/release-composition/$composition_archive"
python3 formal/native/rup_tests.py
```

# ARM64 qualification and its Lean dependencies

The qualification target is a **particular linked Darwin ARM64 Mach-O image** and its corresponding canonical Norito Core and source Ofuda. The drivers rebuild the image and run the certificate verifier before admitting machine evidence. The new Makoto source checker can discharge source obligations. The machine-level proof families below still have their own models, proof formats and checkers. [Checked-build driver](../formal/native/norito.py) · [Release driver](../formal/native/release/verify.py)

| Qualification work | Checker and retained evidence |
| --- | --- |
| Core entry results and effects | Two symbolic interpreters translate Core and decoded ARM64 instructions to a Lean proposition. The per-entry module checks the specified ABI domain, applicable return paths and observed results. Ordinary obligations use kernel proofs. Bit-vector obligations use a restricted reflected assertion and independently replay the generated DIMACS and LRAT proof. Both paths run `leanchecker`. `core-results.json` records Core, code and obligation digests, method and dependencies. [Entry driver](../formal/native/core_verify.py) · [Axiom audit](../formal/native/core_axioms.lean.inc) · [LRAT replay](../formal/native/core_lrat.py) |
| Whole-image control, stack, effects and checked faults | The image decoder and specialized Python lifters instantiate Lean models for control transfers, stack preservation, fault rendering, and algorithm-specific return or memory effects. The checked-build suite combines entry evidence with models for CRC, SHA, Unicode, frames, collections and the entry adapter. `coverage.json` names the entry, admitted domain, dependencies and gaps. [Suite](../formal/native/native_suite.py) · [Control-flow model](../formal/native/Flow.lean) · [Fault verifier](../formal/native/faults/verify.py) |
| Native A2 objects | Python derives native goals from actual instructions and certified Core. The Rust Saniwa example produces or replays a bundle against a regenerated base. The release call graph has a separate A2 bundle derived from linked transfers. These objects use the Saniwa Lean proof format. [Native A2 driver](../formal/native/saniwa/verify.py) · [Saniwa harness](../crates/saniwa/examples/norito_native.rs) · [Release call graph](../formal/native/release/call_graph.py) |
| Release composition | The release checker rebuilds with release code generation and verifies its own image and entry domains. The composition driver replays the source certificate, derives transfers from linked bytes, aggregates per-site domain and reachability evidence and records callee and import assumptions. Its outputs include `release.json`, `composition.json`, `calls.json` and `imports.json`. [Release verifier](../formal/native/release/verify.py) · [Composition driver](../formal/native/release/composition.py) |
| Progress and normal returns | The progress driver checks finite execution for linked scalar, SHA, CRC and UTF-8 routines and records which Core entries still need full termination proofs. A separate checker proves preservation of saved stack canaries and takes each epilogue through its normal branch under the Darwin ABI. [Entry progress](../formal/native/release/library_progress.py) · [Stack guards](../formal/native/release/guard_package.py) |
| Timed executable | The benchmark executable is a separately linked input. The verifier checks the specialized String frame encoder, preflight, prefix writes and hardware CRC on that executable and binds the result to its image and timing log. Library entry evidence alone cannot identify those instructions. [Benchmark verifier](../formal/native/release/benchmark.py) · [Reproduction commands](../formal/native/README.md) |

## NiuePay reconciliation benchmark

The [batch audit](../formal/native/reconciliation/README.md) targets the
retained benchmark executable. On the `7f2d9dfc` Darwin ARM64 build, the
182 instructions of `record_batch` lift to ten entry paths and 47 paths
from a loop head. The [entry and iteration proofs](../formal/native/reconciliation/Linked.lean.in)
establish the two local equations used by [loop induction](../formal/native/reconciliation/Batch.lean).
The [amount proof](../formal/native/reconciliation/Totals.lean) covers all
seven totals, including both spill slots on a late overflow. The
[chunk theorem](../formal/native/reconciliation/Chunks.lean) composes
successive calls with the same accumulators, including the million-row
partition. The [Rust adapter](../formal/native/reconciliation/wrapper.py)
checks 77 instructions with ten rejecting paths and one call path. The
[timed closure](../formal/native/reconciliation/driver.py) checks 281
more instructions, recovering the 16 constant ranges and both assertions
at each site. The [normal-return theorem](../formal/native/reconciliation/Timed.lean.in)
uses these ranges and the checked results of the wrapper calls.

The [instruction decoder](../formal/native/reconciliation/Decode.lean) and
[interpreter](../formal/native/reconciliation/Machine.lean) independently
reduce the linked words in Lean. The [wrapping variant](../formal/native/reconciliation/CarryExecution.lean.in)
has 179 linked instructions, 40 branch destinations, ten entry paths and
22 loop paths. Its 128-byte frame uses three spilled limbs and a spilled
column pointer. The [joint proof](../formal/native/reconciliation/Bridge.lean)
compares the two machines with their respective Core interpretations.
The [audit commands](../formal/native/reconciliation/README.md#comparing-the-two-releases)
also compare the decoded operands with LLVM.

The [payment variant](../formal/native/reconciliation/README.md#payment-validation-and-column-bytes)
has 187 linked words, 39 branches, ten entry paths and 20 iteration paths.
Its 112-byte frame spills the last two payment limbs. The [byte-backed
machine](../formal/native/reconciliation/ByteBatch.lean) reads the eight
input columns inside an accepted wrapper range. Under initialization,
alignment, nonwrapping and separation assumptions it agrees with the row
machine. The [composition](../formal/native/reconciliation/PayBridge.lean)
covers one call with local writes, plus 16 successful calls on stable
columns. Byte addresses for all descriptors, spills and output values
throughout execution still need a full machine-level memory proof.

The [batch capacity variant](../formal/native/reconciliation/README.md#batch-capacity)
adds a second loop to that implementation. Its 290 linked words contain
69 branch destinations counted by site. The selector reaches instruction
68 or 130, or handles a bad shape or empty batch. In the 112-byte frame
the two heads use different registers and spill locations. The
[iteration interpreter](../formal/native/reconciliation/RoomIteration.lean.in)
checks 13 fast paths and 20 checked paths. The [execution proof](../formal/native/reconciliation/RoomExecution.lean)
ties the capacity assumption at each reached fast head to the initial
test and previous rows. At the shared epilogue, [six paired stores](../formal/native/reconciliation/RoomWriteback.lean)
write a little-endian 96-byte record, including the spilled low word.
The [return trace](../formal/native/reconciliation/RoomTrace.lean) connects
each returning execution to that store bank or to the direct restore
for a malformed shape. [Ledger completion](../formal/native/reconciliation/RoomLedger.lean)
constructs a successful 16-call execution for a million valid rows and
an initially zero record.
The input model assumes stable columns separated from the output and
stack. Descriptors, local slots and registers still use a tagged model.

The audit trusts the binary reader, byte export, Core translator, instruction
semantics, tagged memory model, Rust adapter and closure lifts, and ABI
preconditions. Construction of the captured column vectors,
the surrounding clock and scheduling loop, the assertion handler and
other targets remain outside the theorem. This is a
separate unreviewed S0 library rehearsal. It contributes no entries to
the Norito release inventory.

## Optimized signed release

Signed Norito `00df9543` generated Core `f578fa16…ba6c79b`. Independent source verification accepted all 2,804 obligations. The loadable optimized library (`25b4ccf4…e268cb`) has 153 Core entries, three compiler-generated routines and 11,288 instructions. [Source release](native-proof-tasks.md#signed-norito-qualification) · [Native release reproduction](../formal/native/README.md#optimized-release-qualification)

| Property | Checked coverage |
| --- | --- |
| Normal execution and memory effects | Every entry has a finite-execution proof on its stated domain. Independent replay reproduced 155 effect rows across 11 proof families and all three generated routine contracts. [Native effect replay](../formal/native/release/normal_effects.py) |
| Call continuations | The linked register, stack depth and caller/callee instruction records cover all 274 returns, 189 internal calls and six tail calls. There are 83 paired saves and 139 paired loads of the incoming X30. Each uses the exact eight bytes starting at entry SP minus eight. The isolation proof accounts for all 726 indirect store PCs and all 87 fixed-size argument windows at 81 calls. Six calls may write through two arguments. The SHA-256 and SHA-512 compressor proofs follow 2,945 and 4,801 execution steps respectively. [Saved-slot proof](../formal/native/release/link_slot_memory_package.py) [Register invariant](../formal/native/release/link_register.py) · [Byte memory](../formal/native/release/link_pairs.py) · [Continuations](../formal/native/release/call_frames.py) |
| Store operands | The kernel checked the decoded address, source registers, width, and writeback against independent LLVM disassembly for all 1,614 stores, including 707 paired stores. The byte-memory model defines each written byte. The linked trace checker derives the integer-register destinations and stack-pointer adjustment for each fetched store. Five operand mutations change the predicted byte, address or writeback. [Decoder and comparison](../formal/native/release/store_effects.py) · [Linked store steps](../formal/native/release/linked_store_step.lean.inc) |
| Portable native entries | Saniwa independently replayed 85 objects for this optimized image. These cover 22 base entries, 33 guards, four width and alignment entries, 16 inlined loops, four SHA padding helpers, four tail calls and two stateful encoder callers. For the tail calls, the proof checks the computed argument, the other registers including X8 and X30, the stack pointer, memory and destination PC against the signed Core. A separate 99-object bundle covers the call graph. The checked library has 18 base entries. [Portable entry generator](../formal/native/saniwa/goals.py) · [Tail-call translation](../formal/native/saniwa/tail_goals.py) |
| Checked diagnostic selection | The checked image has 103 diagnostic blocks for 83 distinct Core fault obligations. For every block, the verifier derives the guard from the function entry or a checked execution prefix on its stated ABI domain. The proofs include field and span bounds, scalar and vector frame copying, UTF-8 validation and literal formatting. Changing the exit status in each of the 103 blocks was rejected individually. [Fault verifier](../formal/native/faults/verify.py) · [Frame copy](../formal/native/faults/FrameCopyFaults.lean) · [Literal formatter](../formal/native/faults/FormatFaults.lean) |
| Array writes | The reader and writer proofs checked all 12 indirect store sites. Seven can execute on typed layouts. Five writer sites are unreachable for every admitted stride. The compiler may write only within the mapped output slice along the reached paths. [Machine proof and mutation controls](../formal/native/release/link_slot_memory_arrays.py) |
| ABI argument and private-stack writes | For 417 indirect stores across 65 routines, the kernel executes the decoded byte write and proves preservation of the caller’s saved return address. Of those stores, 317 target an incoming loan and 100 target the private stack. The theorem uses mapped, nonwrapping loan and stack bounds. [Register origins and physical store proofs](../formal/native/release/link_slot_memory_arguments.py) |
| Signed frame specifications | All eight public frame functions have machine-result proofs against regenerated source definitions. The reader takes its input and schema from a single physical heap. All 35 reader paths return the source result in the 24-byte option and preserve both loans. The two frame writers compare the returned option and the full caller buffer using the linked CRC helper’s output. The helper proof covers its 984 instructions and rejects 51 mutations. [Frame contracts](../formal/native/release/frame_contracts.py) · [Hardware CRC](../formal/native/release/crc64_memory.py) |
| Read-only hardware CRC | The physical helper proof starts with the scalar prologue, follows the 16-, 8-, 4-, 2- and single-lane folds, and checks the final scalar table reads and return. Each selected vector load consumes its portion of the input exactly once. The count and data witnesses identify the physical tail pointer, remaining bytes and Barrett residue on the same execution. Every modeled return agrees with CRC64-XZ for its mapped input. [Read schedule](../formal/native/release/crc_read_schedule.py) · [Complete helper](../formal/native/release/crc_full_read.lean.inc) |
| Streaming CRC byte update | A Saniwa proof covers all typed values of the previous CRC and incoming byte for the 13 instructions of `frame::extend_crc`. Lean normalizes the native and Core nibble lookups in its kernel. Four counterexamples cover a shifted operand, a missing complement, changed lookup data and a changed source return. [Proof script](../formal/native/saniwa/crc_step.lean.inc) · [Counterexamples](../formal/native/saniwa/crc_step_controls.py) |
| Physical frame reader | The 83 instructions of `frame::open_frame` yield the signed 24-byte option in all 35 modeled paths. The CRC call uses the original input at the signed payload offset and its exact remaining length. The proof covers bypass and rejection paths, and preserves memory outside the result and the private 160-byte stack window. [Physical reader and mutation checks](../formal/native/release/frame_open_physical.py) |
| UTF-8 results | For every pair of 64-bit span bounds, the public validator’s W0 agrees with the two signed return clauses. The proof covers scalar and 16-byte SIMD execution on the same mapped byte slice. The private word scanner separately agrees with its signed scan definition. The checkers rejected 29 changed machine instructions and four changed source specifications across the two gates. [Public validator](../formal/native/release/utf8_result.py) · [Private word scanner](../formal/native/release/utf8_words_result.py) |
| Byte-slice string results | Signed success and failure contracts cover all layouts, all 24 bytes of the reader result, exact output bytes and unchanged memory on rejection. The proof covers all 46 reader and 30 writer instructions. Of 134 instructions in the linked prefix decoder, 110 are on admitted paths and 24 are unreachable under the entry bounds. The linked span writer checks all 11 prefix encodings and its disjoint copy on the returning Darwin `memcpy` path. [String contracts](../formal/native/release/string_results.py) · [Span writer](../formal/native/release/span_writer_result.py) |
| Field, byte, length and count operations | The field and byte readers cover all 101 instructions in the two public entries and the shared span reader. Their two writers cover all 28 public instructions. The length and count readers select the mode of the same 134-instruction prefix decoder, forward the hidden return pointer and verify all 24 result bytes. [Span readers](../formal/native/release/span_reader_result.py) · [Span writers](../formal/native/release/span_caller_result.py) · [Length and count](../formal/native/release/length_readers.py) |
| Tagged values and byte-slice encoder | The six signed Option and Result helpers and public routines cover 382 instructions and the full 32-byte read result. The 51-instruction byte-slice encoder calls the validator and span writer directly, and its 48 control cases establish the signed cursor, failure, marker and byte effects. [Tagged values](../formal/native/release/tagged_results.py) · [Stateful byte-slice encoder](../formal/native/release/encoder_string_result.py) |
| Owned Text assignment | The signed `text::assign` proof obtains the UTF-8 verdict from the physical input descriptor and checks the returned flag, stored length and copied bytes. Failure preserves the full caller heap. The checker covers 40 reachable caller instructions and rejects 17 native mutations. [Assignment checker](../formal/native/release/text_assign_result.py) |
| Stateful field and byte writers | On the UUID-enabled library `25b4ccf4…e268cb`, Saniwa independently replayed the concrete `encoder::write_field` and `encoder::write_bytes` theorems. Across their 48 caller control cases, they prove the cursor, flags, every prefix and payload byte, unchanged bytes outside the write and original heap on refusal. The verifier regenerates the closed goals from the signed Core and linked words, authenticates the source and compiled dependencies of the concrete `put_span` proof, and checks both supplied terms with the endpoint theorems absent from its base. It rejects exchanged proofs, a false term with a valid envelope, and substituted source or compiled definitions. The domain requires typed disjoint loans, nonwrapping mapped extents, a private stack and returning Darwin `memcpy` with its copy contract. These two objects are qualified separately from the 85-object release aggregate. [Concrete Saniwa replay](../formal/native/saniwa/span_concrete.py) · [Kernel admission](../formal/native/saniwa/ConcreteAdmission.lean) |
| Prevalidated Text writer | The library's `text::write` proof reads the length from the physical Text object, checks the fixed and three compact prefix widths, and proves the signed result and every caller-visible output byte. It includes undersized outputs and a stored length above 65,535. All 47 instructions in `encoder::write_text` compose with that proof across 24 layout, failure, marker and return combinations. The gate checks 21 native mutations and two changed source clauses. [Owned Text and encoder](../formal/native/release/text_writer_result.py) |
| Public owned-string call sequence | The start, write and seal proof forwards the same output bytes and updated cursor through the three library calls. It checks both result registers for every return and the unchanged seal input on refusal. The joined proof decides admission from the signed offset and compact-width definitions for every stored length, alignment and mapped output capacity. Refusal returns zero and preserves the original caller heap. On success it checks the scalar cursor, the complete frame against the original schema and owned bytes, and all memory outside the output. For every admitted request the proof constructs the linked hardware CRC execution from the actual call registers. Every modeled return gives the same frame, including at the 65,535-byte owned Text limit. [Public encoder composition](../formal/native/release/prepared_seal.py) · [Complete frame](../formal/native/release/prepared_frame.py) · [Assignment through physical frame output](../formal/native/release/prepared_crc_machine.py) |
| Prevalidated strings | On an Apple M4 Max, the compiler with signed-shift scheduling reproduced the separately linked benchmark executable `aa1ac21d…94e6e42` byte for byte. All 272 fresh case/process medians favored Makoto on both clocks. Median CPU speedups by case were 3.25×–4.47× for 0–63 bytes and 1.48×–3.58× for 64–65,492 bytes. The verifier checked all ten encoder paths and matched the Rust checkout, crate source and compiled archive to the benchmark build. [Measurements and comparison](../examples/norito/benchmark/typed.md#native-proof-rebuild-on-december-4-2026) |

The remaining S3 requirement is one source-to-machine functional refinement checked by Saniwa across every reachable entry, fault and call on its machine domain. The source Ofuda records S0. [Compiler assurance stages](../kotowari/05-toolchain.md#72-path-to-verified-code-generation-future)

## Archived report cross-check

The table records local archived outputs for signed Norito revision `5d44e69281dcc1b52056e0fe1913ba0489f5c8ad`. This inventory inspected the report fields and their producing drivers. A fresh qualification run requires the matching compiler, certificate, source revision, target ABI and images. The archived checked-build report records Lean 4.30.0. [Toolchain pin](../formal/lean/lean-toolchain) · [Image reproduction and mutation controls](../formal/native/README.md)

| Report under `target/norito-native` | Recorded scope |
| --- | --- |
| `qualification-a2/coverage.json` | 2,747 accepted source obligations, 147 Core entries checked on stated domains, 3 generated routines and 11,400 reachable instructions. Image SHA-256 `8b7d60b4db8da6fb86848be448c5a9b19cabe80372f3c04439911d63d0360f44`. |
| `release-complete/release.json` | 147 normal-return entries, 3 generated routines and 11,141 instructions. Image SHA-256 `7995f3124b32156b99df2491570ee8afc434de10da7570d2467cb9b6b93213a3`. |
| `release-call-sites/composition.json` | Of 192 internal transfers, 175 establish the callee's domain and 17 are unreachable on the admitted domain. Of 58 direct Darwin transfers, 17 establish the import domain, 10 are unreachable and 31 select the guard-mismatch path. |

All three archived reports set `whole_package_functional_refinement` to false. The backend remains at source assurance stage S0. Independent replacement of these Lean dependencies would need to validate bit-vector obligations, instruction decoding and execution, memory effects and control flow, composition across calls, the Darwin ABI and selected library contracts, and binding to the exact released binary. [Stage and remaining obligations](../formal/native/README.md) · [Scalar proof contracts](../formal/native/core_proofs.md)

## Streaming API revision

On signed Norito revision `cf2f34d6`, the streaming API and its dependencies contribute 153 Core entries to the Darwin release image `e124efbe…b618dc`. The bounded header reader and its wrapper return within 262 and 264 linked instructions respectively, including the two native reads of little-endian words. Their functional proof checks acceptance, every field, the caller-supplied limit and malformed inputs. The arbitrary-seed CRC range proof covers both invalid ranges, the empty identity, every payload and table access, and the exact instruction count for a positive range. The current-pin progress index records each admitted function and its image identity. [Streaming header](../formal/native/release/streaming_header.py) · [CRC range](../formal/native/release/streaming_range.py) · [Progress inventory](../formal/native/release/library_progress.py)

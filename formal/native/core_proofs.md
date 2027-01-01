# Core equivalence for linked ARM64 functions

Run the validator on the native library and its canonical Core from the same source verification. It reads the linked ARM64 bytes and binds each selected Core function to the address in the library’s retained entry table.

```sh
bash formal/native/core_verify.sh \
  --core target/norito-native/library.core.json \
  --object target/norito-native/library.dylib \
  --output target/norito-native/core-proofs
bash formal/native/core_verify.sh \
  --core target/norito-native/library.core.json \
  --object target/norito-native/library.dylib \
  --replay target/norito-native/core-proofs/core-results.json \
  --output target/norito-native/core-replay
bash formal/native/core_verify.sh --mutations \
  --core target/norito-native/library.core.json \
  --object target/norito-native/library.dylib
```

The [image controls](image_controls/src/main.mkt) apply one change at a time to the retained instruction ranges. A missing pinned instruction stops the full run and identifies the affected function. To run just the [copy source and replay controls](core_controls/src/main.mkt), add `--proof-only` after `--mutations`. This checks the [byte-copy induction rule](copy_loop/src/main.mkt), produces and replays a focused proof, and checks the handling of invalid evidence. The independent RUP reader must reject an empty refutation. Lean can reject those bytes before the replay reaches the independent reader. Both paths must leave the invalid replay without a published result.

For each reported entry, the theorem proves that every ABI-valid input satisfying the function’s declared Core preconditions returns normally. For entries without a narrower `domain` in the report, the proof also covers any additional input on which Core returns normally. It proves that the linked function terminates, gives the same result and has the same observable effect on caller memory. Every unrolled Core loop has a separate bound obligation in the equivalence theorem. An unrecognized instruction, external call, invalid access, unbalanced frame or unclosed machine loop removes the affected path from the normal returns. The coverage clause proves that no source-defined input takes such a path. Inputs on which Core raises a checked fault fall outside this theorem. The [linked diagnostic verifier](README.md#what-the-verifier-checks) separately checks every checked-fault rendering block and the exact fault selection for both SHA rotate functions.

For byte-slice reads and writes, the model assumes a valid, stable Darwin ARM64 buffer with its declared length. The proof compares an arbitrary observed byte of the caller's final memory, the Option discriminant and every active result field. The caller's disjoint indirect result slot and private stack space follow the ABI. Enum tags and small integer arguments obey the Darwin calling convention. Makoto emits `uint8_t` and `uint16_t` parameters for the underlying bits of signed and unsigned integers. The caller zero-extends those values to 32 bits. The regression command `bash formal/native/core_verify.sh --signed-abi` compiles real signed Makoto functions, proves their linked implementations and checks the same convention for incoming calls. The target uses little-endian integers. The variable-width `payload::put_le` and `payload::get_le` helpers use the declared limit of eight bytes to discharge the loop bound. Their report entries record the contract domain. For `put_le`, the theorem holds for either truth value of the ghost predicate involving `capacity`, so this part of the source contract imposes no additional restriction on the machine proof. The frame word helpers interpret the exact mathematical bound `at + 8 <= length`, even at the unsigned overflow boundary. Table loads in the CRC routine use the immutable bytes from the actual linked image.

The 128-bit word readers and writers check both 64-bit halves and the returned cursor. The native reader writes a 32-byte indirect Option, including a two-register SIMD zero store on its empty path. The writer constructor compares every active field of its 40-byte indirect return slot. The mutable writer methods compare the final six fields, the byte at an arbitrary address and any returned field mark. A 16-byte mark is returned in two registers. The proof permits arbitrary initial padding and assumes disjoint writer and buffer loans.

The signed, nonzero and character readers call `payload::read_word`. Their proofs quantify over every possible deterministic result of this read-only function. The machine call must target its linked entry and supply the same buffer, length, cursor, end and width. Its ABI permits arbitrary caller-saved registers, result padding and inactive fields. The caller must restore its stack pointer, return address and callee-saved registers. The validator includes the independently proved callee in every successful report covering any of these callers. The `requires_entries` field records each dependency. The tag reader additionally calls `get_prefix` on dense inputs. The tag writer calls `put_prefix` with a mutable buffer. Its theorem quantifies over all post-call bytes. The driver runs the prefix machine checkers on the same image and Core before accepting these callers.

The JSON report binds the Core and Mach-O digests and lists each accepted function, its address, the digest of the function's bytes and its proof method. Each evidence directory contains the generated obligations and independently checked Lean objects. The proof generator reads Core statements and decodes little-endian instructions directly. Its two symbolic interpreters, the Mach-O reader, the ABI model and the stated instruction semantics belong to the trusted base.

Entries marked `lean-kernel` use ordinary Lean proof terms. The axiom audit permits only `propext`, `Classical.choice` and `Quot.sound`. For `lean-and-lrat` entries, Lean 4.30’s bit-vector solver reflects the formula and checks an LRAT certificate using native evaluation. The audit permits exactly one such evaluation assertion of the form `verifyBVExpr expression certificate = true`. An independent Makoto checker, with a streaming C++ implementation for large inputs, replays the exact numbered clauses and every reverse-unit-propagation inference from the emitted DIMACS and LRAT files. A final empty clause proves unsatisfiability. The report records both file digests and the generated obligation digest. Both proof methods run `leanchecker`.

The [frame generator](frame_obligations/src/main.mkt) prepares the Lean module and axiom audit. For a slice copy it also decodes the guarded or unguarded distance test and returns the register operations and branch destination to the symbolic interpreter. The host loads any required SliceDistance module, runs Lean and leanchecker, and submits the exact DIMACS and LRAT files for independent replay.

Build the checkout compiler with `sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto` and run `KAMOTSU="$PWD/target/makoto/bin/kamotsu" sh formal/native/binding_controls/run.sh`. On POSIX you can also set `MAKOTO_DRIVER` to a [prepared package driver](windows/README.md#portable-self-hosted-controls) and leave `KAMOTSU` unset. The [binding controls](binding_controls/src/main.mkt) compare the replies of the [Core reader](core_tables/src/main.mkt) to 27 recorded outcomes, including changed callees, contract indices and spans. They also check the staged Core dependency of a Windows checker and five invalid build requests.

The replay command regenerates the proof goals from the current Core and linked bytes. For each reflected bit-vector proof it also regenerates the DIMACS input, checks equality with the retained input and verifies the retained LRAT refutation without running a SAT search. It re-elaborates the Lean files and checks the resulting objects. A different image, Core, obligation or proof is rejected. Use `--only module::function` for a focused run.

The closed-unit checker separately proves that five argument-free routines return without changing any caller-visible state. The source certificate supplies totality and the empty capability closure. The machine proof marshals typed loans and indirect return slots within private stack storage, checks callee preconditions and uses already proved functions of the same image. Caller-clobbered registers and permitted private-memory mutations are arbitrary. Stack-guard loads use Darwin's stable process canary. The generated Lean terms undergo an axiom audit and a `leanchecker` replay. Run `bash formal/native/core_closed.sh edits target/norito-native/library.dylib target/norito-native/library.core.json` to exercise failures in this rule.

The [SAT adapter](core_lrat.sh) compares regenerated DIMACS bytes before
using an archived proof. A witness index only locates a candidate.
Lean checks that candidate and the [Makoto checker](rup_check/src/main.mkt)
independently replays the supplied RUP hints. Set `KAMOTSU` to a compiler
built from this checkout. For a proof of at least 1 MiB or a formula
larger than 128 MiB, the verifier uses the [streaming C++ checker](rup.cpp)
instead. Both require an empty clause and reject negative deletion IDs
and extra tokens after the terminator. The previous Python reader
accepted some malformed deletions. Run `sh formal/native/rup_check/test.sh`
to compare both implementations and check archive selection.

A new archive stores each proof of about 64 KiB or more as
`refutation.lrat.gz`. The [storage script](proof_store.sh) compares the
unpacked bytes with the original before removing it. A replay unpacks
at most 4 GiB and then runs the same checks. Reports still record the
digest of the uncompressed proof. Older archives replay unchanged. The
frame contract, composition and imported frame drivers read each other's
raw proofs and do not compress them. On APFS and other filesystems with
cloning, a replayed proof shares disk blocks with the archive. `du` counts
each clone in full, so it can overstate the space used by `target`.
To test storage and refusals, run `sh formal/native/proof_store_tests.sh`.

The verifier publishes a new report only after every selected entry passes. A package-wide native claim also needs proofs for all other entries, any reachable runtime helpers and the composition of those results.

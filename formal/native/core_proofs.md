# Core equivalence for linked ARM64 functions

Run the validator on the native library and its canonical Core from the same source verification. It reads the linked ARM64 bytes and binds each selected Core function to the address in the library’s retained entry table.

```sh
python3 formal/native/core_verify.py \
  --core target/norito-native/library.core.json \
  --object target/norito-native/library.dylib \
  --output target/norito-native/core-proofs
python3 formal/native/core_verify.py \
  --core target/norito-native/library.core.json \
  --object target/norito-native/library.dylib \
  --replay target/norito-native/core-proofs/core-results.json \
  --output target/norito-native/core-replay
python3 formal/native/core_mutations.py \
  --core target/norito-native/library.core.json \
  --object target/norito-native/library.dylib
```

For each reported entry, the theorem proves that every ABI-valid input satisfying the function’s declared Core preconditions returns normally. For entries without a narrower `domain` in the report, the proof also covers any additional input on which Core returns normally. It proves that the linked function terminates, gives the same result and has the same observable effect on caller memory. Every unrolled Core loop has a separate bound obligation in the equivalence theorem. An unrecognized instruction, external call, invalid access, unbalanced frame or unclosed machine loop removes the affected path from the normal returns. The coverage clause proves that no source-defined input takes such a path. Inputs on which Core raises a checked fault fall outside this theorem. The [linked diagnostic verifier](README.md#what-the-verifier-checks) separately checks every checked-fault rendering block and the exact fault selection for both SHA rotate functions.

For byte-slice reads and writes, the model assumes a valid, stable Darwin ARM64 buffer with its declared length. The proof compares an arbitrary observed byte of the caller's final memory, the Option discriminant and every active result field. The caller's disjoint indirect result slot and private stack space follow the ABI. Enum tags and small integer arguments obey the Darwin calling convention. Makoto emits `uint8_t` and `uint16_t` parameters for the underlying bits of signed and unsigned integers. The caller zero-extends those values to 32 bits. The regression command `python3 formal/native/core_abi_test.py` compiles real signed Makoto functions, proves their linked implementations and checks the same convention for incoming calls. The target uses little-endian integers. The variable-width `payload::put_le` and `payload::get_le` helpers use the declared limit of eight bytes to discharge the loop bound. Their report entries record the contract domain. For `put_le`, the theorem holds for either truth value of the ghost predicate involving `capacity`, so this part of the source contract imposes no additional restriction on the machine proof. The frame word helpers interpret the exact mathematical bound `at + 8 <= length`, even at the unsigned overflow boundary. Table loads in the CRC routine use the immutable bytes from the actual linked image.

The 128-bit word readers and writers check both 64-bit halves and the returned cursor. The native reader writes a 32-byte indirect Option, including a two-register SIMD zero store on its empty path. The writer constructor compares every active field of its 40-byte indirect return slot. The mutable writer methods compare the final six fields, the byte at an arbitrary address and any returned field mark. A 16-byte mark is returned in two registers. The proof permits arbitrary initial padding and assumes disjoint writer and buffer loans.

The signed, nonzero and character readers call `payload::read_word`. Their proofs quantify over every possible deterministic result of this read-only function. The machine call must target its linked entry and supply the same buffer, length, cursor, end and width. Its ABI permits arbitrary caller-saved registers, result padding and inactive fields. The caller must restore its stack pointer, return address and callee-saved registers. The validator includes the independently proved callee in every successful report covering any of these callers. The `requires_entries` field records each dependency. The tag reader additionally calls `get_prefix` on dense inputs. The tag writer calls `put_prefix` with a mutable buffer. Its theorem quantifies over all post-call bytes. The driver runs the prefix machine checkers on the same image and Core before accepting these callers.

The JSON report binds the Core and Mach-O digests and lists each accepted function, its address, the digest of the function's bytes and its proof method. Each evidence directory contains the generated obligations and independently checked Lean objects. The proof generator reads Core statements and decodes little-endian instructions directly. Its two symbolic interpreters, the Mach-O reader, the ABI model and the stated instruction semantics belong to the trusted base.

Entries marked `lean-kernel` use ordinary Lean proof terms. The axiom audit permits only `propext`, `Classical.choice` and `Quot.sound`. For `lean-and-lrat` entries, Lean 4.30’s bit-vector solver reflects the formula and checks an LRAT certificate using native evaluation. The audit permits exactly one such evaluation assertion of the form `verifyBVExpr expression certificate = true`. A separate Python checker replays the exact numbered clauses and every reverse-unit-propagation inference from the emitted DIMACS and LRAT files. A final empty clause proves unsatisfiability. The report records both file digests and the generated obligation digest. Both proof methods run `leanchecker`.

The replay command regenerates the proof goals from the current Core and linked bytes. For each reflected bit-vector proof it also regenerates the DIMACS input, checks equality with the retained input and verifies the retained LRAT refutation without running a SAT search. It re-elaborates the Lean files and checks the resulting objects. A different image, Core, obligation or proof is rejected. Use `--only module::function` for a focused run.

The closed-unit checker separately proves that five argument-free routines return without changing any caller-visible state. The source certificate supplies totality and the empty capability closure. The machine proof marshals typed loans and indirect return slots within private stack storage, checks callee preconditions and uses already proved functions of the same image. Caller-clobbered registers and permitted private-memory mutations are arbitrary. Stack-guard loads use Darwin's stable process canary. The generated Lean terms undergo an axiom audit and a `leanchecker` replay. Run `python3 formal/native/core_closed_mutations.py --core target/norito-native/library.core.json --object target/norito-native/library.dylib` to exercise failures in this rule.

Small refutations replay in Python. For files of at least 1 MiB the verifier compiles its streaming C++ RUP checker in a private directory and checks the identical DIMACS and LRAT format. Both implementations require a derived empty clause. The acceptance and rejection tests in `rup_tests.py` exercise unit propagation, literal bounds, deletion and clause identity.

The verifier publishes a new report only after every selected entry passes. A package-wide native claim also needs proofs for all other entries, any reachable runtime helpers and the composition of those results.

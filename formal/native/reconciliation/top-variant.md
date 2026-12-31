# ARM wrapper correspondence after compiler repair

The wrapper check in [top_variant.sh](top_variant.sh) reads an emission built with [the Sail 0.19 compiler patch](sail-runtime-reads.patch). The Arm model source stays at the same revision as the [original wrapper comparison](top-control.md). This receipt is independent of the earlier C edits. The historical wrapper proof supplies a reference for an additional equality check.

The completed qualification indexed 15,387 definitions in 162,077,784 bytes and checked 85 integer and bit-vector scratch bindings in the selected definitions. All 121 proof dependency checks and all 12 leanchecker runs passed.

| Recorded input or result | SHA-256 |
|---|---|
| Compiler repair | `6c9e91fb51b4d8d34e0276b745b00265fc7a5d2e7b26c239369287e7526d1e86` |
| Generated armv9.c | `296a03192944291f21b8619ef83c49e3a71a9bd6b17910c5a5c58c46a4d08b76` |
| Scripted wrapper trace | `6d2134c6a027b078b74ab826be05755e624191f09041a58ee8feed86cc360f7d` |
| Helper observations | `8286a839b43800b14281f0ac2bd4c090d6f60f0e329904ba46488287cdfcca10` |
| Variant report | `a4f86c4182cbf9f25dea2db3366d624ce68f0f59cc694ff5f5c266b652ac6cfc` |

## What the proof reads

The two source readers independently lower 14 source wrappers and 14 C definitions. Their extracted trees cover the outer step and cycle, instruction wrapper, fetch, condition and instruction detail setters, termination, retry, and the four ISA dispatch entries. The C reader checks 55 wrapper and external signatures, exception tag predicates, the exact instruction encoding order, and dynamic widths flowing through live scratch storage. It follows the emitted PC_read getter used in A64 fetch and checks that it returns the live PC. It rejects stale mutable reads across calls and writes.

In the emitted instruction wrapper, a nonmatching exception now exits through the exception path before the post-execution callback. A nontaken branch calls ThisInstrLength, which returns 16 for T16 and 32 otherwise. The result goes through fdiv_int with divisor 8 into a 64-bit PC addition. The proof retains the integer operations, the register predicate, and the branch guard. No fixed-width override is applied while reading the C.

[RuntimeWidth.lean](RuntimeWidth.lean) describes the signed arithmetic. [TopVariant.lean](TopVariant.lean) proves equality for both sign cases and all nonzero divisors, the two possible byte increments, and NextInstrAddr for every PC, encoding and requested width. Failed width assertions are tracked. Successful high indices lie between 0 and 63 and fit the signed machine conversion.

[RuntimeClasses.lean](RuntimeClasses.lean) and [the Makoto classifier reader](exception_classes/README.md) cover both ExceptionClass functions. The 41 exception tags, 22 AArch32 arms, 39 AArch64 arms and both catch-all assertions are read from the definitions. The proof includes source-state restrictions, exception level adjustments, the returned class and length, the AArch64 length assertion, and the distinction between valid and forced-one length fields. AArch64 uses the result of its UsingAArch32 call as an input.

## Theorems

Within NiuePay.TopControl, patched_source proves that the new C trees equal the exposed source trees. Exposing the source splits out its two PC choices and drops its identity marker for unmatched propagation. The earlier eval_expose theorem proves this transformation preserves evaluation. The patched_unrestricted theorem yields equality of both executions for every external handler and depth, including thrown errors and termination. The checked guard used for the original emission is absent from this statement. The patched_corrected theorem separately compares with the manual wrapper repair.

The patched_dispatch theorem composes the result with a pointwise decoder equality for all ISA names, words and SEE values, given common body and other-call handlers. The patched_step theorem gives a seven-level step bound when the external handler terminates. The theorem concerns the open wrapper programs. The remaining callees, compiler runtime contracts, source readers and C implementations remain trust boundaries. The theorem does not establish whole-machine equivalence.

## Native controls

One private translation unit contains the exact generated wrappers. The harness redirects 41 external leaves at those wrapper call sites for eleven scripted trials. They cover normal, branch, retry, repeated SEE, both SError payloads, escape, T16, T32, A32 and the unmatched pending exception. Each event and retry record is compared to the newly extracted C trees. The trace digest also matches the earlier manually repaired wrapper.

The same executable in a separate process calls the real helpers directly, outside the callback macros. It checks 48 signed division results, four dynamic width reads, 1,024 next-address slices and 16 returned exception pairs. The address inputs span all four encodings, four PCs including wraparound, and every width from 1 to 64. The exception inputs use SupervisorCall and Uncategorized. Lean checks the recorded results against the extracted functions. The raw-model [T16 branch condition finding](thumb-condition.md) is a separate source-level concern.

## Reproduce

Use Kamotsu from this checkout. For the classifier fixture, run
`sh formal/native/reconciliation/exception_classes/test.sh` from the
repository root with `jq`, `gzip` and `shasum`. Append
`--lean "$lean_bin" "$reference"` to check the two table equalities
and the five edits that change a definition.

Use the complete regenerated C emission, the matching Arm source tree, the authenticated 0.19 library, the previous final-corrected proof folder, the GNU GMP library prefix and Lean 4.30.0's executable directory. Each output directory must be new. Run from formal/native/reconciliation or the unpacked variant receipt. The receipt itself can serve as the reference because it includes all five pinned reference modules.

~~~bash
sh top_variant.sh --arm "$arm" --model "$fixed" --runtime "$lib" \
  --reference "$reference" --gmp "$gmp" --lean-bin "$lean_bin" \
  --output "$work/variant"
~~~

The checker reconstructs both programs from source, runs the native controls, compiles the complete proof closure, runs leanchecker for each module, audits theorem dependencies, and requires the mutated controls to fail. The 27 source edits include the live register test, signed division, PC and branch guards, return tuples, origin assertions, class selectors, EL adjustments, and restored rethrow. Three negative Lean proofs change the divisor operands, restore the unmatched fallthrough, and change the observed SError argument.

For an archive-only comparison, set packet to the unpacked original Sail qualification, fixed to the separate compiler output and receipt to the variant directory. Run from formal/native/reconciliation.
The reader checks the archived depth driver and the current depth declarations
against separate SHA-256 pins. It compares their module and theorem lists
as data, without running the archived driver. It also requires the pinned
bytes of `top_variant.sh`, of its two shell hosts and of every file of the
step reader in this checkout. It authenticates
the original classifier script and verifies the current launcher,
package and input adapter against separate hashes. All other prepared
inputs still require identical bytes.

~~~bash
sh wrapper_records/test.sh --class-archive "$receipt"
sh dispatch_archive.sh "$packet" --variant "$receipt" --model "$fixed"
~~~

The [Makoto archive checker](wrapper_records/README.md) checks the file digests, extracted trees, arithmetic, classifier tables, callback instrumentation and positive and negative claims. Kamotsu builds the readers locally. Replay does not compile or run the archived model or invoke Lean.

## Decoder entry parameters

The separate [formal parameter audit](dispatch_formals/README.md) uses the same complete C model and authenticated source. It compares all 2,812 A64, 529 A32, 85 T16 and 513 T32 decoder entries across 19 groups. The two unallocated A64 groups contain no entries. In each nonempty group it reads the actual Sail call, value signature, definition pattern, C call operands, prototype and definition header.

There are 33 handlers with zero decoded fields. Each accepts a Sail unit and an unused generated C unit parameter. Another 54 handlers have one field and 3,852 have multiple fields. The 21,597 decoded fields are 1 to 26 bits wide. Each maps to a uint64_t formal at the same position. The C encoding prefixes a source identifier with z and doubles each lowercase z. This escaping affects 2,198 formal names. For 21,039 fields the C caller uses a different local name from the formal. The reader resolves the actual variable back to its shifted, masked instruction slice and checks it against the source argument.

The file formals.json maps the generated target symbol to ordered triples of source name, generated formal name and bit width. The vector is empty for the unit case. The companion bindings.json records the group, SEE tag, source file, source declaration name, C argument names, low-bit offsets, widths and any unit placeholder. These records establish signature and argument alignment. The handler implementation remains a separate proof obligation.

~~~bash
sh dispatch_audit.sh --signatures --packet "$packet" --model "$fixed" --out "$work/formals"
sh dispatch_audit.sh --signatures --packet "$packet" --model "$fixed" --archive "$work/formals"
~~~

Both commands re-read the model and run 22 negative controls, including equal-width permutations. The archived formal vectors have SHA-256 `abd527e3a207b3ec5f12d48bada309f4259748971247875646b60fc309156c7d`.

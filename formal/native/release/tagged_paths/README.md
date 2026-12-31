# Linked Option, Result and UTF-8 operations

From the repository root, run the fixture with a Kamotsu built from
this checkout, or pass an already built tagged_paths executable.
The optional Lean check compiles the generated TaggedRows module.

    sh formal/native/release/tagged_paths/test.sh
    TAGGED_CHECK_LEAN=1 sh formal/native/release/tagged_paths/test.sh /path/to/tagged_paths

The six routines in image.json contain all 382 instructions. The reader
checks cover 1,944 combinations of layout, Option mode, cursor bounds,
tag class, prefix and room. They also check the remaining 253 octets
in 6,072 cases. The writer checks cover 216 combinations of layout, flag,
room, empty data and callee result. Each merged row must agree across all
its traces. Saved registers, volatile register loss, memory bounds, tag
loads and stores, call arguments and the complete returned bytes are checked.

The fixture compares the 48 reader and 16 writer rows, six image hashes,
12 machine controls and generated Lean sources to the previous checker.
It also checks 382 single-bit edits and two signed clause edits. The
abbreviated clauses omit Core type information. The fixture includes
the signed renderer output for the changed clauses in fixtures/.

To replay with full signed Core and verified archives, follow the
[release instructions](../../README.md) and run

    bash formal/native/release/string_results.sh --tagged "$strings" "$validator" "$span" "$out"

The host authenticates all three dependency receipts, regenerates
the signed clauses and compiles the dependent Lean proofs. Standalone
tests do not establish those dependencies or the release theorem.

## Byte-slice string callers

The same executor checks 46 instructions in read_string and 30 in
write_string. The 36 reader cases combine layout, prefix success, count
versus available bytes, and validation. The 12 writer cases combine
layout, span success and validation. The fixture compares all rows,
the generated module and 11 machine controls, then flips one bit at
each of the 76 instruction locations.

The [standalone caller command](../utf8_callers.sh) takes a directory
containing `utf8-result.json` and its proof archive. The [linked reader](src/callers.mkt)
compares the two receipts and checks the recorded image and Core digests.
It uses the checked span ordinals and the linked ABI table to locate the
two callers and all three targets. After Lean and `leanchecker` succeed,
it regenerates the source, compares it with the compiled file and records
the object digest in `utf8-callers.json`. The full string command uses
the same reader and checks the prefix and span dependencies.

    sh formal/native/release/utf8_callers.sh "$validator_dir" "$out"
    bash formal/native/release/string_results.sh "$validator" "$span" "$out"

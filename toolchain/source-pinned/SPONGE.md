# Linked mode, state and byte-list proofs

Use the two original 0.1 libraries as sibling directories. The SHA-3
root is catalog revision eb8ab472d52187e733e0a2cd252ddcbb0f389a08.
It imports Keccak revision 67db9261c7f903964d22c282b5618dd68b18fd10.
Keep each original manifest, license, implementation and specification.
Keep the pin with the trusted verifier.

~~~sh
d=toolchain/source-pinned
target/toolchain/makoto-derive source-archive-v10 "$d/sha3" "$d/sha3.pin"
~~~

The identity 'makoto-source-archive/10 archive-coverage-v161' covers
the two-package source closure and the 1,566,012 bytes of declarations
and ordered statements reconstructed in memory. The 435 statements
include all 210 from Keccak and 225 from SHA-3. Earlier identities keep
their rendering and proof methods. This mode requires language 0.1.

The renderer adds ordered enum arms with a final fallback,
record fields holding fixed word lists together with multiple integer
fields, and typed repeated lists in specification examples. A table
admits at most 16 constructors and permits no duplicate arms. The
additional proof checks accept statements of at most 32,768 bytes and
a declaration block of at most 131,072 bytes. Computed default arms
are outside the table proof rule. A supported rendering can therefore
leave an obligation open.

| Method | Count | Checked connection |
| --- | ---: | --- |
| sponge_tables | 4 | Values and guards of exhaustive mode tables, including the final default. |
| sponge_fields | 21 | Word-list domains, field projections, constructors, size bounds and reader construction. |
| sponge_updates | 7 | Recurrence step under its domain, caller and callee bounds, guarded writes and options. |
| sponge_reads | 6 | Reader validity, individual byte writes, unchanged empty input, guard and exit conditions. |
| sponge_finish | 9 | Width checks, conditional byte guarantees and mode propagation through calls. |
| sponge_examples | 2 | Rejected fixed lengths, list preservation and unavailable readers. |
| sponge_closed | 4 | Initial-state contracts with concrete width, length and fallback checks. |
| sponge_sequence | 1 | Six slice results, preserving state validity and the selected mode across successes and refusals. |

These checks match specific formula shapes and their typed premises.
The six-slice check follows the conjunction from the final result back
through the actual aliases and compares the bounds with the supplied
endpoints and list lengths. Fields and operations must use the checked
declarations. The checks use no production report or witness files.
The renderer, the Prelude semantics and the inference rules remain
trusted. These checks address functional contracts and interoperability
examples only. They do not assess cryptographic strength or certify
compiled execution. The archive command alone does not bind a source
package. Use the source command with a trusted pin.

Unsupported rendering or a pin mismatch returns 1. A matching inventory
with open obligations returns 3. Run toolchain/source-library-v10-test.sh
with the verifier path for the source fixtures and an independent
three-mode example with declaration and premise mutations.

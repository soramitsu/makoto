# Source proofs for byte order and signed fields

The language 0.1 Byteorder fixture uses frozen catalog revision
52915e391c47618ae2b9ca6ff7d9dec53624ee68. It includes the manifest,
license, implementation, specification and proof declarations.
Store the pin with the verifier in a trusted location.

~~~sh
d=toolchain/source-pinned
target/toolchain/makoto-derive source-archive-v8 "$d/byteorder" "$d/byteorder.pin"
~~~

The identity 'makoto-source-archive/8 archive-coverage-v159' binds both
the source closure and all 409,966 bytes of ordered declarations and
statements generated in memory. Earlier profiles keep their translation
and checking rules. The command independently establishes all 184
statements under their generated hypotheses.

The renderer adds signed 64-bit option expressions and overflow
obligations, decimal bounds above the machine range in mathematical
integer expressions, empty lemma bodies, and guarded lemma calls in
two-arm proof blocks. A private procedure can recurse directly with a
measure equal to an unsigned parameter or a difference of two unsigned
parameters. The renderer compares the measure at entry with its value on
the recursive arguments before assuming any postcondition of that call.

Of the 184 claims, 131 use existing rules and 53 need the added checks.

| Check | Count | Scope |
| --- | ---: | --- |
| width_origins | 18 | Checks width bounds, the table of powers of 256 through 2^64, and one step of a recursive byte definition in each direction. |
| width_reads | 16 | Checks the read loop and conversion of unsigned magnitudes into signed values, including the most negative representable integer. |
| width_writes | 11 | Checks the quotient and remainder step, frame conditions, and the joined writer contracts for the two possible orders. |
| width_literals | 8 | Checks concrete bytes, offsets, order, signed values and readback in assertions and examples. |

These rules cover integer fields one to eight bytes wide. The verifier
checks declaration and premise shapes, including the selected byte order.
It uses neither the production proof report nor serialized receipts.
The source renderer, model schemas and inference rules are trusted.
The command does not verify compiled execution or establish a native
release. Unsupported source forms return 1. An inventory that matches
the pin but has open goals returns 3.

Run toolchain/source-library-v8-test.sh with the verifier path. It checks
the original source, two valid variants, twelve faulty variants and an
unsupported nested termination measure, each with its own pin. It also
checks pin integrity, earlier profiles and mutations of a separately
named mathematical example.

# Source proofs for functional byte operations

This language 0.1 package matches subtle revision
74d5591c9c66477002d17e0681dbef0c4430c1e7 in the current catalog.
From the repository root, use the following command with a trusted pin.

~~~sh
d=toolchain/source-pinned
target/toolchain/makoto-derive source-archive-v5 "$d/subtle" "$d/subtle.pin"
~~~

The version 5 pin follows version 4's layout and starts with
`makoto-source-archive/5 archive-coverage-v156`. The verifier uses
the exact sources and derives the ordered 121,262-byte inventory.
It establishes 66 statements, including 4 from closed byte computations
and 8 from symbolic equalities and array recurrences.

The renderer respects scopes when emitting repeated local names. The
closed evaluator supports single-field integer records with exact
declarations, a direct projection premise and byte wrapping by 256.
Symbolic byte proofs require the indicated operator widths, signedness
and recurrence bodies. Range cases recheck the necessary arithmetic
under the original premises. An unsupported or false statement remains
open unless another independent proof rule establishes it.

The properties concern functional results, operand selection and range
handling. They do not establish constant-time execution, secret erasure
or cryptographic security. Test cases include fresh pins for 11 faulty
packages, 2 other valid packages, and individual binder, projection,
operator and integer mutations.

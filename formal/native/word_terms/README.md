# Typed symbolic words

[The expression arena](src/word_terms.mkt) interns Lean expressions by
result type and source bytes. A word carries an independent execution
sample. Reusing an SSA binding across paths keeps the current sample.
Width zero denotes a Boolean. Bit vectors support up to 128 bits, with
literal values stored in two 64-bit limbs. The concrete machine path uses
the low 64 bits. A symbolic expression remains in the generated theorem
even if a sample made its branch predictable.

The address normalizer collects affine terms modulo 2^64 by propagating
coefficients backwards along the expression graph. Sorting the remaining
atoms by printed name identifies equivalent byte reads independent of
arithmetic grouping. Memory and other leaf names come from the observer.
Opaque machine pointers require separate provenance checks in
[frame_machine](../frame_machine/src/frame_machine.mkt).

Run `sh formal/native/word_terms/test.sh` with Kamotsu from this checkout.
It compares the exact theorem bytes with the independent Core reference.
The fixture checks width-sensitive interning, signed widening, large shifts,
address collection, repeated expressions with changed samples, and invalid
operators and widths. The literal replay checks the generated obligations
with Lean and a separate LRAT reader.

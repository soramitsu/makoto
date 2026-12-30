# Register offsets and aligned blocks

Run `sh formal/native/reconciliation/memory_helpers/test.sh` with the
Kamotsu built from this checkout, or give it a built executable as
its first argument. The synthetic trees exercise all 128 UXTX rows,
288 alignment predicates, a local variable rename and 23 refusals.
Both outcomes of the generated sign test have independent controls.

The [live projection](../memory-calls.md#reproduce) passes three Sail
files to `sources`. Makoto checks their hashes and overloads and returns
the exact definitions. The host supplies independently indexed C spans
and the same restricted syntax trees that the MemSingle observer uses.
It does not run the helper bodies before submitting them.

* `offsets` reads the eight Sail decoder arms and follows the generated
  C branches on input 3. Both decoders must choose UXTX. For every
  register and shift it requires one 64-bit X_read of that register,
  an exact low slice, the matching zero suffix and an identity extension.
  These conditions establish the displacement for all source words.
  The emitted Lean table is consumed by [MemoryCallsUXTX](../MemoryCallsUXTX.lean).
* `alignment` represents each address as `16*H + d` modulo 2^64 for an
  arbitrary 60-bit H. Addition and subtraction modify d. The admitted
  divisors 1, 8 and 16 all divide 16. Rounding an unsigned address down
  to such a multiple therefore clears precisely the same low bits of d,
  including when an address sum wraps. Equality cancels the common high
  part. The [value operations](src/symbols.mkt) retain the quotient's
  divisor until the matching multiplication and low-64-bit slice.
  All 16 residues run once in Sail and twice in C at each width.

The [interpreter](src/machine.mkt) admits forward C jumps in these
helper paths. Unsupported operations, missing values and exhausted
step or nesting limits reject the projection.

## Qualification

Both readers produced identical source pairs, predicate counts and Lean
bytes from the three pinned Sail files and a reconstructed C model.
The tested C helper definitions also matched the pinned Arm snapshot
byte for byte. Both readers accepted four
benign edits and rejected 30 changed programs and three altered source
pins. The six diagnostics used in the memory archive matched exactly.
An isolated Lean 4.30 probe checked all 128 emitted rows with
`decide +kernel` and leanchecker and rejected four changed tables. This probe
omitted the import of MemoryCallsBound. Replaying the full dependency
closure requires the archived correspondence and model described in
the live projection instructions.

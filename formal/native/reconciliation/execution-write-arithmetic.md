# Integer ranges in guarded decoder writes

[The arithmetic checker](write_traces/src/ranges.mkt) reopens the
[guarded writes](execution-writes.md) and the [helper reply
proof](execution-replies.md). It checks representability of every
alternative of every integer argument before the execution call,
including alternatives that later writes can overwrite.

* There are 4,840 alternatives at 1,378 integer positions across
  982 calls in 680 decoders. These positions already belong to the
  guarded write inventory.
* The 90 distinct values and three extra intermediate terms give
  93 expressions. They include all 26 arithmetic terms from the
  projection. Those terms comprise 11 shifts, six subtractions, five
  products, two sums, one signed read and one division.
* There are 312 direct positions with arithmetic anywhere in their
  trace. Of these, 268 are integer positions. The other 44 use
  arithmetic inside guards, width computations or other value types.

## What is proved

The [range lemma](ExecutionWriteArithmetic.lean) checks that the
projected result fits the signed interval from `-2^63` through
`2^63 - 1`. It checks each shift count against the half-open interval
from 0 to 64. For the division it requires a nonnegative numerator
and a strictly positive denominator. The resulting `Narrow` property
includes successful signed conversion of the emitted value and
equality to the source value.

The generator uses the same expression identifiers as the checked
trace table. It re-emits that table and compares the complete bytes.
For expressions using only opcode fields and constants, the proof
quantifies separately over each field's finite range. There are
2,985 assignments across these expressions. Repeated uses of a
field take the same value. Overlapping distinct fields can vary
independently in this check. Applying the theorem to the actual
slices gives a result for every instruction word.

The other eight expressions, used in 55 alternatives, take the
second component of `DecodeImmShift`. The theorem `supplied_amounts`
proves the range from the emitted helper table for arbitrary lookup
inputs. Generated theorem `every` combines both proofs for the
concrete reply frame with unused replies totalized to zero. The
three negative controls reject a result of `2^63`, a shift by 64,
and division by zero.

The signed byte can be negative in 15 alternatives across three
distinct emitted shifts, in CPY_Z_O_I, CPY_Z_P_I and DUP_Z_I.
The checker looks up the corresponding C statements by the parent
write locations. All three use `shl_int` and the pinned runtime
uses `mpz_mul_2exp`. Their range proof relies on integer
multiplication by a power of two. It confers no permission to use
a C signed left shift on a negative integer.

The proof is about mathematical ranges and conversions of the
projected terms. It retains the parent assumptions on normal
execution, source binding, helper semantics and storage. It does
not establish absence of undefined behavior in the entire C program.

## Reproduction

Run `sh write_traces/test.sh` from this directory for a portable check
with Kamotsu built from this checkout. The [controlled population](write_traces/ranges.jq)
includes all three initializers, overlapping guards, repeated fields,
three intermediate terms, helper replies and three signed shifts.
The test checks the JSON tables and complete generated Lean source
against the former generator and exercises 17 changed inputs. The
profile of this fixture matches the totals above. The authenticated
archive replay also checks the source locations and the Lean proofs.

Use Lean 4.30.0 and the [write audit paths](execution-writes.md).
Set `writes` and `replies` to the verified output directories of
the two parent checks. Run the following commands from this directory
with a new path for `out`.

```sh
python3.12 -OBS operand_proofs.py --run-arithmetic --packet "$packet" \
  --arm "$arm" --root "$root" --writes "$writes" --replies "$replies" \
  --out "$out" --lean-bin "$leanbin"
python3.12 -OBS operand_proofs.py --run-arithmetic --packet "$packet" \
  --arm "$arm" --root "$root" --writes "$writes" --replies "$replies" \
  --archive "$out"
```

The fresh replay builds and checks seven modules, auditing 157
declarations including both parents. Archive mode reconstructs
the programs and requires the previously checked outputs.
`positions.json` gives the 1,378 zero-based coordinates,
`uses.json` adds the trace and ordered expression identifiers,
`terms.json` gives the expression trees, and `arithmetic.json`
lists the 312 positions that use arithmetic. The expected SHA-256
of `report.json` is
`edef02968e86beb577efef9e3106897291c505c5127cb44a0e0885691a4fb0da`.

# A64 scalar conversion trials

Use a Kamotsu built from this checkout, jq, shasum and xxd.

```sh
sh formal/native/reconciliation/float_trials/test.sh
```

Pass a frozen executable as the first argument to skip the local build.
The fixture contains the 14 scalar decoder clauses from the Armv9.4-A
Sail extraction. The [full trial](../integrated-float-trials.md) reads
those clauses from the authenticated input tree and checks their bodies,
selectors and tags against the decoder audit.

## Interface

All binary integers are little-endian. `CLAUSES` is a JSON array of
`[SEE tag, decoder name, 32-bit mask]` triples. Each dot in the mask
denotes a free bit.

* `forms CLAUSES` expands the selector bits, classifies each conversion
  and emits 129 records, including 46 reserved forms.
* `programs CLAUSES` writes a stream of labelled programs. Each has a
  one-byte ASCII label length, the label, a 32-bit count and that many
  32-bit instruction words. Only the count and words go to the observer.
* `predict CLAUSES PROGRAMS` takes up to 131,584 bytes. Each count and
  instruction array has a preceding 32-bit flag. Set it to 1 for the
  binary16 sweep and 0 otherwise. Each result starts with three 64-bit
  byte lengths followed by a JSON counter object, all 111-word states
  starting at reset, and a stream of binary16 destination and status
  pairs. The observer accepts 1 through 512 instructions per program.
* `reference CLAUSES` computes the entire binary16 answer stream using
  an [independent fixed-point model](src/half_check.mkt). Every pair
  has an eight-byte destination register and one FPSR byte.
* `binary16 CLAUSES ANSWERS` compares every supplied pair with that
  second calculation and returns the number checked. It rejects extra
  and truncated input.

## Comparisons

The instruction interpreter uses [binary conversion](../../../../std/binary_conversion.mkt)
and [MOVZ and MOVK encoding](../../../../std/arm64_encoding.mkt).
The fixed-point model uses units of 2⁻²⁴ and its own rounding, sign
and saturation rules. All 1,310,720 pairs matched the previous host
binary16 check. The original and ported readers agreed on 6,381
programs, the ordered hashes of 2,796,148 snapshots, every counter
and 4,128 additional register cases. Both rejected six clause changes,
52 invalid programs and three answer-stream corruptions.

The portable test checks all generated words and independent answers,
ten full traces and malformed inputs. The source proofs check the
contracts in the Makoto package. Comparing both generated Arm objects
against all predicted states still requires the linked builds described
in the full trial.

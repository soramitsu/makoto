# Helper replies at guarded argument sites

The [write histories](execution-writes.md) use a reply function for
primitive results and state reads. [This extension](reply_rows/README.md)
replaces that function at 550 of the 584 direct argument positions
that use it. Those 550 positions occur at 322 static calls in 232
decoders. The other 34 use the A32 or Thumb immediate expansion and
carry tuple. The position counts below are disjoint.

| Observed result | Positions | Checked domain |
|---|---:|---|
| Constrained unpredictable choice | 276 | Five request tags |
| Immediate shift type or amount | 107 | All 128 pairs of a 2-bit type and a 5-bit immediate |
| Rounding | 93 | All four modes through both FPCR and FPSCR |
| FP constants | 40 | Three constants, both signs and widths 16, 32 and 64 |
| Bitmask pair components | 30 | All 32,768 input combinations |
| VFP expansion | 4 | All 256 bytes at three widths |

The [paired interpreter](reply_tables/README.md) uses the existing
[helper expression reader](execution_helpers_paths.py). It evaluates
Sail blocks and generated C instructions separately. In C it follows
the jumps and pointer assignments, including both tuple fields.
The input definitions, their hashes and the enum declarations come
from the pinned model and repaired executable source. The argument
reader checks every helper key and the shape and width of each actual
input in the parent traces.

* `DecodeImmShift` returns both the shift tag and the amount. The
  corpus uses the first result at 52 positions and the second at 55.
  Testing all 128 pairs covers the zero encodings for LSR and ASR,
  the RRX case with shift one, and the ROR cases.
* `ConstrainUnpredictable` calls `__UNKNOWN_Constraint`. The source
  leaves this enum unspecified. The C path calls `zundefined_Constraint`,
  which returns `Constraint_NONE` for all five requests. The reader
  checks every source choice at each request. One source witness,
  `Constraint_NONE`, accounts for all emitted replies. This is
  one-way refinement of the helper. The caller can still reject the
  result. For example, some writeback-overlap callers assert that
  the tag is one of suppress, unknown, undefined or no-op. This choice
  fails that assertion.
* The rounding checker makes every unrelated register bit symbolic,
  including the FPSCR updates from FPSR and FPCR. It checks all 128
  implementation-flag assignments per mode on each source read.
  The only consumer of either register read is `FPRoundingMode`.
  The projection therefore needs only FPCR bits 23 and 22. The
  explicit two-bit field is also tested against `FPDecodeRounding`.
  The statement leaves unrelated bits and other register effects open.
* The FP constants and VFP immediate results are checked bit-for-bit.
  Constants at the guarded sites take width `8 << size`. Consuming
  the resulting value requires passing the helper's width assertion.
  The encoding that produces width eight is outside that domain.

## Bitmasks

[The mask interpreter](reply_tables/src/main.mkt) reads
`src/v8_base.sail` and the repaired `zDecodeBitMasks`. It retains
the two undefined exits, verifies the emitted exception assignments
and jumps, and distinguishes a failed assertion. It checks the source
scan and rotation definitions, the C bit scan against the scalar
template, and the emitted rotation, integer slice, tuple and copy
instructions. In each case it uses a separate compact arithmetic
formula as a third result to compare against the two interpreters.

For each bit `immN`, six-bit selector, immediate flag and requested
width of 32 or 64, the low rotation bits are enumerated. Higher bits
remain independent symbols. The reader fails if a control decision
or numeric result needs an unresolved symbol. Each symbolic result
counts for all assignments of those bits. Both interpreters and the
formula give 23,360 returned pairs, 1,216 undefined exits and 8,192
failed width assertions. These are helper inputs, including combinations
that the enclosing decoder can rule out.

## Proof boundary and replay

The [Lean module](ExecutionReplies.lean) defines the lookup rules,
the compressed mask formula and the execution frames. Generated
`ExecutionRepliesRows.lean` proves equality of the independently
emitted tables, gives the simultaneous enum witness and applies
`resolved` to the 550 ordered trace references. It quantifies over
the instruction word, FPCR, condition result and an arbitrary
totalization value for unavailable replies. `supplied` proves that
a successful lookup never uses that value.

An application to a real argument requires corresponding normal
execution, including a valid reply for each helper result actually
consumed. The theorem does not turn an undefined exit or failed
assertion into an argument. Of these sites 115 require the outer
`ConditionPassed` gate. The host parser, Makoto interpreters and primitive
operations remain trusted for the bridge from the bodies to the
normalized results. Lean and `leanchecker` replay the table and
trace theorems in five modules with 56 audited declarations. The
eight controls change a shift tag, amount, rounding order, default
constraint, FP exponent, VFP sign, mask rotation or exception flag.

Use the same paths and environment as the
[write audit](execution-writes.md). Set `writes` to its verified
output and `out` to a new directory. The first command runs the
proof tools. The second regenerates all projections and compares
the archived proof inputs and logs.

```sh
python3.12 -OBS operand_proofs.py --run-replies --packet "$packet" --arm "$arm" \
  --root "$root" --writes "$writes" --out "$out" --lean-bin "$leanbin"
python3.12 -OBS operand_proofs.py --run-replies --packet "$packet" --arm "$arm" \
  --root "$root" --writes "$writes" --archive "$out"
```

`positions.json` lists the zero-based decoder, call and argument
coordinates. `sites.json` appends the parent trace index, family
and keys to each triple. `tables.json` holds the source and C
results and tag order. `report.json` includes the mask replay
digest and has SHA-256
`ccea863f5d68f36d7aadd9aee1c6f0d02e6d2877017f2dfe1be690a03a140d47`.

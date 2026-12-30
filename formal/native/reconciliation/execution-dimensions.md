# SME dimensions at execution entry

The [operand audit](execution-operands.md) leaves one open argument at
each of 195 SME calls. This supplement closes those positions in the
repaired compiler projection. Every call has the vector length in slot
zero and the dimension in slot one. The 39 decoders each select one of
five lengths. The projection covers all 1,840 arguments in those calls.

| Dimension input | Decoders | Calls |
|---|---:|---:|
| Named `esize`, recomputed in C | 33 | 165 |
| Source integer, folded in C | 6 | 30 |

In combination with the operand audit, the model now covers 68,601 of
74,449 positions and every argument at 8,334 of 11,235 sites. The
remaining 5,848 positions in 2,901 calls still require external agreement.
These 39 decoders call distinct execution routines with no other callers.
This brings the number of routines with every incoming argument covered
to 1,862 of 2,573. All counts are static.

## Source and generated C

The [packet reader](operand_proofs.py) reads the authenticated Sail sources,
complete repaired C, runtime and sealed signature and operand files.
The [Makoto checker](operand_inventory/src/dimensions.mkt) parses the
source guard and compares the five calls to the typed sites and parent
shapes. It checks the current length read, feature gate, throw site, local
bindings, case guards, calls, fallback and return edges. The independent
C reader flattens 11,132 instructions, including dead jumps and cleanup. The
`dimensions.json` rows give the original call shape indices, ordered
length alternatives, any folded values, size, named size position,
predicate, target and remaining arguments.

Thirty-eight decoders read `CurrentVL_read`. `ZERO_ZA_I__` reads
`CurrentSVL_read`. Each tests one of six features and throws
`Error_Undefined` when the feature is absent. With the feature present,
the length tests select 128, 256, 512, 1024 or 2048 in order. Other
lengths return unit. Four decoders use size 16, 22 use 32 and 13 use 64.
For a named size the checker matches the singleton type constraint,
the Sail binding, the C initializer, the call position and the operands
of both divisions and the final multiplication. No assumption of equal
element sizes is required.

For the computed arguments Makoto traces all four operations and their
scratch operands. The [signature reader](execution_abi/README.md) independently
checks the exact `dimension_block` including the two `ediv_int` calls,
two `mult_int` calls, conversions and transfer into the actual argument.
For folded constants the supplement checks the emitted integer against
the source operation at that length and size. It rechecks the other
bindings, including widths and entry field positions, against the
sealed [operand shapes](execution-operands.md).

## Proof

[ExecutionDimensions.lean](ExecutionDimensions.lean) proves the following
for all 15 length and size pairs. The divisor is positive and divides the
length exactly. The C calculation succeeds at every signed conversion.
The result `(n / e) * (n / e) * e` equals the dependent type index
`(n / e) * ((n / e) * e)`. For these positive divisors the pinned GMP
implementation takes the floor division branch.

The generated `DimensionRows.lean` checks all rows and instantiates
`covered` for every opcode and helper reply, including an unsupported
length. `every_site` gives the ordered list of typed values and the
index equality for each arm, using the earlier argument theorem on
the suffix beginning at position two. `related` permits different state
types. It threads the state through the length read and then the
feature query. Each helper must return matching answers and preserve
the given relation. On the call path the theorem stops at execution
entry. The CPU feature helpers, execution bodies, exception payload
handling after exit and memory behavior remain outside this result.

Trusted inputs include the Python projections, Sail typecheck, earlier
dispatch and signature bindings, successful runtime storage operations
and the mathematical GMP contracts on LP64. The error path assumes the
usual exception constructor and copy behavior and a clear pending flag
at decoder entry.

[Feature and length selection](feature-bank.md) discharges the
feature-query premise in a separate composition. It also checks the
choice between the two underlying length sources.

## Reproduction

Run from `formal/native/reconciliation`. Set `packet` to the extracted
Sail qualification, `arm` to the dispatch qualification's `arm64`
directory, and `operands` to the sealed `execution-operands` directory.
Use an absent `out` directory and Lean 4.30.0 for fresh verification.
The offline check uses the extracted `execution-dimensions` directory
as `archive`.

```sh
python3.12 -OBS operand_proofs.py --run-dimensions --packet "$packet" --arm "$arm" \
    --operands "$operands" --out "$out" --lean-bin "$leanbin"
python3.12 -OBS operand_proofs.py --run-dimensions --packet "$packet" --arm "$arm" \
    --operands "$operands" --archive "$archive"
```

Both commands use Kamotsu to build the [native reader](operand_inventory/README.md).
The first command runs Lean and `leanchecker` on three modules with one
worker. It checks 31 dependencies including 21 from the operand theorem.
Five negative examples cover zero division, overflow, incorrect results,
a changed folded constant and an invalid length. Both commands reject
21 edits to source, C and slot records. The offline command recomputes
the projection and compares the five files, including the pinned logs.
It does not invoke Lean.

The report SHA-256 is
`48cdaf4ba31a0f5271909aa78d42c40518bebce9176c88a083d6ca651395c95d`.

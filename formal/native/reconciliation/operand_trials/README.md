# Scalar and helper trials

The [scalar audit](../scalar-trials.md) invokes `operand_proofs.sh --run-trials`.
The [helper audit](../execution-helpers.md) and [carry audit](../execution-carry.md)
use this package with their matched projections. Use Kamotsu built from this checkout.
The host reads the pinned inputs, runs a trusted object for fresh trials
and compares the report with its archive pin.

* `scalar-c` and `helpers-c` [construct the C harnesses](src/harness.mkt)
  from the inspected model declarations, observed ABI and driver bodies.
  The scalar harness checks the instruction set selection, PSTATE widths
  and four AA64EL slots. The helper harness verifies the enumeration and
  layout declarations and all 14 function prototypes.
* `answers` [evaluates the scalar domain](src/scalar.mkt) and emits
  a JSON header, 31,857 little-endian words and a Lean module.
  `compare` rejects wrong byte counts and reports the index of the
  first changed word. The answer generator exercises all 15 changed
  indices and both length controls.
* `wires` [evaluates the projected immediate bits](src/wire.mkt),
  including constants, inverted input bits and the reserved case.
  It uses the declared constructor order for enumerations. The output
  contains the 34,353 expected little-endian helper observations.
* `carry` checks both 32-bit results and both carry wires at each
  selector in the four helper and carry-in banks. It rejects unequal
  tuples, incorrect bank order and wires outside the low seven bits.
  For every 12-bit immediate it writes the A32 result and flag followed
  by the Thumb result and flag, all as little-endian 64-bit words.

Run these checks from the repository root with jq and shasum. A checker
binary can be passed as the only argument. The second command also
requires Lean 4.30.0 and leanchecker.

```sh
sh formal/native/reconciliation/operand_trials/test.sh
TRIAL_CHECK_LEAN=1 sh formal/native/reconciliation/operand_trials/test.sh
```

The portable checks compare both C sources, all three observation buffers,
the scalar answer tables and the complete proof source against the
earlier independent generators. They reject 17 observation edits and
25 changes to declarations, features, sources and projected helper data,
and six additional changes to the 16,384 carry pairs.
The model and helper projection are synthetic. The tests do not link the
archived Arm object. The optional Lean run checks the 61 declarations
in the five scalar modules.

# Scalar helper trials

[The trial reader](operand_trials/README.md) calls the original helper symbols
in the complete repaired Arm object. It rechecks the source functions,
C bodies and negative controls in [the scalar guard reader](scalar_forms/src/guards.mkt),
the instruction set selection, PSTATE widths, AA64EL slot order and
runtime hashes. One process initializes the model and calls
`z__InitSystem` before these checks.

| Operation | Observations | Inputs |
|---|---:|---|
| Highest set bit | 56 | Every 3-, 4- and 5-bit string |
| Lowest set bit | 56 | Same, including zero |
| Unspecified memory operation | 1 | Unit |
| Current instruction set | 15,872 | Feature mask, nRW, T and IT |
| Inside an IT block | 15,872 | Same states |

The driver records signed 64-bit results in little-endian order. The
highest and lowest scans return −1 and the input width respectively on
zero. `zundefined_MemOp` returns `MemOp_LOAD`, the first of three legal
choices. This establishes compatibility with one unspecified source
choice. It imposes no equality with every choice.

All 16 assignments of AA64EL0 through AA64EL3 are tested in AArch32
state. All 15 nonempty masks are tested in AArch64 state. AArch64
state with no AArch64 support would violate the assertion in
`UsingAArch32`, so the harness skips those 512 combinations. For every
included mode it sets both values of T and all 256 IT bytes. It expects
7,680 A64, 4,096 A32 and 4,096 T32 selections. Exactly 3,840 T32 cases
have a nonzero low nibble. It also checks the pending exception flag,
the three PSTATE fields and the four feature bits for unexpected changes.

`scans.json` records width, input, high index and low index in order.
`routes.json` records the feature mask, nRW, T and instruction set
ordinal. Each route produces 256 pairs of observations in increasing
IT order. `observed.bin` includes all 31,857 observations. Four body
changes, fifteen changed replies, a truncated result and an extra byte
must be rejected.

## Reproduction

Run from `formal/native/reconciliation`. Use the extracted Sail packet,
the `arm64` subdirectory of the dispatch qualification, the retry
qualification containing `feature-bank`, and the exact repaired
`armv9.o` from the native rebuild. Use a new `out` directory.

```sh
ulimit -S -s 65520
python3.12 -OBS operand_proofs.py --run-trials --packet "$packet" --arm "$arm" --root "$root" \
    --object "$object" --gmp /opt/homebrew/opt/gmp --lean-bin "$leanbin" --out "$out"
python3.12 -OBS operand_proofs.py --run-trials --packet "$packet" --arm "$arm" --root "$root" \
    --archive "$out"
```

The native executable digest is specific to the qualified Darwin
arm64 toolchain. Either command accepts `--lean-bin` for an additional
Lean 4.30.0 and `leanchecker` replay. This run checked 61 declarations,
including three generated proofs in `ScalarTrialAnswers.lean`. They
connect the scan answers to the source search and emitted loop, check
each mode and identify both sides of `inIT` with the low-nibble test
for any byte. The packet contains reproducible proof sources. The
offline command without `--lean-bin` compares these sources, the driver,
the observations and the pinned report without executing Lean or C.

The trials concern these individual symbols with controlled input
fields and initialized storage. They do not cover the rest of each
decoder, arbitrary states, compiler correctness or general S1 soundness.

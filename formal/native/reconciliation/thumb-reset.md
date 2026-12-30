# Thumb execution from reset

A complete native execution reaches the T16 sequential PC discrepancy in the original Sail 0.19 emission. The adapter initializes RAM and calls the real `zstep_model`. It leaves the registers, decoder, memory functions, exception handlers, return paths and cycle hooks to the model. This is a separate experiment from the scripted [wrapper probes](top-control.md).

The first T16 instruction at `0x1000` is `0x2007`, a MOVS of 7 into R0. All three machines execute that instruction and clear the taken-branch flag. The original advances to `0x1004`, skipping the instruction at `0x1002`. Both derived models advance to `0x1002`. Three successive MOVS instructions leave the original at R0 values 7, 34 and 68. The two derivatives observe 7, 17 and 34.

| Model | C bytes | SHA-256 |
| --- | ---: | --- |
| Original | 162,046,875 | `ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748` |
| Two wrapper edits | 162,047,050 | `dfca2f7acb0fdc5a834a1008ea01697594e09b8db6a576d56fbb6d264025e887` |
| Three further width edits | 162,047,178 | `3c02bada0e850f9ae1cbeadb1f0b6ace4dc5caf1635577d473531f458993dba7` |

The [first patch](wrapper_repair/README.md) restores the sequential T16 step and bypasses the unmatched exception fallthrough. The [additional patch](thumb_trials/src/width.mkt) restores the dynamic width in `NextInstrAddr` and the valid instruction-length branches of both `AArch64_ExceptionClass` and `AArch32_ExceptionClass`. Each derivative is built privately. Both patches are retained in application order, as `wrapper.patch` and `width.patch`. Neither patch changes the upstream model or compiler.

## Reproduce

Use a Kamotsu built from this checkout. The [Makoto reader](thumb_trials/src/main.mkt)
checks the [case plan](thumb_trials/plan.json), parses the independent
C machine's output and compares the trace digest with all three frozen
profiles. It also checks that each width change reverses exactly and uses
`std::line_diff::unified_hunks` to place the edits within the full model.

The [width audit](thumb_width/README.md) checks the seven source
files and the four width consumers in each model. It checks the
collection, reads all 42 trials, compares profile differences and
writes the Lean inputs. After the host runs Lean and leanchecker,
the audit checks the 49 axiom reports and the refutations of nine
edited observations.

Run both portable tests from the repository root with `jq`, `gzip`
and `shasum`. They exercise the three width edits, the original
machine output reader, all three measured profiles and malformed
inputs without executing archived objects.

```sh
sh formal/native/reconciliation/thumb_trials/test.sh
sh formal/native/reconciliation/thumb_width/test.sh
```

For a new collection, run from `formal/native/reconciliation` with the pinned Arm directory in `arm`, the Sail runtime directory in `lib`, the GMP prefix in `gmp`, Lean 4.30.0's executable directory in `lean_bin`, and a private workspace in `work`. Each output path must be new.

```bash
model="$arm/c/armv9.c"
python3 -BO thumb_reset.py --model "$model" --runtime "$lib" \
  --gmp "$gmp" --clang /usr/bin/clang --jobs 2 --output "$work/collection"
python3 -BO thumb_reset.py --model "$model" --arm "$arm" \
  --collection "$work/collection" --lean-bin "$lean_bin" --output "$work/audit"
```

The first command recompiles all three C models and the original runtime. One worker is the default. The second can check an existing collection. It authenticates the pinned inputs and observations, reconstructs both patches, reads all four width uses, runs Lean and leanchecker, audits theorem dependencies and requires nine false recorded claims to fail.

For an additional trusted local build, [`thumb_reset.py --object`](thumb_reset.py) can run the same cases against a supplied model and object. Its report names each frozen profile with the same observation digest. The caller is responsible for establishing that the supplied object was compiled from the stated source.

```bash
python3 -BO thumb_reset.py --model "$other/armv9.c" --object "$other/armv9.o" \
  --runtime "$lib" --gmp "$gmp" --clang /usr/bin/clang --output "$work/other"
```

## Reset image and observations

Each trial launches a fresh process. [`thumb_machine.c`](thumb_machine.c) calls `model_init` and `z__InitSystem`, records the reset state, then writes code to RAM. The first eleven instructions execute from AArch64 EL3 at PC zero. They set SCR_EL3 to `0x501`, HCR_EL2 to `0x80000000`, SPSR_EL3 to `0x1f0` for Thumb or `0x1d0` for A32, and ELR_EL3 to `0x1000`. An ERET enters AArch32 User mode. RAM also contains a real A64 ERET at the synchronous exception vector `0x600`.

The cases include MOVS, NOP, an unconditional branch, a self-branch, CBZ, CBNZ, BEQ, BNE, SVC with a return to user code, UDF, BKPT, T32 NOP.W, A32 MOV and A32 SVC. The T16 branch to `0x1006` and the self-branch preserve their targets. CBZ branches with R0 zero. CBNZ falls through by four bytes on the original and two on both derivatives.

| Trial from `0x1000` | Original | Wrapper edits | Additional width edits |
| --- | --- | --- | --- |
| SVC #1 saved ELR_EL1 | `0x1004` | `0x1004` | `0x1002` |
| SVC #1 ESR_EL1 | `0x46000001` | `0x46000001` | `0x44000001` |
| R0 after SVC, ERET and MOVS | 34 | 34 | 17 |
| BKPT #1 ESR_EL1 | `0xe2000001` | `0xe2000001` | `0xe0000001` |
| UDF ESR_EL1 | `0x02000000` | `0x02000000` | `0x02000000` |
| NOP.W next PC | `0x1004` | `0x1004` | `0x1004` |
| A32 SVC #1 saved ELR_EL1 | `0x1004` | `0x1004` | `0x1004` |

The changes in the last column affect only SVC and BKPT among the fourteen trials. UDF follows the invalid-length case, where Sail selects one for the syndrome length bit. These exceptions enter AArch64 EL1. The corresponding AArch32 exception-class helper is covered by the static width comparison. This boot profile does not exercise an AArch32 EL1 exception target.

**A separate conditional-branch concern remains.** With Z and IT both zero, both `0xd001` and `0xd101` branch to `0x1006` in every model. The pinned Sail decoder for the T1 conditional branch tests `ConditionPassed()`, whose `AArch32_CurrentCond()` reads `__currentCond`. The wrapper selects the default condition `0xe` outside an IT block. The observed behavior is preserved in the test predictor and reported explicitly. The width patches leave this source-level issue open.

## Evidence limits

The three runs cover 42 trials, 528 steps and 570 observed states. Every state carries 55 fields including PC, two general registers, instruction details, branch state, the complete ProcState, exception state, selected system registers and SEE. The traces contain 31,350 integer observations. Forty-seven distinct rows are shared in the generated Lean constants.

[`ThumbWidth.lean`](ThumbWidth.lean) establishes the dynamic width formulas for arbitrary encodings, PCs and slice widths. The generated `ThumbCases.lean` checks the actual extracted choices, two counterexamples to the unrestricted width formula and all recorded rows against a finite predictor for these inputs. The predictor includes the shared BEQ and BNE behavior. Its reset setup, SEE tags and case semantics are explicit. It does not formalize arbitrary Sail execution. The harness, pinned source and C readers, C compiler, runtime and recording remain trusted. These results establish concrete reachability in the generated machines and compare the width choices to the pinned Sail source. They do not prove full ISA equivalence or validate all exception classes.

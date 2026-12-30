# A64 scalar floating-point conversions from reset

[The native trial](integrated_float_trials.py) exercises the real
`zexecute_aarch64_instrs_float_convert_int` handler through
`zstep_model`. Both links use complete generated Armv9.4-A objects and
the repaired Sail runtime. The second build includes the
[provisional constraint policy](constraint_guards/README.md). The trial
expects identical observations on these programs. The
[decoder qualification](conversion_decoder/README.md) separately checks argument
selection at the 56 static call sites, including the feature setting
that disables JSCVT.

## Reproduce

Use Kamotsu built from this checkout. The [Makoto trial
generator](float_trials/README.md) expands the clauses, encodes every
initializer, predicts register states and checks the complete binary16
sweep. Its portable fixture requires no Arm build.

```sh
sh formal/native/reconciliation/float_trials/test.sh
```

From the repository root, the archive replay needs the earlier Sail and
dispatch packets and the integrated trial evidence. It regenerates the
instructions, exact integer predictions, trace digests and Lean source.
It checks the audited dependency logs and every archived byte against
the report. It runs the Makoto readers without the two Arm links or Lean.

The [source manifest](simd_trials/oracles.json) checks the current
oracle sources separately from the recorded producer identity.
See [the trial reader](simd_trials/README.md#producer-identity).

```sh
d=formal/native/reconciliation
q=target/services-02
packet="$q/qualification-sail-20261221"
arm="$q/qualification-dispatch-20261221/arm64"
archive="$q/qualification-integrated-20261222/float-trials"
python3.12 -OBS "$d/integrated_float_trials.py" --packet "$packet" \
  --arm "$arm" --archive "$archive"
```

For a fresh run, point `leanbin` at the Lean 4.30.0 `bin` directory.
Use the original macOS ARM64 compiler, GMP and the two qualified build
trees. Fresh execution rechecks the five Lean declarations with
`leanchecker` and requires Lean to reject eight false statements.

```sh
work=$(mktemp -d)
python3.12 -OBS "$d/integrated_float_trials.py" --packet "$packet" \
  --arm "$arm" --build "$q/armv9-integrated-20261222" \
  --policy-build "$q/armv9-policy-20261222" --gmp /opt/homebrew/opt/gmp \
  --lean-bin "$leanbin" --out "$work/float-trials"
```

Expected SHA-256 of `report.json` is
`c2bb72ec4572346e74f95cbdaecde21e961e91889992bc9c86c5fe28d2945df9`.

## Coverage per build

Every program starts in a new process with `model_init` and
`z__InitSystem`. The driver writes only the instruction words.
General-purpose register inputs come from MOVZ and MOVK. FMOV loads
both vector lanes. MSR sets NZCV, FPCR, FPSR and CPTR_EL3. The trial
compares a snapshot at reset and after each instruction.

| Measurement | Count |
| --- | ---: |
| Programs | 6,381 |
| Executed instructions | 2,789,767 |
| Snapshots | 2,796,148 |
| Floating-point to integer | 1,317,860 |
| Signed and unsigned integer to floating-point | 6,156 |
| FJCVTZS | 153 |
| FMOV including setup | 66,624 |
| Undefined encodings | 92 |
| Trapped by CPTR_EL3 | 83 |

The 14 decoder masks give 129 words with the two register fields left
open. With JSCVT and FP16 enabled, 83 reach the handler. These comprise
60 ordinary floating-point to integer forms, 12 in the other direction,
10 moves and FJCVTZS. Each selector runs with FP enabled and with
CPTR_EL3.TFP set. The 46 invalid encodings raise an undefined instruction
in both cases. Valid encodings with TFP set produce the FP access trap.
These runs check the saved syndrome, PC and processor state.

The binary16 sweep exercises all 65,536 bit patterns in each of 20
float-to-integer forms, yielding 1,310,720 results per build. It covers
both destination widths, signed and unsigned results, ties to even,
ties away, and rounding toward positive infinity, negative infinity or
zero. Each conversion has a fresh FPSR. The sweep includes every NaN
payload, each infinity and both signed zeros at the reset FPCR.

The other 919 programs include binary16, binary32 and binary64 boundary
values, subnormal flushing, exact and inexact results, saturation,
half-precision overflow, sticky flags, JavaScript conversion around
32-bit boundaries, XZR, both halves of a vector and preserved upper
elements when FPCR.NEP selects merging. Integer-to-float cases exercise
all four FPCR rounding modes. Inputs for the wider formats are sampled.

## Independent checks and receipt

[The oracle](float_trials/src/scalar.mkt) uses integer significands,
exponents, quotient and remainder. It does not invoke a host floating
conversion to obtain an expected result. It checks rounding, invalid,
overflow, inexact and input-denormal flags, JS low bits and NZCV, and
register preservation. [The Lean proof](IntegratedFloatRounding.lean)
relates magnitude rounding to rounding the floor and a nonnegative
error for either sign and every supported direction. It also checks
the negative floor decomposition, truncation toward zero, the JS
range predicate and invariance of the low 32 bits under subtraction
of a multiple of 2³².

A [second calculation](float_trials/src/half_check.mkt) represents
finite binary16 values in units of 2⁻²⁴. It uses independent rounding
biases and separate saturation logic for nonfinite inputs. This
calculation and the original host binary16 reader agreed on all
1,310,720 destination and FPSR pairs. Ten synthetic corruptions change
individual observation slots, including the saved syndrome, FPCR, FPSR
and both register files. Each must fail at the selected slot.

The runner compares the complete state byte string against the oracle
and across both links before recording a digest. The packet stores
the following data.

* `programs.bin` concatenates a little-endian 32-bit count and the
  corresponding 32-bit instruction words for each program.
* `traces.json` records the suite name, byte offset and length in
  `programs.bin`, byte offset and length in `answers.bin`, and the
  SHA-256 of all snapshots in that program. Each snapshot contains
  111 little-endian 64-bit words. The first 16 hold PC, instruction,
  SEE, NZCV, EL, SP selection, nRW, ESR/FAR/ELR/SPSR at EL3, FPCR, FPSR,
  CPTR_EL3 and the two feature replies for AltFP and JSCVT. They are
  followed by X0–X30 and the low and high limbs of V0–V31. The driver
  also rejects a pending exception or nonzero upper SVE data.
* `answers.bin` records the destination value as eight little-endian
  bytes and FPSR as one byte for every exhaustive binary16 case, in
  program order. `forms.json` gives the decoded fields and selector tags.

The Python oracle and readers, GMP representation, C compiler and
snapshot ABI remain trusted. The Lean theorems concern the arithmetic
after significand decomposition. General expression evaluation,
exception delivery, all FPCR settings and arbitrary wider inputs are
outside this qualification. The observations check the generated model
under its reset configuration. They do not establish equivalence to
physical hardware or a complete Sail-to-C semantics theorem.

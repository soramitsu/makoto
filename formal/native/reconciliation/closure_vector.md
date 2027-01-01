# SIMD floating-point to integer conversion

The earlier [packed-register proof](concrete-vector.md) used the same
abstract element operation in its source and generated loops. This
packet constructs separate operations for `FPToFixed` with zero
fractional bits. [The composition theorem](ClosureVectorConvert.lean)
uses them in the two loops starting from an accepted inner decoder.

The two floating-point to integer handlers have 40 decoder call sites,
280 argument positions and 80 legal forms before register selection.
The theorem allows arbitrary five-bit registers, including aliases, and
all input patterns at widths 16, 32 and 64. It covers signed and unsigned
results and all five decoded rounding directions. The eight decoder
sites using `FixedToFP` remain outside this extension.

## Reproduction

Run the [source binding regression](vector_fixed/README.md) with a
Kamotsu built from this checkout. It uses compact source excerpts and
checks both translations and all 17 refusal cases. To replay the full
packet from the repository root, also supply the earlier Sail, dispatch
and [vector packets](concrete-vector.md).

```sh
d=formal/native/reconciliation
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh "$d/vector_fixed/test.sh"
sh "$d/fixed_closure/test.sh"
q=target/services-02
packet="$q/qualification-sail-20261221"
arm="$q/qualification-dispatch-20261221/arm64"
concrete="$q/qualification-concrete-20261222"
python3.12 -OBS "$d/integrated_float_trials.py" --run-fixed --packet "$packet" --arm "$arm" \
  --concrete "$concrete" --archive "$q/qualification-closure-20261222/vector"
```

Portable replay authenticates the parent evidence, regenerates the
arithmetic bindings, controls, programs, expected trace digests and
Lean sources, and checks every packet file. It uses the authenticated
Lean dependency logs and requires no native execution.

For a fresh qualification, set `leanbin` to the Lean 4.30.0 `bin`
directory. Use the original macOS ARM64 toolchain, GMP and the two
qualified build trees. Both contain the two runtime repairs. The
second also uses the [provisional constraint policy](constraint_guards/README.md).

```sh
work=$(mktemp -d)
python3.12 -OBS "$d/integrated_float_trials.py" --run-fixed --packet "$packet" --arm "$arm" \
  --concrete "$concrete" --build "$q/armv9-integrated-20261222" \
  --policy-build "$q/armv9-policy-20261222" --gmp /opt/homebrew/opt/gmp \
  --lean-bin "$leanbin" --out "$work/vector"
```

Expected SHA-256 of `report.json` is
`bd1286c269ea12e1ac80ac22eb725d53a3f1eba55a0a0b2254e812deb6bc95b1`.

## Source bindings and proofs

[The native reader](vector_fixed/src/binding.mkt) checks the pinned Sail bodies,
their generated C counterparts in both models, the FPCR field getters,
integer slice helpers and the relevant runtime operations. It parses
the arithmetic right-hand sides of the source and resolves C temporary
operands inside the corresponding branches. All 17 assignments of
unsigned magnitudes in the three unpack paths have matching expression
trees. The sign application is checked separately. The packet records
the floor, residual, increment, saturation and exception paths in
`primitives.json`. Every model must reject 17 altered inputs including
a changed subnormal exponent, rounding comparison, exception priority,
integer slice, GMP floor and exponentiation step.

Nine Lean modules and `leanchecker` audit 82 declarations, including
45 added here. A fresh run requires Lean to reject 15 false claims.

* [Arithmetic](ClosureVectorNumber.lean) proves the repeated-squaring
  loop, invariance of rounding under rational reduction, equivalence
  with rounding an absolute magnitude, and signed or unsigned clamping.
  It reuses the [earlier direction proof](IntegratedFloatRounding.lean).
* [Unpacking](ClosureVectorUnpack.lean) compares mask and shift against
  quotient and remainder. It reconstructs the exact magnitudes of
  normal and subnormal values and covers signed zero, both NaN classes,
  the infinity sentinel, and flushing under FZ16, FZ, AH and FIZ.
  FPUnpack clears AHP before these branches.
* [Integer slices](ClosureVectorRuntime.lean) relate the GMP bit-test
  and set loop to two's complement truncation, including the low bit of
  negative integers for ties to even. The proofs cover mask widths
  and the bounds on the exponent passed to the runtime.
* [Exception effects](ClosureVectorEffects.lean) check the enable gates,
  sticky FPSR updates, early exit, target EL, syndrome, preferred address
  and vector offset at the A64 delivery interface. No trap can change
  the result when the effective enables are clear. On this path the
  proof permits any replies to the unknown-value requests.
* [Composition](ClosureVectorConvert.lean) shows that the two element
  operations agree on result, state and possible failure, and applies
  this equality to the prior decoder, ordered traversal and packed
  register theorems. The `throughConversion` theorem leaves the state
  transition inside `AArch64_TakeException` as a common parameter.

When traps are enabled the comparison selects the C replies to the
Sail unknowns. The accumulated exception byte starts at zero, the ASE
reply is false and syndrome bits 10 through 8 are zero. The configured
TFV rule sets bit 23 for either ASE reply. The resulting 25-bit
syndromes are `0x800001`, `0x800010` and `0x800080` for invalid,
inexact and input denormal, respectively. The trap request projection
omits unused exception record fields.

## Native checks per build

[The Makoto trials](simd_trials/src/main.mkt) use the same entire object
observer and reset sequence as the [earlier trials](integrated-float-trials.md).
They compare every observed byte with the independently prepared
expected trace. A failing lane must preserve the destination and the
effects of earlier completed lanes. In the invalid cases after lane
zero, a preceding exact input of 1.5 raises sticky inexact before the
trap. The implementation must also preserve the preexisting QC bit.
Run `sh formal/native/reconciliation/simd_trials/test.sh` for the
standalone control and exception fixtures. The [trial reader](fixed_closure/README.md)
checks both linked observers against the generated pages in order.

| Suite | Programs | Steps | Snapshots |
| --- | ---: | ---: | ---: |
| Control combinations | 384 | 111,952 | 112,336 |
| NaN trap | 230 | 12,600 | 12,830 |
| Infinity trap | 230 | 12,570 | 12,800 |
| Inexact trap | 230 | 12,520 | 12,750 |
| Input denormal trap | 100 | 5,490 | 5,590 |
| Total | 1,174 | 155,132 | 156,306 |

Control trials run all 64 combinations of FIZ, AH, NEP, FZ16, FZ and
AHP on three operand frames for every legal form. The 790 trap trials
exercise each possible lane position on each applicable form. Half
precision uses FZ16 without the input denormal event. `programs.bin`
stores the counted little-endian words. `traces.json` records suite,
byte offset, byte length, snapshot digest and any trapping lane.

## Scope

The source readers and the translation from checked expressions and
control paths to Lean definitions remain trusted. The proof assumes
successful access checks, matching initial register and control
readings, the supplied merge decision, noninterfering scratch storage,
exact GMP arithmetic and a common lower exception-delivery operation.
It does not establish compiler correctness, unrestricted equivalence
for nondeterministic choices or the semantics of all execution targets.

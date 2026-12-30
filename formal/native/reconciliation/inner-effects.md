# SVE predicate-count execution effects

The [native qualification](count_sites/README.md) selects each surviving execution
callee with a direct call to `DecodePredCount`. The Sail and repaired
Armv9.4-A C searches independently find the same 64 of 2,573 execution
targets. The [site inventory](execution-sites.md) associates them with
176 of 11,235 static calls. They use 80 distinct ordinary operand rows
and 968 argument positions across 64 decoders.

| Family | Targets | Calls | Enabled native trials |
|---|---:|---:|---:|
| CNT into X | 4 | 4 | 5,120 |
| INC and DEC into X | 8 | 40 | 10,240 |
| Saturating INC and DEC into X | 32 | 32 | 40,960 |
| INC and DEC into Z | 6 | 30 | 7,680 |
| Saturating INC and DEC into Z | 12 | 60 | 15,360 |
| PTRUE and PTRUES | 2 | 10 | 10,240 |
| Total | 64 | 176 | 89,600 |

## What the proof says

[InnerArguments.lean](InnerArguments.lean) decodes the fields of an
arbitrary common instruction word and builds both calls in parameter
order. In generated `InnerRows.lean`, `NiuePay.InnerEffects.both_calls`
checks the slot list at the original `ExecutionOperands.Fixed.rows`
index and proves that both sides supply the same decoded arguments.
For the 140 calls with a length parameter, `Selected` requires the
current length to match the chosen literal. For the other 36 it
requires one of the five supported lengths from 128 through 2048 bits.
The theorem derives the element size, immediate and register bounds
from the row and the word.

`NiuePay.InnerEffects.every_site` takes a member of `sites`, the word,
the selected length, arbitrary initial temporary contents for both
sides and the shared outcome of `CheckSVEEnabled`. A trap passes through
with no further transfer. For normal return the theorem gives identical
complete projected states after the operation. The projection has X,
Z and P register banks and NZCV. For P and Z writes the generated
code preserves the high bits. This refines the permitted Sail choice
`ConstrainUnpredictableBool(Unpredictable_SVEZEROUPPER) = false`.
The alternate choice can clear these bits.

[InnerEffects.lean](InnerEffects.lean) relates bit-vector arithmetic
to the generated signed reads, integer comparisons, clamping and
modular results. It proves that a loop overwrites each selected lane,
that shifting and masking agree with extraction by division, and that
packed stores preserve the upper bits. Other registers keep their
values. Scalar destination 31 discards the write. The predicate case
sets the low bit of each active element, computes flags from the
nonempty test and updates NZCV only when requested. The count theorem
checks both extracted tables against a formula for all 640 combinations
of five lengths, four sizes and 32 patterns.

## How the bodies are checked

The [Sail reader](vector_reader/src/counts.mkt) matches all tokens of
each body after normalizing whitespace. The [C parser](helper_syntax/src/main.mkt)
resolves labels and lowers the generated conditionals to branch edges.
The [symbolic machine](vector_reader/src/machine.mkt) projects
data flow and ordered effects from the flattened control flow. It checks
the enable call and exception exit, follows both predicate decisions
and checks the complete loop bound, direction and update using a
symbolic index and accumulator. The loop step loses access to other
loop-carried scratch values. The two independent projections must
select the same operation and use the pinned formal parameters.

Run `sh formal/native/reconciliation/helper_syntax/test.sh` and
`sh formal/native/reconciliation/vector_reader/test.sh` with a Kamotsu
built from this checkout. The count fixtures cover ten synthetic bodies
and all five branch assignments per body. They check both classifications
and the original instruction and visit counts. The pinned model and
whole-helper observations below require the separate Arm packet.

The [native helper checks](reply_tables/README.md) read 20 helper bodies
per language. They use syntax checks for supported Sail register
operations and scans, interpret the count tables and test sign,
extension and saturation with symbolic bits or integer regions. They
check 1,860 lane placements and 214 distinct predicate states, plus
X, Z and P accesses at every applicable register index. The 281
negative controls cover changed source operands, exception and loop
tests, scaling, directions, signedness, flag writes and helper bodies.

The shared grammar, binding to model coordinates, helper projections and
transcription into Lean remain trusted. The model assumes the same
state after the enable check, stable current length, successful storage
and runtime operations, and the supplied semantics for registers, GMP
and bit-vector primitives. The result is conditional on reaching a
corresponding call. This packet alone does not prove selection or trap
routing from an arbitrary initial machine state, C memory safety,
whole-model equivalence or general source soundness.

## Native evidence

The [driver](operand_proofs.py) generates the [trial streams](count_trials/src/main.mkt) and links the repaired object with
the pinned runtime. It initializes a non-streaming EL3 state, enables
SVE and sets ZCR_EL3 for each length. Each target runs for every
applicable length, size and pattern with eight samples varying
registers, flags and data near arithmetic boundaries. It tests both
values of Boolean parameters even when a particular decoder supplies
only one. This is direct callee testing. Every record checks the
observed count, NZCV and full destination against a separate arithmetic
calculation. The driver checks sentinel registers, PC, SP_EL0, PSTATE,
vector lengths, unit return and exception status. For X31 the recorded
value is the unchanged X0 sentinel.

A second test clears CPTR_EL3.EZ at VL 128. Each of 65 forked children
starts from the same initialized state. The first calls `zCheckSVEEnabled`
directly. Each remaining child calls one execution symbol. All produce
`Error_ExceptionTaken` with the expected throw location and syndrome
`0x66000000`, leave X, Z and P unchanged and agree on PSTATE, PC,
stack pointers, branch state and the measured EL3 exception registers.
This checks one disabled configuration.

## Reproduce

Use `kamotsu` and `makotoc` built from this checkout on PATH. From the
repository root the following commands check generated data, the emitted
C driver and both Lean tables. The packet commands below check the
specific signed inputs and native execution.

```sh
r=formal/native/reconciliation
sh "$r/count_sites/test.sh"
sh "$r/reply_tables/test.sh"
sh "$r/count_trials/test.sh"
sh "$r/count_chain/test.sh"
```

From the repository root set `object` to the rebuilt repaired `armv9.o`
(SHA-256 `4d9c8abf10047b6a29c4700923148894e3dee86cac7553cfd4782e8a5d600e23`),
`leanbin` to the Lean 4.30.0 directory containing `lean` and
`leanchecker`, and `out` to a new directory. Fresh replay uses the
qualified Darwin arm64 toolchain and checks 129 declarations in five
modules, including 33 new declarations.

```sh
ulimit -S -s 65520
d=formal/native/reconciliation
e=target/services-02
packet="$e/qualification-sail-20261221"
arm="$e/qualification-dispatch-20261221/arm64"
root="$e/qualification-retry-20261221"
operands="$e/qualification-operands-20261221"
python3.12 -OBS "$d/operand_proofs.py" --run-effects --packet "$packet" --arm "$arm" \
    --root "$root" --operands "$operands" --object "$object" \
    --gmp /opt/homebrew/opt/gmp --lean-bin "$leanbin" --out "$out"
python3.12 -OBS "$d/operand_proofs.py" --run-effects --packet "$packet" --arm "$arm" \
    --root "$root" --operands "$operands" --archive "$out"
```

Offline replay recomputes projections, negative controls, enabled
expectations and proof sources, checks the disabled comparisons and
compares all files and recorded logs to the pinned report. It does
not rerun Lean, the compiler or the model. `targets.json` lists
callee symbols. `calls.json` records the zero-based site ordinal,
decoder, call ordinal, target, program, original operand row, Sail and
C operations, length, size, scalar width and Boolean control. Zero in
the length or size field denotes a dynamic value. `counts.json` pairs
the two count tables. `observed.bin` has the enabled observations and
`traps.bin` has 65 records of 336 bytes each.

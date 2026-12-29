# Concrete low-bit scans and IT block entry

The [availability partition](inner-replies.md) records 12 sites
using the lowest-set-bit primitive and 24 requiring instruction-set
support. [The native reader](primitive_sites/README.md) matches those 36 sites
to the precise decoder, local ordinal, ordered program, early
event code and previous proof ticket. The generated result is
`NiuePay.InnerPrimitive.available`. It supplies the operand
preconditions and obtains the same argument vector on both sides
after a successful early path and passed gate.

| Use | Decoders | Sites | Previous ticket family |
|---|---:|---:|---|
| Five-bit scan | 5 | 12 | Guarded |
| IT state | 19 | 19 | Guarded |
| IT state with another helper | 2 | 2 | Builtin |
| IT state with shift result | 3 | 3 | Replies |

## Five-bit scan

All five decoders belong to the A64 floating-point and SIMD
dispatch group. Four have one call each. The insert decoder has
eight retained calls. The binding checks the actual `imm5` parameter,
its offset 16 and width five, the conversion to a five-bit C value,
the helper, and the initial size rejection on both sides.

[InnerPrimitive.lean](InnerPrimitive.lean) installs a concrete
implementation for the `lowest` request on one argument in the
range 0 through 31. Other requests retain the original machine
read operation. The source scans upward and returns five if no
bit is set. The generated loop tests the index before each access.
A sixth test accounts for the loop bound after all five bits were
clear. `scan` proves the emitted scan returns a value, and `five`
supplies the source result required by the guarded operand proof.
The machine equality and `traces` theorems apply to this concrete
implementation, including the zero-input case. The two sides still
share the surrounding state and any unrelated helper semantics.

## T16 provenance and the architecture assertion

All 24 IT consumers are in the T16 group. They compute `setflags`
as the negation of `InITBlock()` after `ConditionPassed()`. The
reader checks the Sail binding and actual C call and negation in
each body. It also checks the feature tests, `UsingAArch32`,
`CurrentInstrSet`, the IT test and the scalar proof inputs against
the [native trial packet](scalar-trials.md).

For a normal [instruction fetch](top-control.md), T16 is reached
only through the AArch32 branch with the Thumb bit set and a
halfword whose five highest bits are below 29. The reader compares
the lowered source and C fetch decisions and verifies the
zero-extended returned halfword. It follows the instruction tuple
through the instruction wrapper and both the initial and possible
SEE retry attempts. Encoding two selects `ExecuteT16`, which sends
the low halfword to `__DecodeT16`.

The theorem assumes that this fetch produced the opcode and
**the nRW bit sampled at fetch is preserved to the IT consumer**.
That premise applies across the intervening hooks and any retry.
The proof derives AArch32 mode from the fetch branch. This suffices
even when none of the four AArch64 feature bits is set. The IT
result uses the current Thumb and IT register values. The theorem
does not claim preservation of nRW across arbitrary helper effects
or cover a direct invocation with an unrelated fetch record.

## Reproduction

Use the [join replay variables](inner-join.md), the qualified
`paths`, `guarded`, `builtin` and `replies` outputs and a new
directory `primitive`.

```sh
ulimit -S -s 65520
python3.12 -OBS operand_proofs.py --run-primitive --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --paths "$paths" \
  --guarded "$guarded" --builtin "$builtin" --replies "$replies" \
  --out "$primitive" --lean-bin "$leanbin"
python3.12 -OBS operand_proofs.py --run-primitive --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --paths "$paths" \
  --guarded "$guarded" --builtin "$builtin" --replies "$replies" \
  --archive "$primitive"
```

The fresh run checks 51 modules and 441 declarations including
the parents. Five false claims exercise the nRW test, Thumb test,
T16 threshold, zero scan and high-bit scan. Both modes rebind
the raw bodies and compare the pinned native trial observations.
Neither repeats the native compilation. Archive mode compares
the regenerated evidence and checked logs without invoking Lean.

`selected.json` stores global site, decoder, local ordinal, program,
prior family, prior row and condition. `groups.json` maps decoder
names to dispatch group, tag and execution target. `route.json`
records the normalized fetch and dispatch programs and the
instruction-wrapper call indices. These bindings and the supporting
readers are outside the Lean kernel. The expected SHA-256 of
`report.json` is
`f64506529eae7c962dbe36e6c44b203b6abc4a274251214c271fffcdda3bae1d`.

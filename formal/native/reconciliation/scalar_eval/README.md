# Scalar program interpreter

The [scalar audit](../concrete_scalar.md) executes the same projected
programs and request frames in this interpreter and the two Lean models.
The C observer receives those requests directly. The Makoto interpreter
reads neither the native outputs nor the Lean programs.

## Reproduce

With Kamotsu built from this checkout, jq and shasum, run

```sh
sh formal/native/reconciliation/scalar_eval/test.sh
```

The fixture checks 3,648 states for 19 synthetic targets and 19,776
dynamic events. The reference hash includes every serialized post-state
and the per-target event counts produced by the earlier interpreter.
The script rejects 24 bad inputs, including an invalid target ordinal
and nonzero padding in the very last frame.

Set `LEAN_BIN` to the directory containing Lean 4.30.0 and leanchecker
to compile the rendered fixture, replay the modules and compare every
word with both Lean models. This also checks that changing one PC bit
fails at the right trial. To reuse frozen binaries, pass the evaluator
as the first argument and set `SCALAR_SAMPLES` and `SCALAR_ROWS` to
the two other executables.

## Data format

Run `scalar_eval PROGRAMS ENUMS INPUTS`. The first argument uses
[the renderer's ordered rows](../scalar_rows/README.md). The second
lists the constructor order of the six [enumerations](../scalar_samples/enums.json).
The third holds 192 little-endian [request frames](../scalar_samples/README.md)
per target. For each request the evaluator emits 34 little-endian
64-bit words in order, starting with PC, SP, packed flags and all 31
registers. One JSON object follows the complete binary stream and maps
each target name to its event counts. A rejected input emits no output.

The interpreter distinguishes bare integers from bit vectors of width
zero through 128. Floor division and modulo use `std::integer::floor_divmod`.
The rounded wire quotient truncates toward zero. A32 writes preserve
the high register half. A64 writes of width 32 clear it, and writes to
register 31 have no effect. Loops carry simultaneous updates, including
the initial values on a zero-trip loop. Expressions with short-circuit
operators evaluate only the selected arm.

The interpreter accepts up to 256 targets with nine arguments each,
65,536 reply or loop slots, 65,536 iterations per loop, nesting depth
256 and shifts of up to 4,096 bits in untyped arithmetic. It executes
the selected paths. The separate projection and scope checks still
apply to the entire program.

## Migration check

A separate comparison recovered 127 Sail programs from the local Arm
fixtures, including 88 AArch32 and 39 AArch64 routines. These contain
831 call sites and 68 branches. The original generator and interpreter
matched all 8,583,168 request bytes, 6,632,448 post-state bytes and
203,205 dynamic events. Both Lean models agreed on all 24,384 states.
The SHA-256 of the post-states alone was
`0c3141f4f15006fd8dbcd430210d0011544f19c3e80934bce8dd44010a7706e6`.

This comparison used the Sail projections. The corresponding local C
fixture had SHA-256
`24bc355cd812478dd075b63e437a715087d75a0ee6017ee8ddd1b771afcd84e1`.
Its projections for 122 of the selected functions matched. Two saturation
projections differed and the reader rejected an address calculation
and two logical operations. The full archive replay still requires
the [pinned policy model](../constraint_guards/README.md) and original packets.

# Interpreter value paths

Run the source audit with a matching Kamotsu from the repository root.

```sh
bash formal/lean/audit/NativeProof/runtime_rvalues.sh
```

Use `KAMOTSU` to choose a compiler or `RUNTIME_RVALUES` for a prebuilt
observer. Add `--write` to regenerate [the definitions](../RuntimeBitsSource.lean)
after reviewing a source change. Recheck [the proof](../RuntimeBits.lean).

[The slot audit](src/slots.mkt) checks the operand transfer, slot variants,
read, take, write and snapshot implementations. Its reviewed exceptions
are arbitrary-precision [coercion](big_coerce.rs.in),
[binary operations](../runtime_arithmetic/big_binary.rs.in) and
[shifts](../runtime_arithmetic/big_shift.rs.in). Outside those exceptions
the only early return in the rvalue dispatch must be the use of an operand
slot. All other machine results must pass through the common value wrapper.

The [operation audit](src/main.mkt) checks the operand carriers, bit casts,
wrapping, aggregate arms and scalar dispatch. It derives the division
operation, shift bound, direction and mask from the checked Rust expressions.
The reversed shift becomes a separate Lean term. The ordinary source check
requires rejection of [nine slot changes](mutations.json) and a change to
the arbitrary-precision carrier test.

The migration reproduced the original Lean definitions and tested 27
changed sources in each mode. The slot checks agreed on 17 accepted and 10
refused paths. The full projection agreed on five accepted and 22 refused
paths. In particular, a line comment inserted in a collection arm is allowed
by the slot check and refused by the stricter aggregate text check.

The release verifier replayed all 2,538 goals. The locked build reproduced
the executable and Ofuda byte for byte. All 586 interpreter examples agreed
with their native results.

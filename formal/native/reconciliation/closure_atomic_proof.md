# MemAtomic operation and conditional write

[The binding](atomic_bindings/src/main.mkt) reconstructs the policy C model
from the pinned inputs and checks the normal alternatives of
`MemAtomic` in `v8_base.sail` and `armv9.c`. The Sail function starts at
line 28334 in the new model. The C operation switch starts near line
267741. The checker reads all eleven named arms, distinguishes signed
and unsigned extrema, checks operand positions and checks the ordering
of the physical read, endian conversions, compare flag, conditional
physical write and returned temporary. It emits two Lean operation
tables and checks their agreement by cases.

[The Lean proof](ClosureAtomic.lean) has three main results.

* `operations` proves agreement for every bit width, old value, comparison
  and operand. The C-side projection uses natural-number arithmetic and
  low-bit reduction for addition and bitwise operations. Signed extrema
  select unbounded signed integers and truncate them back to the operand
  width. Unsigned extrema use natural numbers. These operations and SWP
  request a write even when the value is unchanged.
* `suppressed` proves the exact no-write condition. Only CAS and GCSSS1
  can suppress the write, and only when the comparison fails.
* `normal` composes the result with [sparse byte RAM](ClosureEffects.lean).
  It returns the converted original word, reads high byte first and
  performs the optional low-byte-first store. For any unique sparse
  heap and a byte count at most 2⁶⁴ it preserves uniqueness, reads back
  the expected physical word and leaves every location outside the
  span unchanged. The 64-bit address may wrap. The two sides use the
  same arbitrary word converter, including identity for little endian.

This is a projection of a normal access after address translation.
The Sail size check permits 1, 2, 4, 8 or 16 bytes. The mathematical
operation lemma permits arbitrary widths. The extraction checks selected
syntax and ordering. It assumes the helper contracts, a shared endian
conversion, successful allocation and that the physical access uses
the modeled RAM. The proof excludes exceptional control flow, device
memory, concurrent interference, tag and monitor effects, sampling and
the unmatched default arm. It supplies no linearizability or general
compiler correctness theorem. [The executable decoder
comparison](atomic_trials/src/main.mkt) is separate.

## Reproduce

From the repository root the archive command reconstructs the binding,
runs four source mutation controls and checks every proof file, table,
logged axiom dependency and the report digest. It does not run Lean.

```sh
e=target/services-02
proof=formal/native/reconciliation/closure_execution.py
set -- --packet "$e/qualification-sail-20261221" \
       --arm "$e/qualification-dispatch-20261221/arm64"
python3.12 -OBS "$proof" --run-atomic-proof "$@" \
  --archive "$e/qualification-closure-20261222/atomic-proof"
```

A fresh replay requires the Lean 4.30.0 bin directory with both
`lean` and `leanchecker`. It checks eight modules, including the six
RAM and storage prerequisites, and audits 49 named declarations.
The six deliberately false statements cover comparison success and
failure, signed ordering, bit clear, wraparound and unconditional swap.
The four changed source fragments alter Sail addition, the C store
guard, the minimum operation and the comparison predicate.

```sh
work=$(mktemp -d)
python3.12 -OBS "$proof" --run-atomic-proof "$@" \
  --lean-bin "$(dirname "$(command -v lean)")" --out "$work/atomic-proof"
```

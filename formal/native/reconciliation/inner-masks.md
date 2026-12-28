# DecodeBitMasks in the inner decoders

[The audit](mask_requests/src/main.mkt) joins the eleven decoder-local requests
to the exact early event lists, their guards and all 30 operand
positions that read a returned mask. Four SVE decoders use slices
of `imm13`, four logical-immediate decoders use individual fields,
and three bitfield decoders consume both outputs. These represent
20, four and six operand positions respectively.

## Checked statements

* [InnerMasks](InnerMasks.lean) evaluates the five actual arguments
  from any opcode. A normal result supplies both the write mask and
  the test mask in the [operand reply model](ExecutionReplies.lean),
  independently of the register bank or fallback value.
* [The arithmetic proof](InnerMaskArithmetic.lean) relates signed
  difference slicing to modular subtraction, low-bit extraction
  by AND to reduction modulo a power of two, and the two projections
  of the returned pair. It preserves the two different Undefined
  locations and the width assertion. The remaining size and
  replication checks follow from the six-bit selector and legal widths.
* [The transfer proof](InnerMaskTransfer.lean) finds this helper by
  decoder name and local event ordinal, evaluates its arguments in
  the current frame, and installs the two explicit responses.
  [The path proof](InnerMaskPaths.lean) gives prior guard failures
  priority. A normal helper retains the input store. Failure skips
  the continuation with the corresponding exception. Both facts hold
  for arbitrary handlers of other helpers. A selected call implies a
  normal pair and both actual `ExecutionReplies.answer` values.
* [The guard proof](InnerMaskSafe.lean) derives the field widths
  directly from the instruction. The logical and bitfield guards
  force `N = 0` for a 32-bit operation. Consequently the width
  assertion is unreachable after all earlier guards pass.
* Generated `MaskRows.lean` proves equality to the complete filtered
  list of mask requests and to the eleven indexed entries of
  `InnerPaths.inventory`. Its `each` theorem instantiates the
  normal-transfer, exception and guard implications at every site.
  The selector result is a parameter. The theorem applies to either
  arm of the source and generated selector equality.

## Replayed evidence and scope

[The existing paired interpreter](execution_replies_masks.py)
executes the pinned Sail and generated C helper bodies. It varies the
one-bit selector, both six-bit fields, immediate mode and width.
Symbolic unused high rotation bits cover the repeated cases. The two
interpreters agree with the compressed arithmetic projection over
32,768 combinations. Before applying decoder guards, 23,360 return
pairs, 1,216 take Undefined and 8,192 fail the width assertion.
The driver independently checks the two C exception locations and
the width assertion site, and compares the complete replay digest
with the pinned reply audit.

The Lean statements concern normalized expressions, arithmetic and
state transfer. The correspondence of source and C text with those
expressions, the paired interpreter, runtime primitives and the
projection to observable mask results remain trusted. This does
not establish equivalence of arbitrary C code, host assertion
behavior, memory management, the selected instruction bodies or
other helper families.

## Reproduction

Use `kamotsu` and `makotoc` built from this checkout on PATH. See the
[decoder regression commands](README.md#decoder-and-operand-regressions) for generated inputs.

From the repository root use Python 3.12 and set `evidence` to the
directory containing `requests`, `paths` and `masks`. For fresh replay
set `leanbin` to the directory containing Lean and `leanchecker` 4.30.0.

```sh
root=target/services-02
check_inner_masks() {
  python3.12 -OBS formal/native/reconciliation/operand_proofs.py --run-masks \
    --packet "$root/qualification-sail-20261221" \
    --arm "$root/qualification-dispatch-20261221/arm64" \
    --root "$root/qualification-retry-20261221" \
    --operands "$root/qualification-operands-20261221" \
    --requests "$evidence/requests" --paths "$evidence/paths" "$@"
}
check_inner_masks --archive "$evidence/masks"
ulimit -S -s 65520
work=$(mktemp -d)
check_inner_masks --lean-bin "$leanbin" --out "$work/rebuilt"
diff -qr "$evidence/masks" "$work/rebuilt"
```

The shared reconciliation CLI expects `--root`. The mask audit reads
its operand data from `--operands` and its request and path ledgers
from `--requests` and `--paths`.

The archive command checks the pinned parent and generated files and
repeats the paired helper computation without running Lean. Fresh
replay also runs the kernel checks and rejects six false claims.
The five data mutations change a request ordinal, rotation slice,
helper occurrence, consumer position or second-output key.

The packet contains 21 modules. The audit checks 178 named declarations
including 29 from this extension. Its canonical report SHA-256 is
`e488ffc0afa1ea35d03ce443d8300956fb7ee35cdb9aeda37a8f393a691633bd`.

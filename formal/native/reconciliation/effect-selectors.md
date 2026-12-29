# Reached DUPQ and XAR operands

The [selector supplement](operand_audit/src/main.mkt) closes the last operand
domain premise of the [deferred vector transfers](effect-remaining.md).
It adds proofs for the same two targets and 125 argument positions
already in that inventory.

| Target | Decoder ordinal | Ordered sites | Operand programs |
|---|---:|---:|---:|
| DUPQ | 228 | 1161–1165 | 696–700 |
| XAR | 1753 | 8867–8886 | 3999–4018 |

All positions are zero-based. The five DUPQ calls select a vector
length. The twenty XAR calls select a width and a vector length.

## Scope of the proof

[`NiuePay.RemainingAll.reached`](RemainingAll.lean) composes the
[extension result](effect-extension.md) on the 95 ordinary calls
with the computed operand proofs for these 25 calls. The result
applies to a generated decoder reaching any bound site among the 120
calls. It recovers the same Sail call, common argument vector and
the body's operand-domain condition. The theorem requires neither
an extra size hypothesis nor a restriction to representative opcodes.
The projected transfer and pending-flag result retain the parent
proof's decoder entry, enable, stack pointer, primitive, exception
transfer and runtime assumptions. The projection still covers X, Z,
P and NZCV.

[RemainingSupport.lean](RemainingSupport.lean) checks that every guard
and value in the three local-write histories depends only on the
indicated fields. Equal field values preserve the winning write,
its index and the observed argument. For the segment calculation the
representative keeps bits 20–16. For rotation it keeps bits 23–22 and
20–16. Both equivalences hold for arbitrary frames, including unrelated
input bits and helper replies.

[RemainingComputed.lean](RemainingComputed.lean) proves a valid
segment index for traces `t7` and `t8`. For XAR it reduces the actual
scalar `shape21` with the active `esize` write from `t3`. It proves
the displacement is positive over all 128 representative keys, even
on the default expression before restricting to reached calls.
[RemainingSpecial.lean](RemainingSpecial.lean) checks the concrete
program at every listed index and proves the ordered correspondence
with the computed sites. These proofs use the actual invocation
function and transfer through the site evaluator.

[RemainingLegal.lean](RemainingLegal.lean) uses the second potential
exception in each decoder to rule out the reserved encodings. DUPQ
requires the low four bits of the five-bit key to be nonzero. XAR
requires its seven-bit key to be at least 8. The rotation equals
twice the selected width minus the key and lies between 1 and that
width inclusive. [RemainingLengths.lean](RemainingLengths.lean)
checks the program literals against the selected arms. It proves
that argument zero is the current vector length for both instructions
and argument two is the selected width for XAR.

## Replay

Use the checked [extension packet](effect-extension.md#replay) and
a new output directory. Run from the repository root with Lean 4.30.0.

```sh
ulimit -S -s 65520
d=formal/native/reconciliation
python3.12 -OBS "$d/operand_proofs.py" --run-selectors --extension "$extensiondir" \
  --lean-bin "$leanbin" --jobs 2 --out "$selectorsdir"
```

For archive checking omit `--lean-bin` and `--jobs` and use
`--archive "$selectorsdir"` in place of `--out`. The packet includes
104 modules and 759 audited declarations, of which six modules and
34 declarations are new. Archive checking authenticates the parent,
reconstructs the site list and proof inputs, tests three changes to
the ordered bindings and checks every recorded file. Fresh checking
runs Lean and `leanchecker` and tests eight false claims about the
selected fields, rotations and permitted reads. Native observations
remain those of the parent vector packet.

# AdvSIMD immediate expansion in the decoder

[The qualification](operand_proofs.py) covers the 27 early
`AdvSIMDExpandImm` events in [the inner path inventory](inner-paths.md).
It handles the result and control transfer of this helper at the
existing coordinates. These are 22 A32 or Thumb calls and five A64
calls. The next execution routine's effects remain separate.

## Statement

[InnerExpand.lean](InnerExpand.lean) evaluates each decoder-local
request from the instruction word. Its `arguments` theorem relates the
three expressions to bounded fields and bit-vector concatenation on
both sides, including the widening conversion in `ExecutionWrites.append`.
`actual` checks the one-bit op, four-bit mode and eight-bit immediate
against the input of the qualified [expansion table](execution-helpers.md)
for every word. The immediate bits remain symbolic.

`result` classifies every response for the 32 combinations of op and
mode and every input byte. The key is `16 * op + cmode`.

| Key and state at the helper | Response |
|---|---|
| 0 through 30 | A 64-bit word |
| 31 with PSTATE.nRW set | ReservedEncoding |
| 31 with PSTATE.nRW clear and an AA64EL feature set | A 64-bit word |
| 31 with PSTATE.nRW clear and no AA64EL feature | Failed UsingAArch32 assertion |

The distinction matters because the architecture check only runs at
key 31. The two failures retain the source location, stop the early
path and leave the projected state unchanged. The reserved case
discards the C dummy return. Failed assertions are modeled at their
failure point under the path audit's assertion convention. A
malformed request has a distinct rejection result. The successful
branch keeps the 64-bit value as a decoder local. `continuing` proves
that the register projection and compatibility flag are unchanged.

The generated `ExpandRows.lean` proves that the 27 rows in order
are exactly the expansion subset of the 88 requests. For each such
row, `NiuePay.InnerExpand.at_all` instantiates both handlers with the
associated result. `at_arm` connects the 22 Thumb and A32
expansions to their original helper positions and rules. For A64,
`vector_identity` connects the eight single-bit fields with
`OperandEntry.imm`. For all five [guarded tickets](inner-guarded.md),
`available` supplies `OperandSites.atCall` from a successful early
path and the common word, discharging that earlier SIMD response
condition. `agrees` composes the replacement handler with an agreement
contract for other names, excluding the separately installed MOPS
check.

## Evidence and limits

[The binding reader](expand_requests/src/main.mkt) reads the raw Sail argument
expressions and C shift-and-OR temporaries, validates the corresponding
field positions at dispatch and follows the pending check to the
exceptional return. It compares each reconstruction with the committed
request expressions and event ordinals. The seven distinct triples of
field expressions are in `shapes.json`. `expansions.json` gives the
decoder, event, request index and shape together with the matching
operand position or A64 guard ticket. Indices start at zero.

The proof uses the existing checked helper tables and the pinned
feature ordering. PSTATE.nRW and the four AA64EL bits come from
`OperandMachine.Registers` at the helper. They must represent the
machine observations at that point. The statement is conditional on a
corresponding request being made. Earlier errors, condition tests or
dispatch restrictions can exclude a row or input. The raw readers,
table extraction, instruction binding, runtime primitives and matching
architectural inputs remain trusted. No extra direct native tests are
counted here. The original native helper packet covers the expansion
function.

## Reproduction

Use `kamotsu` and `makotoc` built from this checkout on PATH. See the
[decoder regression commands](README.md#decoder-and-operand-regressions) for generated inputs.

Use the common variables for [the inner path replay](inner-paths.md).
Set `guarded` and `requests` to the corresponding extracted directories
and `out` to a new directory.

```sh
ulimit -S -s 65520
python3.12 -OBS "$d/operand_proofs.py" --run-expand --packet "$packet" --arm "$arm" \
    --root "$root" --operands "$operands" --paths "$paths" \
    --guarded "$guarded" --requests "$requests" --lean-bin "$leanbin" --out "$out"
python3.12 -OBS "$d/operand_proofs.py" --run-expand --packet "$packet" --arm "$arm" \
    --root "$root" --operands "$operands" --paths "$paths" \
    --guarded "$guarded" --requests "$requests" --archive "$out"
```

Fresh replay runs Lean 4.30.0 and `leanchecker` on 46 modules and
audits 394 declarations, including 24 new ones. Both modes reject
81 edited inputs, covering source argument order, C mode selection
and the pending test at every call. Archive replay authenticates
the earlier logs and recomputes the complete evidence inventory.

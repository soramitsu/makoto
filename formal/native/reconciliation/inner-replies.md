# Supplying every consumed operand reply

The [helper proof](inner-builtin.md) identifies 339 sites that still
need a defined reply for a write. The [native reply reader](site_tables/README.md)
reconstructs those sites from 249 decoders, 87 programs and 60
reply-bearing histories. The resulting packet covers every site in
that set, including the three IT checks and ten register-extension
lookups that occur alongside the writes.

## Where the replies come from

[InnerReplies.lean](InnerReplies.lean) proves availability in the
actual operand-machine environment. The generated
`InnerReplyRequests.lean` checks all 40 distinct request expressions
in the write inventory. It proves the required argument bounds,
key, arity and response for each one. The recursive predicate
`allows` uses structural equality of expressions. It checks nested
requests as well as the outer one. The theorem `active` derives
`DefinedReplies.supported` for an entire history, including both
alternatives, all active tests and the result width. Therefore the
fallback value used to make evaluation total cannot affect an
observed result.

| Family | Sites | Source of the availability proof |
|---|---:|---|
| Overlap constraints | 105 | Each of the five static keys resolves in the fixed constraint bank. |
| Rounding | 93 | The two-bit encoding and bits 23 and 22 of the shared FP state index four rows. |
| Shift tuples | 55 | The two-bit tag and five-bit immediate index 128 pairs. Three sites also require IT support. |
| Floating constants | 40 | The earlier size rejection excludes width eight. The sign and width then select an entry among 18 constants. |
| Bit masks | 27 | A normal pair from the exact five arguments supplies the requested fields. |
| Carry tuples | 17 | The carry read and A32 or T32 pair circuit produce nonnegative replies. |
| VFP immediates | 2 | The input byte and one of three widths index 768 values. |

The overlap result retains the [direction of refinement](execution-replies.md).
The generated `Constraint_NONE` witness resolves the request. Other
Sail choices may behave differently. In particular, an earlier
assertion can reject this witness before execution. A successful
lookup does not prove that the path reaches the call.

## Exact per-site requirements

[InnerReplyCells.lean](InnerReplyCells.lean) combines the reply
proof with active writes, local reads, scalar gates and the
register-extension helper. Generated `InnerReplyRows.lean` groups
the 339 tickets by operand program and checks the entire list
against `OperandCorpus.programs`. `NiuePay.InnerReplies.enough`
derives `OperandSites.atCall` from the ticket's requirements.
`NiuePay.InnerReplies.from_path` supplies the floating width
condition from the same opcode and successful early events.

* **269 sites** have mode `direct` and need no further operand
  availability premise in the shared register model.
* **40 sites** have mode `width`. The second error predicate,
  `e13`, rejects zero in bits 23 through 22. The remaining
  encodings give widths 16, 32 and 64 for `8 << size`.
* **3 sites** have mode `it` and require AArch32 or architectural
  support as represented in the operand registers.
* **27 sites** require `InnerMasks.Normal` on the opcode. There are
  20 `sliced` sites using the 13-bit packed field, four `logical`
  sites using the immediate flag, and three `bitfield` sites with
  that flag clear. [InnerMasks.lean](InnerMasks.lean) states the
  condition as an actual returned pair and proves that each field
  then resolves. The packet reads the early `DecodeBitMasks` event.
  Connecting that event's successful helper return to the pair
  condition requires the helper semantics. Undefined and assertion
  outcomes are excluded from the normal-return premise.

## Complete ordered partition

The binding reader verifies every occurrence exactly once against
the decoder, local ordinal and program of the ordered site table.
`partition.json` uses the global site as its zero-based list index.
Each row gives decoder, local ordinal, operand program, packet,
row number in the corresponding packet's JSON table, and mode.
The row number indexes `available.json` in the plain packet,
`guards.json` in the guarded packet, and `covered.json` in the
builtin or reply packet. The reply rows add the global ordinal,
gate, path index, history numbers and distinct reply names.

| Availability proof | Sites | Direct | Additional conditions |
|---|---:|---:|---:|
| [Plain](inner-join.md) | 10,495 | 10,495 | 0 |
| [Guarded](inner-guarded.md) | 71 | 0 | 71 |
| [Builtin](inner-builtin.md) | 330 | 299 | 31 |
| Reply | 339 | 269 | 70 |
| Total | 11,235 | 11,063 | 172 |

Of the 172, the successful early path and passed gate supply the
opcode conditions at 104 sites. These comprise 33 `immh`, two
`imm3H`, ten `sve`, one `fp`, ten `no15`, eight `vmov` and 40 width
checks. The other 68 involve 24 IT architecture checks, 12
lowest-set-bit primitive conditions, five SIMD helper contracts and
27 mask pair conditions. This classification concerns availability
of the argument vector once a call has been selected. It assumes
the parent register, primitive and choice interpretations. The
four Lean proofs operate on the normalized programs. The extraction
from raw code and the cross-packet partition are checked in Python.

## Reproduction

Use the [join replay variables](inner-join.md), the `plain`,
`guarded`, `paths` and `builtin` outputs and a new directory `replies`.

```sh
ulimit -S -s 65520
python3.12 -OBS operand_proofs.py --run-availability --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --paths "$paths" \
  --plain "$plain" --guarded "$guarded" --builtin "$builtin" \
  --out "$replies" --lean-bin "$leanbin"
python3.12 -OBS operand_proofs.py --run-availability --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --paths "$paths" \
  --plain "$plain" --guarded "$guarded" --builtin "$builtin" \
  --archive "$replies"
```

The fresh run checks 48 modules and 426 declarations, including
parents. Five false propositions test the width bound, a missing
reply, two incorrect mask projections and an incompatible constant
request. Archive mode checks the regenerated files, pinned hashes
and logs without invoking Lean. The expected SHA-256 of `report.json`
is `7bedb67d12c6ba9cbf5c852c7118d02a010b30760241897bfcb85ffbfd7c3b7d`.

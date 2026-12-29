# Operand availability for calls with helper formulas

The [guarded proof](inner-guarded.md) left 669 sites. Of these,
330 require helper formulas and have no write reply requests.
[InnerBuiltin.lean](InnerBuiltin.lean) proves the helper results
are normal for the static cases and gives the opcode conditions
for the others. [InnerBuiltinCells.lean](InnerBuiltinCells.lean)
combines this proof with every other formula and local history of
the operand program. The full table has 4,817 programs. This
extension uses 173 of them, including one used both with and
without an outer condition.

| Mode | Sites | Evidence for `OperandSites.atCall` |
|---|---:|---|
| `direct` | 299 | All register states. Includes 22 immediate expansions and four SIMD rules whose operation bit is explicitly zero. |
| `sve` | 10 | The second error excludes zero in bits 23 through 22. |
| `fp` | 1 | The first error excludes encoding two in bits 23 through 22. |
| `no15` | 10 | With the outer condition passed, the first error excludes 15 in bits 11 through 8. |
| `vmov` | 8 | With the outer condition passed, the second error excludes 15 in bits 11 through 8 when bit 5 is set. |
| `it` | 2 | AArch32 or architectural support according to the register state. |

The helper proof checks both 32-entry immediate tables, all
four feature and architecture combinations for the first 31 SIMD
indices, and all permitted floating-point cases. The SIMD proof
bounds the operation and mode separately and shows that index 31
is unreachable. The parent `ExecutionHelpers.complete` theorem
excludes a missing result for a valid rule. The additional proof
excludes reserved entries, invalid widths and helper assertions.
The result retains the parent [choice interpretation](execution-helpers.md)
for unspecified values. Agreement under the emitted choice does
not establish equality for arbitrary source choices.

[The path proof](InnerBuiltinPaths.lean) reads the actual first
or second rejecting action from the path packet. The generated
`Ticket` values retain the decoder, local and global ordinal, gate,
mode and path. `NiuePay.InnerBuiltin.certified` checks the profile
of every ticket against its corresponding program. `enough` uses
the static table and the corresponding mode fact. `from_path`
derives that fact from successful early events with a shared
opcode and the stated flag or architecture premise. The reader
binds the tickets to the ordered call labels outside Lean.

Together the availability packets cover 10,794 sites without a
per-input premise on operand availability and 102 more under the
stated path or machine conditions. The selector and earlier events
still determine whether an execution call occurs.

## Exact residual split

`remaining.json` retains **339 sites** in **249 decoders** and
**87 programs**. There are **60 distinct write histories** containing
a reply request. The rows below partition sites by their set of
reply names. A conditional occurrence in either alternative counts
once for the site. A name's presence does not mean every opcode
issues that request.

| Family | Sites | Decoders | Programs | Disjoint groups of sites |
|---|---:|---:|---:|---|
| Overlap constraints | 105 | 105 | 22 | 66 with both writeback tags, 11 with both and pair-load overlap, 16 with base, data and pair-load overlap, 10 with pair-load alone, 1 each with just load or store writeback |
| Rounding | 93 | 51 | 12 | 77 with FPCR and explicit rounding, 12 with FPCR alone, 4 with FPSCR |
| Shift tuple | 55 | 55 | 19 | 52 use both fields, 3 use only the second |
| Floating constants | 40 | 8 | 15 | 20 use one alone, 15 half and one, 5 half and two |
| Bit masks | 27 | 11 | 12 | 24 use the first field, 3 both fields |
| Carry tuple | 17 | 17 | 6 | 8 A32, 9 T32 |
| VFP immediate | 2 | 2 | 1 | Both have byte expansions in their write histories |
| Total | 339 | 249 | 87 | |

To reproduce the grouping, take the program index in each residual
row and read `closure/programs.json` from the operand packet. Each
`w` atom names a write history directly. For each local name, take
the last field of the corresponding `closure/locations.json` entry.
Use these indices in `writes/traces.json` and collect the distinct
second elements of subexpressions beginning with `reply`. Count by
site and use the first and fourth columns for the distinct decoder
and program counts.

The outstanding work divides as follows.

* The 167 shift, carry, rounding and VFP sites need table bounds,
  argument shape and `DefinedReplies.supported` proofs under the
  existing register model. [Carry](execution-carry.md) uses the
  condition flags. The rounding projection uses FPCR bits 23 and 22.
  Relating those inputs to an actual machine remains a state
  interpretation assumption. Three shift sites also need the IT
  architecture check.
* All 40 constant sites have the `e5` then `e13` rejecting actions.
  The nonzero size argument already used by `sve` would establish
  that `8 << size` is 16, 32 or 64. Connecting that fact to the
  active reply requests is still open.
* All 27 mask sites have an early `DecodeBitMasks` helper event.
  The next proof must connect its successful return to the pair
  case of `ExecutionReplies.masks` on the actual arguments. Undefined
  and failed-width paths cannot supply a reply.
* The 105 overlap sites use five constrained-unpredictable tags.
  Lookup in the fixed response bank is a finite calculation. The
  [reply proof](execution-replies.md) identifies `Constraint_NONE`
  as the emitted choice. This is one permitted Sail choice. A
  relation to execution must retain this refinement direction and
  any caller assertion failures. Ten overlap sites also need the
  `rule21` register-extension lookup.

Thus 326 sites list only a reply requirement, ten add an ordinary
helper and three add IT support. None of these 339 sites is counted
as discharged by this packet.

## Replay

Use the [join replay variables](inner-join.md) together with the
qualified `paths` and `guarded` outputs. The [reader](site_tables/README.md)
checks the code pages, rule order, call labels, gates and program
indices. `covered.json` lists decoder, local ordinal, global ordinal,
program, mode, flag, path index and the optional `no15` predicate.
Set `builtin` to a new directory.

```sh
ulimit -S -s 65520
python3.12 -OBS operand_proofs.py --run-builtin --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --guarded "$guarded" \
  --paths "$paths" --out "$builtin" --lean-bin "$leanbin"
python3.12 -OBS operand_proofs.py --run-builtin --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --guarded "$guarded" \
  --paths "$paths" --archive "$builtin"
```

The fresh run checks 43 modules and 361 declarations including
parents and rejects four false helper classifications. Archive
verification compares all files, including regenerated rows and
pinned logs, without invoking Lean. The SHA-256 of `report.json` is
`93bb6c9079bb8803165cabfc29c985032966abd854acd58b0f4dd08408487e98`.

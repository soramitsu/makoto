# Supplying immediate, IT and SIMD operand conditions

[The classifier](inner-join.md) proves operand availability from the
program and its gate at 10,495 call sites. Among the 740 outstanding
sites, 71 in 64 decoders have one of the five checks below as their
only remaining requirement. These 71 sites use 34 operand programs.

[InnerGuarded.lean](InnerGuarded.lean) starts with a successful
execution of `InnerPaths.source` on the early events. The machine and
the operand registers must agree on the opcode. Each generated
`Ticket` contains the actual path code and site, with a proof of
its initial actions and a proof about every formula and local
history in that program.

| Condition | Sites | What supplies the condition |
|---|---:|---|
| `immh` | 33 | The first action would have raised an error for zero in bits 22 through 19. |
| `imm3H` | 2 | With the condition flag set, zero in bits 21 through 19 would have raised an error. |
| `imm5` | 12 | The first error excludes a lowest set bit above position three. The primitive must return the first set bit in the five-bit input or five if absent. |
| IT | 19 | The register state must indicate AArch32 or the corresponding architectural support. |
| SIMD | 5 | The second event is an unconditional `AdvSIMDExpandImm` call. A successful response must supply the corresponding 64-bit operand expansion. |

The five-bit proof uses `Scalar.low_all` to convert the scan result
into the nonzero low nibble required by the scalar shape. For SIMD,
an exceptional helper return prevents the required successful early
path. `Environment` spells out the mode-specific primitive and
architecture assumptions. The conditional theorem requires the
response contract on successful helper returns. It does not establish
the behavior of every helper implementation.

`NiuePay.InnerGuarded.available` constructs `OperandSites.atCall`,
and `invoke` uses a passed gate to obtain the common argument vector.
The proof applies to the particular site when selected. It does not
say every early path selects that site or that its later checks pass.
In total **10,566 sites** have availability results under the
respective conditions. The residual **669** comprise 328 requiring
helper results, 326 requiring write replies, 10 requiring both, 3
requiring IT support plus replies and 2 requiring IT support plus
helper results.

## Replay

[The reader](site_tables/README.md) opens the pinned join, availability
and path packets, rechecks model identities, and reconstructs the
3,909 event rows to check the order of the code pages. It checks
site addresses, gates, the first rejecting action and SIMD helper
location. `guards.json` records decoder, local and global ordinal,
program, mode, outer gate, and path index. `remaining.json` keeps
the uncovered sites with all applicable checks. The correspondence
of the generated tickets to raw model locations depends on these
Python bindings.

Use the [join replay variables](inner-join.md), the qualified
early-event output `paths` and a new output directory `guarded`.

```sh
ulimit -S -s 65520
python3.12 -OBS operand_proofs.py --run-guarded --packet "$packet" --arm "$arm" \
  --root "$root" --join "$join" --plain "$plain" --paths "$paths" \
  --out "$guarded" --lean-bin "$leanbin"
python3.12 -OBS operand_proofs.py --run-guarded --packet "$packet" --arm "$arm" \
  --root "$root" --join "$join" --plain "$plain" --paths "$paths" \
  --archive "$guarded"
```

The fresh run checks 39 Lean modules and 341 declarations including
the parents. It rejects three false scalar classifications. Archive
mode rechecks the tables and proof logs without rerunning Lean.
The expected SHA-256 of `report.json` is
`079db51db68fb6fcda094443e6b8d717f0263f4176ae9692374d2e54533860e5`.

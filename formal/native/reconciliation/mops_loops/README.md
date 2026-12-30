# MOPS loop projections

Run the portable comparison from the repository root with jq, shasum
and Kamotsu built from this checkout.

```sh
sh formal/native/reconciliation/mops_loops/test.sh
```

An optional first argument selects a frozen executable. The four inputs
retain the operand reads, nested loops, conditional writeback and all
associated expressions. Short symbolic names stand for the initial
carry values and flags. The full [integrated proof](../integrated_proof.md)
also checks source identity, reply scope and the setup equations.

## Commands

* `rows INDEX PROGRAM` checks the normalized operands and both loop
  headers, verifies the conditional exits and separates the signed and
  unsigned options. The operation indices are 0 for CPY, 1 for CPYF,
  2 for SET and 3 for SETG. CPY has two traversal directions for each
  option. Every row records the live guard, checked actions, requests,
  register saves and next cursor. The evaluator substitutes carry slots
  and choice replies while retaining the actual arithmetic from the
  projection. Its recursion budget is 256 levels.
* `controls INDEX PROGRAM` reprojects changed copies of each program.
  `std::json_pool::replace_path` rebuilds only the ancestors of one
  changed occurrence. This keeps unrelated uses of an identical
  subexpression intact. The command fails if any changed input passes.
* `lean STEPS IntegratedRows.lean.in` renders the ten definitions in
  table order and binds the option and direction dispatch to their
  actual positions. The template keeps the independent cursor model
  and the proof of `projection`. Each input file is limited to 1 MiB.

The [host](../integrated_proof.py) independently reads the Sail and C
bodies, checks the earlier size-choice and memory-width conditions,
and compares each projected arm across the two languages.

## Comparison with the previous reader

The local C projection replaces the four OptionA helper calls with
reads of inlined globals. Both hosts reject those raw inputs in the
dataflow reader. For the comparison, a disposable copy restored the
four helper calls and used a vocabulary reconstructed for these
handlers. The independent Sail and C projections then agreed on the
65,626 bytes of normalized programs. Both passed the reply-scope checks.
The hosts rejected a change to the expected terms.

The old and new readers produced identical 6,899-byte step tables,
4,542-byte reports for 56 rejected changes, and a 6,104-byte Lean module.
The short fixture programs yield those same bytes. A separate comparison
covered 45 accepted inputs and 334 refusals, including changed expressions,
reordered rows, bad operands and both copies of all 56 changes.

Lean 4.30.0 and leanchecker accepted `IntegratedRows` and ten imported
modules, covering 73 audited declarations. Lean rejected 12 false claims
and a generated module with the signed SET remaining-count update
changed from addition to subtraction. Replaying the full 26-module
packet still requires the pinned inputs listed in the
[reproduction instructions](../integrated_proof.md#reproduce).

A frozen native release closed 3,918 obligations. Independent verification
passed and the locked rebuild reproduced the executable, Ofuda and evidence.
All 806 native tests and examples agreed with the interpreter.

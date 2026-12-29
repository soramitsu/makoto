# Scalar calls with suspended array loans

The [combined theorem](LoanMachineNonempty.lean) applies to every decoding
of one 17,510-byte production Core, every integer from 0 through 255 and
every value of its `[Pair; 2]` argument. The initial array can contain
arbitrary bytes in all four rows. The two extra procedures are private.
Their program has an empty entry point.

The theorem gives a projected execution of `count(n, p)` with result `n`
and a unique array result for every permitted order of writeback. It
requires the two existing projections to match the decoded procedures.
The [call operations](LoanMachineProjected.lean) read the borrowed graph
and all three call plans from that same program. For each positive input
a scalar return with argument `n` and value `n - 1` occurs within the first
16 transitions. The assertion of totality has no such bound. The final
dispatch runs even on input zero.

The exact array result keeps element zero unchanged. In element one both
rows receive the original right flag of element zero in byte zero and
both flags become 9. Byte two in the left row and byte one in the right
row become 8. All other bytes are preserved.

## Why writeback is safe

* [Stack balance](LoanMachineStack.lean) follows the actual scalar
  `Machine.step`, including branch, loop-head and restore instructions.
  Each outstanding argument list and target has a matching stack record.
* [Input checks](LoanMachineStage.lean) enforce separation, types, modes,
  liveness and preservation of outer parameters at each reborrow. The
  compatibility condition covers every admitted scalar push and every
  eligible borrower input. It makes no assumption about replies, forecasts,
  termination budgets or successful restoration.
* [Memory](LoanMachineMemory.lean) records suspended frames using
  `Mixed.prepare`. On return it runs `Sequence.simulate` on the current
  frame, which can contain earlier nested writes. The [step theorem](LoanMachineEffect.lean)
  obtains an actual terminating S1 execution, typed result, shared-frame
  agreement, shape preservation, readback and `Mixed.finish` in every
  permutation. The paused caller cannot execute inside the call.
* [Totality](LoanMachineTotal.lean) covers every raw paired prefix,
  including those under different choices at different steps. It rules out
  premature failure, unmatched restores, alternative final results and
  unbounded runs. The [converse](LoanMachineSchedule.lean) realizes each
  scalar prefix under every permitted schedule with the same scalar state.
  One transition counts a scalar step. A pop can also run a complete
  terminating borrowed procedure.
* The general proof assumes scalar `FullTrace.Complete`, borrowed
  `Sequence.Entire`, an initialized root and `Compatible` routing. The
  [closed instances](LoanMachineRelease.lean) discharge these for Count
  with each of the six indexed ownership releases and arbitrary rows.
  They cover the actual nonempty scalar entry and every admitted private
  count input. Those instances compose two releases.
* [Single-program recognition](LoanMachineCore.lean) checks the merged
  borrower procedures as the exact Index1 graph. For procedures 9 and
  10 the recognizer factors out one exclusive parameter and two dispatch
  calls in designated positions. It rejects scalar access to the removed
  slot. It undoes slot, call and site renumbering, drops spans and local
  origins, and compares the entire remaining scalar procedures with
  Count procedures 5 and 6, including types, contract expressions,
  loop guards, invariants, decreases and assignments. The three mixed
  call plans are also decoded separately by `Mixed.atCall`.
* [Site execution](LoanMachineSite.lean) stages the live scalar in local
  2 and the array in local 1. Its normalized frame clears call destination 5.
  The original step body performs a borrowed dispatch before subtraction.
  [Every reached return](LoanMachineCombined.lean) agrees with this
  order, including the value in local 5 and the updated array. The caller's
  other physical slots are arbitrary and unchanged. [The final dispatch](LoanMachineRows.lean)
  uses the restored array, with a proved invariant covering any number
  of nested writes.
* [Overwrite](LoanMachineOverwrite.lean) keeps the old byte in slot 5
  between iterations. The proof stages on that physical frame by omitting
  the destination vacancy test, then writes the original destination
  after restoring the borrowed slot. It proves agreement with clearing
  only slot 5 before staging. `copyResult` copies 5 to 2 without consuming
  5. This is specific to a dead scalar temporary that does not supply a
  call operand or index.
* [Suspension](LoanMachineSuspend.lean) sets slot 1 to empty while an
  exclusive whole-array loan is active. Its `steps` and `exits` theorems
  show equality with retaining the inaccessible caller snapshot, as full
  option-valued returned frames. This equality covers the three outer
  whole-array calls. The nested field and slice calls use the existing
  checked sequence semantics.

## Scope

This is a semantics for a checked projection. It depends on the audited
Core decoder, the scalar and ownership interpreters and the stated rules
for splitting the mixed formal and mapping scalar temporaries at each
site. It does not prove those rules equivalent to a general Rust Core
interpreter or native instructions. The general composition supports arbitrary
control flow accepted by the scalar theorem, while each borrowed body must
belong to the ranked, straight-line sequence fragment. The merged program
recognizer is specialized to these two scalar procedures and the indexed
borrower graph. Array contents do not choose scalar branches in this
projection. General S1 soundness remains open.

The proof uses Count's eight checked scalar receipts and the six ownership
releases, with sixteen checked obligations each. The [Makoto driver](../../../native/s1_joint/README.md) binds
the merged Ofuda and all 24 of its evidence files to the reported bytes.
This driver does not derive the combined execution from those 24 certificates.
The source compiler, native release verification and the connection from
the merged arithmetic statements to their projections have separate checks.

## Reproduction

Run from the repository root with a checkout-built Kamotsu, Bash and jq.
Put Lean and `leanchecker` 4.30.0 on `PATH` for a fresh replay. Let `packet` be the extracted
`qualification-sail-20261221` directory. Set `combined` to the merged
production release directory including `core.json`, `arith.ofuda`,
`arith.evidence`, both source files, the manifest, lockfile, inventory,
definitions and hosts. Set `report` to the recorded `loan-machine.json`.
The first command rebuilds and compares the proof sources and release
inputs offline. The second checks the entire dependency graph from scratch
in a fresh directory.

```sh
s1=formal/lean/audit/S1
work=$(mktemp -d)
if [ "$(uname)" = Darwin ]; then ulimit -S -s 32768; fi
bash "$s1/loan_machine.sh" --bundle "$packet/s1" --combined "$combined" \
  --check-report "$report" --mutations --emit "$work/sources"
bash "$s1/loan_machine.sh" --bundle "$packet/s1" --combined "$combined" \
  --report "$work/loan-machine.json" --jobs 2 --dependency-report "$work/parents.json"
```

The generated `LoanMachineSource.lean` contains the complete Core bytes
and JSON witness. Lean checks both the canonical encoding and decoding,
including uniqueness for other successful projections. The optional
`--emit` directory records the entire Lean source closure without compiled
objects. A faster replay can pass `--checked-dependencies DIR` once per
already checked object directory, omitting `--dependency-report`. It
verifies matching source for each imported module and trusts those
previously checked objects. The three original roots are the mixed
`shared` and `Count` directories and the ownership certificate-link tree.

## Measurements

The new proofs import a closure of 401 parent modules. The recorded run
rebuilds 21 additional proof modules against previously checked, source-matched
parent objects. Lean and `leanchecker` checked every new proof module.
The audit covered 228 theorem declarations and permits only propositional
extensionality, quotient soundness and classical choice. The executable exercise is separate from the proof.

* Three schedules run the original scalar entry, each with 4,785
  transitions, 266 paired returns and a maximum of two outstanding
  borrower frames. Every return checks both elements of the array.
* The merged call operation is exercised on all 255 positive bytes.
  Private inputs 0, 1, 2, 9 and 255 exercise the original loop and its final
  dispatch, comparing the physical call against each projected return.
  Input two explicitly checks the retained 1 in slot 5 at the second call.
  Every repeated call checks the prior byte and confirms that an unmodified
  vacancy check on the live destination would fail.
* Six kernel refusals cover scalar/loan slot confusion, changed argument
  modes and retargeting. Ten VM refusals cover underflow, mismatched call
  keys and procedures, an out-of-bounds index, a write through a shared loan,
  duplicate formals, a missing input, zero and 256 as decrement inputs.
* The optional mutation test rejected changed Core and Ofuda bytes, all
  24 altered evidence files and an extra evidence file. It verified the
  restored release in a disposable directory.

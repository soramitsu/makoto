# Deriving the two byte-decrement obligations

The [step reader](LoanStepReader.lean) extends the
[counter receipt reader](LOAN-LOOPS-RECEIPT.md) for one helper family.
It recognizes a private helper with a byte argument and exclusive
access to an array of two pairs. The helper dispatches on the array,
subtracts one and returns the result. The precondition requires a
positive argument. The postcondition specifies subtraction by one.

[The general theorem](LoanStepBytes.lean) `Step.bytes` assumes only a
successful `Step.read label stream`. It obtains a unique projected Core
program and an authenticated table for the supplied Ofuda. On any
projection of those bytes, the following properties hold.

* The executable checks select the fixed argument layout, local and
  record names, field shapes, helper specification, call, subtraction
  and return. The call has site zero. The subsequent two site numbers
  come from Core and must be strictly increasing.
* The last two ledger positions have the expected classes, site IDs,
  exact generated statement text, goal and evidence identities,
  canonical decoded certificates and accepted weights. The certificates
  must use direct, unprepared `makoto-linear/4` evidence without cuts,
  steps or component selectors.
* Both propositions hold, including the quantified array hypotheses.
  For any saved frame, admissible dispatch order, typed array and
  positive byte `x`, invoking the helper returns a byte equal to
  `x - 1`, satisfies its declared contract and writes back the prescribed
  array. [The application](LoanStepSound.lean) instantiates the two
  propositions on the actual input array and its writeback. The
  separate `Step.caller` conclusion also retains the counter result.

## Where the propositions come from

[The printer](LoanStepSyntax.lean) builds the binders, row lengths,
field bounds, call writeback equations, assignment and conclusions
for this fixed syntax. It reads no statements from the inventory.
The Lean elaborator produces the text and parses that same text as a
proposition. `Step.elaborated` proves the resulting types agree with
the two semantic obligations. The kernel checks the issued texts
against the generated constants. The VM also compares the executable
printer's output with those constants. As in the earlier statement
audit, the Lean front end is trusted to parse and elaborate the text.

[The matrix proof](LoanStepArithmetic.lean) constructs both full
overflow branches, with 11 and 12 signed rows. The variables refer to
the byte and three array lengths. A violating input would satisfy one
branch at the assignment `[x, 2, 2, 2]`. Successful weight checks refute
each branch via the audited kernel model. The proof quantifies over
admitted weights and uses every matrix position in order.

The return goal repeats the temporary's assignment equation. The
reader checks the normalized single contradiction row and its weight.
The proposition follows directly from that equation among its original
premises. The proof uses no inference of an arbitrary source proposition
from the constant contradiction.

## Measurements and limits

[The two applications](LoanStep.lean) use actual positions 26 and 27
of the nested release and 28 and 29 of the grouped release. All 24
signed rows match each production observation in order. The concrete
proofs evaluate the weight checks from the original evidence stream.
The VM parses the original streams separately.

The [VM controls](LoanStepVM.lean) changed whitespace, renamed a binder
and changed the subtraction constant in each statement. They also
replaced each canonical certificate's weights with zeros and exchanged
the two certificates. The row checks rejected all ten edits per
release. Each zeroed certificate had to decode before its weight check
failed. The helper recognizer rejected three decoded Core edits per
release, namely a moved dispatch, a renamed input and a different
subtraction constant. The first two still passed loop verification.

The incremental run used 669 earlier checked objects with matching
sources. Lean and `leanchecker` 4.30.0 checked eight new modules and
the declaration audit covered 79 theorems. The dependency walk
required 33 declarations and excluded 27 for the general theorem.
It required 43 and excluded 15 for the concrete releases. Both walks
exclude the earlier arithmetic proofs of these rows, their earlier
weight runs, the recorded inventories' proofs and `Infer.generate`.

This is one specialized formula and matrix generator. It does not
establish a general refinement of Rust goal generation, the Rust
interpreter or the native binary. Other counter positions still need
their own source-to-proposition proofs across the family. The official
assurance stage stays S0.

## Reproduction

Use Python 3.12 and Kamotsu from this checkout, with `prior` the extracted
Sail qualification, `s` the dispatch qualification's `s1` directory,
`evidence` the base containing the four reports and `work` an existing
scratch directory. The offline check regenerates all inputs and
checks the pinned report without Lean execution.

```sh
x=formal/lean/audit/S1
run_step_check() {
  python3.12 -OBS "$x/loan_loops_receipt.py" --stage step \
    --bundle "$prior/s1" --dispatch "$s" \
    --loops "$evidence/recognized-loops" --release "$evidence/recognized-release" \
    --combined "$evidence/recognized-combined" "$@"
}
run_step_check --archive "$evidence/recognized-step"
```

Use Lean and `leanchecker` 4.30.0 on `PATH` for a source replay.
The measured macOS run used a 65,520 KiB shell stack limit.

```sh
run_step_check --work "$work/step" --jobs 2
cmp "$work/step/report.json" "$evidence/recognized-step/report.json"
```

For incremental replay add `--checked "$work/combined"` to the first
command of the last block. It trusts the checked parent objects after
matching each regenerated parent source.

# Suspended slots inside the borrower graph

This proof extends [the outer stack](LOAN-VACANCY.md) to every nested
call made within a borrower. The namespace is
`Makoto.S1.Loans.Nested.Borrow.Joint.Inner`.

## What the proof covers

* [The interpreter](LoanInner.lean) stages each call using `Mixed.prepare`.
  It erases direct exclusive whole roots and keeps enclosing objects
  for fields and slices. Only that held frame and the child reply enter
  `Mixed.finish`. The next local instruction uses the resumed frame.
  The trace records calls in preorder. A failure anywhere yields no
  successful result.
* [Agreement](LoanInnerProof.lean) requires the generated conditions
  `Sequence.Covers`, a declared target and initialized arguments. At
  every depth, `projected` gives equality with the original interpreter,
  including failure. Any two permitted functions for ordering writeback
  produce identical results and events. At a depth greater than the
  target's rank, `success` proves execution and `ValidEvent` for every
  call. Each event has a checked plan, a strictly decreasing rank, a
  typed callee entry and final state, initialized loan formals, vacant
  direct and moved slots, and the same restored frame for **every**
  permutation of replies.
* [The coupled machine](LoanInnerMachine.lean) runs this interpreter on
  return from a scalar call. Given `Joint.Total` and `Sequence.Covers`,
  `agrees_at` relates every executed prefix to the earlier stack model
  under all permitted schedules. `complete` gives the same terminal
  state, the same trace and failure beyond the exact terminal step.
* [The counter](LoanInnerChecked.lean) instantiates the theorem for
  every byte and four arbitrary rows. `count` uses the combined
  certificate proofs for both borrowing and scalar execution. Every
  prefix has exactly the event pattern predicted independently by the
  scalar stepper. Positive inputs reach a real return with argument
  `n` and result `n - 1` before step 16. The audit walks dependencies
  from `count` to both sets of combined evidence, including the eight
  decoded scalar files. It rejects reliance on the earlier standalone
  scalar witnesses and earlier aggregate results.
* [Each return](LoanInnerDispatch.lean) has the following calls. The
  [slot calculation](LoanInnerRows.lean) proves each held root, actual
  loan argument, reply and restored root over arbitrary rows. In
  particular, the second writer sees both the first reply and the
  intervening relay edits, including the byte from a shared row.

| Caller | Site | Callee | Loans | Suspended root zero |
| --- | --- | --- | --- | --- |
| Dispatch | 2 | Relay | 2 | Enclosing array |
| Relay | 0 | Fan | 1 | Vacant |
| Fan | 3 | Writer | 4 | Enclosing pair |
| Relay | 6 | Fan | 1 | Vacant |
| Fan | 3 | Writer | 4 | Enclosing pair |

The coupled machine uses the scalar control projection. It performs
borrower work at scalar returns. Its entry also runs calls to the
counter. The step and return counts below refer to this projection.
The direct source-ordered loop, including its unconditional exit call,
is checked separately. The proof assumes the existing checked graph
representation, typed start and rank discipline. General source
lowering, unrestricted ownership and equivalence to every Rust
interpreter operation remain open.

## Measured replay

Lean and `leanchecker` verified seven new proof modules against 438
source-matched previously checked parent modules. The audit covered 82
theorem declarations and allows propositional extensionality, quotient
soundness and classical choice. [Ten refusal cases](LoanInnerControls.lean)
cover depths zero through three, missing and ill-shaped inputs, unknown
callee, a bad late index, missing reply and failed child. Depth four
succeeds.

The [entry exercise](LoanInnerExercise.lean) ran ordinary, reversed and
alternating schedules. Each run took 4,785 steps and made 266 outer
returns, 1,330 nested calls and 532 direct nested transfers. Across all
steps it observed 5,832 suspended outer slots, with at most two at once.
It checked the outer keys, active arrays, inner layout and recorded slot
values. It also replayed each inner writeback in reverse order.

## Reproduction

Use Lean and `leanchecker` 4.30.0 on `PATH`, Python 3.12 and Kamotsu
from this checkout. Set `packet` to the extracted
`qualification-sail-20261221` directory and `artifacts` to the directory
containing `combined`, `rebase`, `weights` and `inner`. The first command
checks the pinned report and all regenerated sources offline. The
second checks the entire import closure in a new directory.

```sh
s1=formal/lean/audit/S1
work=$(mktemp -d)
if [ "$(uname)" = Darwin ]; then ulimit -S -s 32768; fi
python3.12 -OB "$s1/loan_counter_rebase.py" --stage inner --bundle "$packet/s1" \
  --combined "$artifacts/combined" --rebase-observed "$artifacts/rebase/observed.json.gz" \
  --observed "$artifacts/weights/observed.json.gz" --check-report "$artifacts/inner/report.json"
python3.12 -OB "$s1/loan_counter_rebase.py" --stage inner --bundle "$packet/s1" \
  --combined "$artifacts/combined" --rebase-observed "$artifacts/rebase/observed.json.gz" \
  --observed "$artifacts/weights/observed.json.gz" --report "$work/report.json"
cmp "$work/report.json" "$artifacts/inner/report.json"
```

For the incremental mode used in the measured run, add
`--checked-dependencies DIR` to the second command for each previously
verified source and object tree covering the [vacancy proof](LOAN-VACANCY.md)
and its imports. That mode checks every parent source and trusts the
matching compiled objects.

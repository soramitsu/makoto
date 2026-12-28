# Which caller slots can change

The namespace `Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint`
checks caller-local effects across the ordinary and
[traced interpreters](LOAN-TRACE.md). It applies at every prefix,
including points inside nested loops and pending continuations.

## Primitive operations and paths

[The write set](LoanFrameCalls.lean) is computed from the actual
operation. `copy`, `zero16`, `positive` and `increment` write only their
destination. Dispatch may write slot 1. Step may write slots 1 and 5.
The proof follows successful argument preparation, suspension, reply
restoration and the declared result destination. It covers every slot
value, including a vacant slot, without assuming the rest of the
program succeeds.

[The dynamic theorem](LoanFramePath.lean) `changed` gives a concrete
witness for any change between reachable endpoints. It finds a
transition on that path where the slot changed and an operation in
the executed block with that destination. `unwritten` gives equality
when no executed block targets the slot. The witness identifies a
block and a candidate operation inside it. It need not identify the
last writer when several operations in that block write the same slot.

[The static check](LoanFrameSyntax.lean) `untouched` analyzes all
possible branches, loop heads and bodies. The theorem `throughout`
tracks that property through all pending blocks and loop restarts,
including labelled jumps. It gives equality at every reachable
configuration. `evaluator` gives the same equality for any successful
recursive evaluation.

## Typed programs

[The projection](LoanFrameProject.lean) lifts a reachable state of
either interpreter to a common machine. The [alignment theorem](LoanFrameProof.lean)
then proves equality of the sets of reachable configurations after
erasing the history, including the full caller frame, control stack and
cursor. The two interpreters may use different legal writeback schedules.
The proof uses the [schedule theorem](LOAN-ORDER.md).

[The layout proof](LoanFrameLayout.lean) derives a destination check
from the original typed obligations. It uses a separate monitor in the
proof. [The result](LoanFrameTyped.lean) `well_scoped` applies to a
program satisfying the service interface and typed body obligations.
At every reachable block, every possible write targets a declared slot
strictly above zero. Only calls may write the array in slot 1. The input
slot and every undeclared slot keep their original values throughout
execution in both interpreters. An invalid store in an unreachable arm
does not compromise this dynamic guarantee.

[The release theorem](LoanFrameReleased.lean) computes the exact static
sets of possible destinations. Count can write slots 1 through 6.
Nested can write slots 1 through 8. Both proofs cover every byte and
every input array in the admitted representation. The release and
language boundaries of the trace proof apply here as well.

## Measured replay

Lean and `leanchecker` checked nine modules against 502 previously
checked modules with matching regenerated sources. The audit covered
147 theorem declarations. It walked dependencies from both release
theorems through slot restoration, typed transfer, path lifting,
attribution and the frame bounds.

[The branch control](LoanFrameControls.lean) places a store to slot 77
in one branch of a seven-local program. The other branch writes slot 6.
The static check flags slot 77. With the valid branch selected, the
typed proof preserves the sentinel in slot 77 at every prefix. Reversing
the branch rejects the obligations. The unchecked machine really
changes slot 77 on that path. Six additional failed checks cover
protected scalar destinations, out-of-range indices and two undersized
call layouts.

## Reproduction

Use Lean and `leanchecker` 4.30.0 on `PATH`, Python 3.12 and Kamotsu from this checkout. From the
repository root, set `packet` to the extracted
`qualification-sail-20261221` directory and `artifacts` to the
dispatch qualification's `s1` subdirectory. Run the pinned offline
comparison and then the full fresh replay.

```sh
s1=formal/lean/audit/S1
work=$(mktemp -d)
if [ "$(uname)" = Darwin ]; then ulimit -S -s 32768; fi
run_frame_audit() {
  python3.12 -OB "$s1/loan_trace.py" --stage frame --bundle "$packet/s1" \
    --combined "$artifacts/combined" --nested "$artifacts/nested" \
    --rebase "$artifacts/rebase/observed.json.gz" --weights "$artifacts/weights/observed.json.gz" "$@"
}
run_frame_audit --archive "$artifacts/frame"
run_frame_audit --out "$work/frame"
cmp "$work/frame/report.json" "$artifacts/frame/report.json"
```

For the incremental mode used here, add `--trusted DIR` for each
verified source and object tree covering the schedule proof and its
imports. This option matches every regenerated parent source and
trusts its earlier object.

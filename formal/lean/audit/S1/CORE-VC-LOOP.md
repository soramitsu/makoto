# From loop obligations to terminating scalar execution

[Loop.semantic](CoreVCLoopOutcomes.lean) extends the
[mixed-width scalar proof](CORE-VC.md) to procedures with any number
of top-level `while` loops. Each head and body may contain assignments,
assertions and arbitrarily nested branching within the accepted structural
bound. Invariants are ordered lists. Termination uses a nonempty
lexicographic tuple of mathematical integer expressions.

## Result

Given a Core projection, an exact match with the regenerated rules-2
inventory and validity of every raw proposition, the theorem covers
every ordinary private procedure in every decoding of those same bytes.
For any admitted argument list it supplies a terminal frame and integer
result. The result fits its return type and satisfies each postcondition.
The final store is typed and all parameters retain their entry values.

The execution relation `Runs` means that some finite budgets permit the
interpreter to produce the proposed frame and result. The theorem proves
that a run exists and every successful run has the same complete output.
[Loop.from_bytes](CoreVCLoopTable.lean) also provides the sufficient
iteration budget as part of its conclusion. This budget may depend on
the admitted arguments. Every greater iteration budget and every block
budget at least the accepted bound gives exactly the same answer.

The two budgets have different meanings. A block budget bounds structural
recursion through each head, body or other top-level statement. The
iteration budget bounds visits to a loop head, including the final false
test. Each loop receives its own copy of that budget. The executor never
looks at symbolic facts, inferred binder values or the proposed decrease.
Neither invariant truth on a later visit nor the number of iterations
is assumed.

## Reproduce

Use Python 3.11 or later, the repository Rust toolchain, Lean 4.30.0
and matching `leanchecker`. Run in a frozen checkout with the offline
Cargo dependencies available and an immutable matching compiler.

```sh
python3 -OB formal/lean/audit/S1/core_vc_loop.py --release --jobs 2 \
  --kamotsu target/release/kamotsu --report /tmp/core-vc-loop.json
```

The [audit driver](core_vc_loop.py) replays 40 modules before auditing
the transitive assumptions of 69 conclusions. It runs `leanchecker`
for each module and the final audit, permitting only `propext`,
`Classical.choice` and `Quot.sound`. The optional JSON report records
the observed Core and goal digests, expected open obligations,
compiler digest and audited names. Omitting `--kamotsu` skips the
native package checks.

## Loop argument

1. [The generator](CoreVCLoop.lean) decodes the top-level statement
   list, guard, invariant clauses, tuple and body. It reconstructs the
   loop-site goals in order, followed by the goals from the guard block
   and body. The concrete interpreter executes the original scalar
   blocks and obtains the condition from the resulting store.
2. [The write-footprint proof](CoreVCLoopCut.lean) inspects both arms of
   every branch. It proves that a real execution cannot remove an
   initialized slot, and that every slot outside the possible writes
   keeps its original value. At a loop boundary the generator removes
   symbolic bindings for possible writes, then gives fresh versions to
   exactly the initialized affected slots. Prior facts still refer to
   the old bindings. On each revisit `refresh` constructs a valuation
   for the new versions from the current frame.
3. [The invariant proof](CoreVCLoopFacts.lean) derives entry and
   preservation in clause order. Each successful clause becomes
   available for the next one. Only after preservation is proved can
   the new invariant facts support the termination obligation.
   The measure before the guard is evaluated against the old
   valuation. The proof carries these exact values through the head,
   guard refinement and body into the descent comparison.
4. [The execution proof](CoreVCLoopSound.lean) uses
   [well-founded tuple descent](FlowTuple.lean) to justify every
   return to the head. At the first strictly decreasing component the
   old value must be nonnegative. Earlier components must agree and
   later components may increase. The false guard transfers the real
   post-head frame to the following code. Sequential composition takes
   the maximum of the sufficient iteration counts.
5. [The table proof](CoreVCLoopTable.lean) checks the whole function
   table, including uncalled procedures. [Determinacy](CoreVCLoopOutcomes.lean)
   extends two successful runs to a common pair of budgets and identifies
   their frames and results.

## Checked package

The [source fixture](core_vc_loop/main.mkt) copies a byte into a
remaining counter and starts a 16-bit accumulator at zero. Each
iteration subtracts one from the counter and adds one to the
accumulator. The invariant states that the sum equals the original
argument. The measure is the remaining counter. The six obligations
are invariant entry, invariant preservation, termination, two
arithmetic checks and the postcondition.

The baseline has 5,496 canonical Core bytes with tagged SHA-256
`c14ef45a19287aee3981f9bef204a4c501994b7d5c22cd4901d2ac3729993740`.
The audit pins the ordered original statement text before inserting it
as Lean types. Lean proves those six types, checks all rendered lines
and transports the proofs to the raw propositions by instantiating
every binder and premise in order. The package theorem discharges
the general validity assumption using these proofs.

[Count.all_inputs](CoreVCLoopExample.lean) proves the exact returned
value for every byte from 0 through 255. `Count.unique_result` covers
all successful budgets. The controls check that the zero input needs
one guard visit and the input two needs three.

| Program | Native replay | Only open goal | Independent result |
| --- | ---: | --- | --- |
| Count | 6/6 | None | The returned accumulator equals the original byte |
| Entry | 5/6 | `main::count#s2.invariant_entry.1` | Starting at one returns 1 on input 0 |
| Drift | 5/6 | `main::count#s2.invariant_preserved.1` | Adding two returns 2 on input 1 |
| Stall | 5/6 | `main::count#s2.termination.1` | Subtracting and adding zero never returns on input 1 |

For each edit Lean refutes the indicated raw proposition, rejects
reuse of the original inventory and refutes `Checked` for that
program. [Stall.no_result](CoreVCLoopControls.lean) proves failure for
every pair of finite budgets. After the first iteration every store
slot, including each temporary, returns to its previous value. This
allows induction on visits to the head.

The native part uses unreviewed release mode, a private compiler
copy, no evidence cache and Lean outside the tool path. It checks all
six receipts, independent verification and byte equality of the locked
rebuild. Each edited program must fail at exactly the listed obligation.

## Boundary

This extension covers the [CoreVC scalar syntax](CORE-VC.md#boundary)
with ordinary top-level while statements. Nested loops, loops under
conditional arms, explicit unrolling, breaks, continues, early returns,
calls, ownership effects and concurrency are excluded. The
[call](CORE-VC-CALLS.md) and [recursive](CORE-VC-REC.md) extensions
remain separate. The five builtin declarations and optional empty
unit entry are checked structurally.

The general theorem is conditional on the raw propositions and matching
inventory. Its typed statement transport is specific to this reviewed
package. The source compiler, Rust observer and native receipt linkage
are external. Execution and generation share checked syntax decoding.
This proof establishes no correspondence to the deployed runtime.

## Direct native replay

A [separate execution proof](CORE-VC-NATIVE.md#direct-receipts-for-calls-loops-and-recursion)
uses the six Count receipts in place of the statement proofs.
It checks each released payload and derives the same all-input result
for this example. The file and digest bindings remain external.

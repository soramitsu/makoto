# Soundness of recursive mixed-width scalar procedures

[Rec.semantic](CoreVCRecOutcomes.lean) extends the
[acyclic call proof](CORE-VC-CALLS.md) to procedures that call themselves.
It accepts multiple recursive sites, calls inside nested branches,
and lexicographic tuples of mathematical expressions over immutable
parameters. A procedure can also call any number of procedures with
strictly smaller function ranks. The two orders are independent.

## What follows from the general theorem

Start with an accepted projection of the Core bytes, the independently
regenerated and matched rules-2 inventory, and validity of every raw
goal. For any decoding of the same bytes, choose any ordinary private
procedure and any admitted argument list. Admission checks arity,
machine types and entry preconditions. The theorem produces a terminal
frame and integer result satisfying the entire return contract. This
includes the machine ranges, truth of every postcondition and
preservation of the entry parameters.

The relation `Runs` means that some finite block and stack budgets let
one of the [two executors](CORE-VC-CALLS.md) return the proposed
frame and result. `Rec.semantic` proves an equivalence for **every**
proposed output. It is a run exactly when it is that one terminal frame
and result. In particular an execution exists. Choosing smaller bounds
cannot manufacture a different answer.

[Rec.from_bytes](CoreVCRecTable.lean) gives the stronger budget-specific
progress guarantee. It supplies a finite sufficient stack depth for each
admitted input. For every larger depth and every block budget at least
the checked structural bound, both execution with dynamic entry tests
and execution without them return the same answer. The stack depth
can depend on the input. Neither interpreter reads the decrease tuple,
an induction hypothesis or the proof obligations.

## Reproduce

Use Python 3.11 or later with the pinned Lean 4.30.0 and matching
`leanchecker`. Use a frozen tree with the locked offline Rust
dependencies and a matching immutable release compiler. From its root run

```sh
python3 -OB formal/lean/audit/S1/core_vc_rec.py --release --jobs 2 \
  --kamotsu target/release/kamotsu --report /tmp/core-vc-rec.json
```

The [driver](core_vc_rec.py) replays 45 modules before the transitive
assumption audit of 59 conclusions. Every module, including the audit,
passes through `leanchecker`. The assumption allowlist contains
`propext`, `Classical.choice` and `Quot.sound`. The report records the
observed Core and goal digests, audited names, compiler fingerprint and
native status. Without `--kamotsu` the driver still observes production
Core and goals and runs Lean. It skips the native package checks.

## Termination argument

1. [Generation](CoreVCRec.lean) checks the nonranking attributes of
   each procedure using the scalar fragment's ordinary function check.
   It validates the separate decreases vector as mathematical integer
   expressions that only read immutable parameters. Self calls require
   a nonempty vector. For each self edge the generator first emits the
   usual preconditions, then the tuple descent goal. Both use the
   original path before the callee result or promises become available.
2. [Substitution](CoreVCRecStep.lean) relates the old measure to the
   caller's entry state and the new measure to the frame of the actual
   arguments. The proof uses parameter preservation across intervening
   assignments and branch joins. It proves that every component used
   by the symbolic tuple evaluates successfully.
3. The existing [tuple proof](FlowTuple.lean) identifies a strict
   decrease at a component whose earlier components agree and whose
   previous value is nonnegative. It also proves that this order is
   well founded on a fixed expression list. Later components can reset.
   For example, an old component of zero may decrease to −1.
4. [Block composition](CoreVCRecBlock.lean) combines sufficient depths
   for sequential commands by taking their maximum. Only a branch's
   selected arm needs an execution. Both arms must pass the symbolic
   checks. A call increases the necessary depth by one when entering
   the procedure.
5. [Whole-table progress](CoreVCRecTable.lean) uses induction on
   function rank, then well-founded induction on argument tuples for
   the current procedure. This discharges every lower call hypothesis
   and constructs a finite execution. No caller-supplied callee
   correctness or stack bound remains.
6. [Determinacy](CoreVCRecOutcomes.lean) extends any two successful
   evaluations to a common pair of budgets in the interpreter without
   entry tests. Their complete outputs agree.

## Two recursive sites in one checked package

The [fixture](core_vc_rec/main.mkt) supplies two bytes `n` and `m`
to an integer-returning procedure with measure `(n,m)`. Its 6,751
canonical Core bytes have tagged SHA-256
`00b3d5bd64ad5cfc552dea7683546e1f19499fb5c6c84403cc4ef5ee23ed96dd`.

| Path | Recursive arguments | Reason for descent |
| --- | --- | --- |
| `m > 0` | `(n,m - 1)` | First component agrees and second drops |
| `m = 0` and `n > 0` | `(n - 1,1)` | First component drops and second increases |
| Both zero | No call | The procedure returns zero |

The ordered inventory contains four arithmetic range checks, two
termination goals and a postcondition. The driver pins the complete
printed statements before inserting them as Lean types. Lean verifies
the original rendered lines and binder order. Each of seven typed
proof arguments is instantiated on the corresponding raw valuation
and premises. The resulting raw validity discharges the inventory
hypothesis for this program. These proofs are independent of receipt
search.

[Climb.all_inputs](CoreVCRecExample.lean) proves the exact answer
`2*n + m` in the inclusive interval 0 through 765 for every pair
of bytes. [Climb.unique_result](CoreVCRecControls.lean) covers all
successful evaluations. The controls also check the actual reset,
reject an absent ranking and demonstrate stack exhaustion at depth
two and successful return at depth three on `(1,0)`.

| Program | Native replay | Only open goal | Independent conclusion |
| --- | ---: | --- | --- |
| Climb | 7/7 | None | Exact result and termination for every pair |
| Stuck | 6/7 | `main::climb#s4.termination.1` | Neither interpreter can return on `(0,1)` at **any** finite budgets |
| Swap | 6/7 | `main::climb#s10.termination.1` | The reversed tuple increases at the reset even though `(1,0)` evaluates to 2 |

For Stuck the edit replaces subtraction and addition by one with
subtraction and addition by zero. The recursive call repeats the same
arguments. Lean proves the lack of a return by stack induction and
refutes the whole-table `Checked` conclusion. Swap reverses the
declared tuple while preserving the procedure body. Each edit supplies
a counterexample to the corresponding raw goal and rejects reuse of
the original inventory.

The native audit runs with the evidence cache disabled and Lean
outside the tool path. The unreviewed baseline must pass native
verification and reproduce the lock, artifacts and all seven receipts
on a locked rebuild. The two modified releases must be refused at
their precise open obligations.

## Remaining boundary

The theorem covers the mixed-width [scalar syntax](CORE-VC.md#boundary)
with private by-value calls and direct self recursion. It excludes
mutually recursive procedures, unbounded syntax depth in individual
specification expressions, loops, early returns, references, ownership
effects, host operations and concurrency. The optional empty entry and
five standard builtins are checked structurally. They cannot be call
targets.

Arbitrary programs still require validity of the original raw
propositions and an exact inventory match. The literal statement
transport is specific to the reviewed package. Source translation,
the Rust observer and native receipt linkage remain external. The
executors share the checked scalar syntax decoder with the generator.
Equivalence to the production runtime and unrestricted S1 soundness
remain open.

## Direct native replay

A [separate execution proof](CORE-VC-NATIVE.md#direct-receipts-for-calls-loops-and-recursion)
uses the seven Climb receipts in place of the statement proofs.
It checks each released payload and derives the same all-input result
for this example. The file and digest bindings remain external.

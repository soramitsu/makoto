# Raw Core control and interpreter observations

[Raw.sound](RawPackage.lean) starts with canonical Core bytes, a function
index, resource bounds, a finite primitive policy and a search limit.
An accepted check has a unique decoded program and corresponding entry
in both control representations. At least one permitted run returns.
Every permitted finite cut can be extended, preserving the entire
prefix, to a return satisfying the policy's postcondition. No permitted
finished run aborts. This theorem ranges over the decoded Core syntax
without a fixed procedure table, call graph, loop shape or list of
recognized packages.

## What the control proof uses

[The plan](RawControl.lean) handles all 17 executable statement
constructors. Branch bodies and loop targets come from Core.
[The driver](RawStep.lean) maintains the active frame, suspended
callers, block PCs, loop phases and the one-shot lock switch flag.
Each statement or loop top charges a tick. Depth is tested at a
call. A lock return switches after restoration of its caller. A jump
counts loop delimiters and skips block frames. The target theorem
identifies the exact removed prefix, excludes a jump to the target's
own head and distinguishes break from continue. An excessive depth
is a separate error.

[The simulation](RawSimulation.lean) erases already executed prefixes
of every block in the active and suspended frames. Fetching a
statement by PC gives the same statement and residual code as
unconsing the suffix. The erasure commutes with unwinding, function
entry and every transition, including failures and switches. Both
representations use the same plan and dynamic answers.

[The progress proof](RawProgress.lean) counts pending blocks and
weighted loop phases across the whole stack. Ten units per remaining
tick cover the most expensive administrative expansion. Every
resumable event strictly decreases this potential. A pre-lock switch
uses a separate unit which the same instruction cannot spend again.
[Raw.completes](RawRun.lean) therefore forces a return or an abort
for any sufficiently long sequence of answers under a finite step
limit. The splice theorem describes resumption from any cut. The
safety checker rejects empty choice sets, limit exhaustion, faults
and failed final tests.

**The data boundary is explicit.** A policy supplies dynamic values
such as the arm number, condition, success of a primitive, folds
and scheduler choices. The theorem requires separate evidence that
a particular interpreter execution makes only permitted choices.
The control machine abstracts resource counts to naturals and treats
recursive tree-fold descent as a logical call with an explicit
depth bound. Contract evaluation, exact fold reuse, physical
writeback, task selection and allocation semantics are outside
this control proof.

## Ownership and holes

[The move proof](RawOwnership.lean) follows the Core operand type.
A move takes an entire local. For a successful left-to-right operand
list, the moved locals are distinct and initially present. Exactly
those slots are cleared. The drop elaborator traverses ordered live
locals backwards and skips retained owners. The trim theorem gives
both release order and resulting occupancy.

A component drop has different logical and physical effects. The
validator records holes. The interpreter checks the projected place
and can retain the old data until replacement or consumption.
[The visibility theorem](RawVisibility.lean) proves agreement of all
requested reads for any finite sequence of component drops, installs
and whole-root transfers, assuming requested cells are live in the
logical layout. The final physical layout refines the final logical
layout. This permits stale values in dead positions. It does not
authorize reading them. The proof uses already resolved indices,
finite requested coordinates and an explicit representation of paths.
Deriving these conditions from acceptance by the validator for every
program remains open.

## Comparison and reproduction

[The launcher](../../../native/raw_runs/run.sh) builds an [observer](../../../native/raw_runs/observe/runs.mkt)
from the modules of the [interpreter](../../../../toolchain/interp). It
follows every statement and loop top of a run and writes the control state
there. It runs ten validator samples plus a nested depth-one
break/continue case and an explicit trap. Each
has four combinations of step and call limits. The [Lean replay](RawVM.lean)
uses actual dynamic choices for arm and loop decisions, task selection
and primitive switches. It recomputes the PC, site, task frame,
function, depth, loop phase, action class, tick total and final
control outcome. It compares 1,046 recorded positions across all
17 reached statement constructors. The 48 runs include 12 returns,
3 unreachable faults, 23 step limits and 10 call limits.

All 192 mutations of observed PCs, action tags, totals and trace
lengths were rejected. Additional checks exercise a policy with both
Boolean branches, an empty policy, a false return test, exhausted
search, repeated moves, copy after move, reverse release order and
visibility across a projected drop. The proof and its four imports
are rebuilt with Lean and `leanchecker`. The assumption audit covers
347 theorem declarations in the eight new proof modules.

Build Kamotsu and `makoto-seed` from this checkout. `KAMOTSU` names the first,
`MAKOTO_TOOLS` the directory of the second (`target/toolchain`). A fresh run also needs Lean 4.30.0
and `leanchecker` on the path.

```sh
work=$(mktemp -d)
sh formal/lean/audit/S1/raw_semantics.sh --work "$work/core" --jobs 2
sh formal/lean/audit/S1/raw_semantics.sh --archive "$work/core"
```

The second command recomputes the report from the observations. It runs
neither the observer nor Lean. The report has two parts. `report` holds the
digests of the proof sources, the counts, the measured positions and the Lean
messages. The [reader](../../../native/raw_runs/src/packets.mkt) accepts only

`f14116ba165dfcec0d80944e2c91c4c5a73a26912dfe3f4fac605c83605565ee`

as its SHA-256 digest. `production` holds the digests of the modules that
the observer was built from. If one of them has changed since, the check names
it on standard error and still accepts the archive. `--generated NEW` runs the
present observer and compares its files with the
[recorded digests](../../../native/raw_runs/generated.txt).
[`raw_data.sh`](raw_data.sh) uses the new directory. The [event reader](../../../native/raw_runs/src/events.mkt)
regenerates the four runs for each program. The [coverage check](../../../native/raw_runs/src/control.mkt)
resolves every counted instruction against the function and site in the
corresponding canonical Core. Exercise the standalone controls with
`sh formal/native/raw_runs/test.sh`.

The record of 22 December 2026 made the same comparison with the
interpreter in Rust, from before its struct-field drop repair. Its report
has the digest `d04ecfbc5c553567e668c7d0972ba74679eb295b812ebab9bc8a955890b36e80`.
Its sources, including the observer in Rust, are in Git revision `75826d8b`,
except for `exec.rs`, which is in `8dd6025b`. The counts, the 1,046
positions and the controls are the same in both records. The Core files
differ in one field. The program builder in Rust wrote
`"files":["src/main.mkt"]`, and the programs here name no source file. With
that list in every Core file, the new observations in the form of the old
report give exactly the old digest. All transcripts and Lean messages are
therefore byte for byte the same.

This is a control refinement and a finite comparison with the interpreter. General
S1 still requires the production checker to establish the needed
data, safety and termination facts for arbitrary well-typed Core,
including calls, contracts, effects and task interactions.

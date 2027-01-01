# S1 task ownership and progress

This standalone audit extends the [scheduler model](Tasks.lean) and
[procedure stack](Stacks.lean). From the repository root, use the
[main audit prerequisites](README.md) with Lean 4.30.0 and one immutable
compiler.

```sh
export RUSTUP_TOOLCHAIN=1.94.1 CARGO_INCREMENTAL=0 LEAN_NUM_THREADS=2
bash formal/lean/audit/S1/check.sh --task-rights --release --jobs 1 \
  --kamotsu target/makoto/bin/kamotsu
```

The [Makoto generator](render/src/worker.mkt) checks the original and edited
Core identities, declaration bytes and worker inventory against the
[fixture](render/fixtures/Worker.json). The [host](production.sh) supplies
the Rust observations and independent Core trees and invokes the compiler
and verifier with the worker package's allocation and thread capabilities.

The command checks 28 modules in a new directory, including two generated
fixture modules and the assumption audit. It replays every module with
`leanchecker` and checks transitive assumptions for 88 conclusions.
Omitting `--kamotsu` skips native releases. The Rust observer, source
controls and Lean checks still run.

## From local permission checks to arbitrary executions

[TaskRights](TaskRights.lean) associates rights with a suspended stack.
A worker handle is exclusive. Cell access may be shared across tasks
unless a task holds the right to consume the cell. Permissions use the
table and numeric identity to detect conflicts, including when callers
disagree about the payload tag or cell kind. The transfer rule checks
each local action, both spawn replies, all host replies, and all
continuation inputs. It permits surrender of a right and transfer of
older worker handles to a new child. It requires join and `intoInner`
to surrender the identity on every continuation.

[TaskRegistry](TaskRegistry.lean) and [TaskInterleaving](TaskInterleaving.lean)
show that these local rules preserve handle validity and exclusivity at
every finite prefix of any schedule, starting with empty rights. They
cover new cells, lock returns, all five atomic operations, worker finish,
join, consumption and allocation failure. The entry task has no owner.
Each live caller's next action satisfies `Action.Handles`.

[TaskProgress](TaskProgress.lean) shows that a stalled running pool must
contain a host call with no admissible reply. In a finite pool, if all
live callers were waiting on joins, their distinct live worker targets
would have to omit the live entry. This is impossible.
[TaskChains](TaskChains.lean) strengthens the result for individual tasks.
Every successful fork inserts the child into a new ranking between its
parent and any workers delegated to it. The proof excludes join cycles
among all tasks, including detached workers. When host replies exist,
each live task is enabled or has a finite chain of waiting joins to an
enabled task. A scheduler can still starve an enabled task.

[TaskDiscipline](TaskDiscipline.lean) and [TaskStacks](TaskStacks.lean)
combine this result with `Forward.AllGoals` and an existing compatible
primitive driver. Compatibility supplies an admissible reply for host
calls. The additional proof obligations are an initially empty permission
set, an invariant of local control positions, and a proof that each local
dispatch preserves that invariant and obeys the transfer rules. An
arbitrary schedule then satisfies the entry postcondition on return,
excludes modeled faults and enjoys the progress guarantees above.

[TaskControls](TaskControls.lean) checks delegation at arbitrary depth
and exhibits the waiting chain 1 → 3 → 2. It also shows that a forged
worker reference can pass the original value goals and strand a pool,
and that an empty host reply relation can strand an otherwise valid pool.
Other controls reject duplicate worker ownership, a repeated join right,
an exclusive cell alias with a different tag or kind, and consumption
through a shared cell permission. Two shared accesses can coexist.

## Bounded termination

[TaskBudget](TaskBudget.lean) sums a natural-number allowance over
the live slots of the task table. A finished worker carries zero
remaining cost. At each dispatch, check that all possible continuations
cost less than the current stack. Spawning must cover the sum of the
parent and worker allowances on success. Allocation failure must
decrease the cost of the parent alone. Joining erases a finished slot.
No other task can increase its allowance when the dispatcher steps.

[TaskTermination](TaskTermination.lean) combines the strict decrease
with safety and progress. The result requires a next transition at each
running state, checks every such transition recursively, and requires
the root postcondition on exit. It excludes any fault and gives an
upper bound on the number of scheduler transitions without a fairness
hypothesis. An unavailable selection makes no transition.

## Compiler fixture

The [source](task/main.mkt) spawns a capture-free closure, joins the
worker, and returns zero on allocation failure. The existing
[observer](observers/production.mkt) compiles and validates Core, enumerates
rules-2 obligations, and emits the statements. Lean checks the complete
7,177-byte Core witness against the projected syntax. Its tagged Core
digest is `sha256:3173a5f3edda42b5c8fd0e5aa31833ed114dcd1cf89ea943fdd7a05d999072bb`.

[TaskExtract](TaskExtract.lean) follows the entry, parent, closure, worker
and join callee indices. It checks the option-to-result conversion,
the switch arms, the moved handle, the worker literal and inline
postcondition, the fallback, and the join signature. It collapses
administrative lets and the closure call into a
[parameterized two-procedure interpretation](TaskProgram.lean).
[TaskOutcomes](TaskOutcomes.lean) exhibits both allocation outcomes.
The interpreted parent can return exactly 0 or 7. Entry discards that
number in the original source.

[The worker bound](TaskWorkerBound.lean) counts instructions and
pending continuations. It reserves two steps while the caller can still
spawn the literal worker. The projection must exist, and every maximal
execution of the projected parent returns within 11 scheduler steps.
The same bound holds when the fallback changes to 4. This count
applies to the projected procedures, which collapse the closure call
and administrative operations.

The native release has **one worker postcondition**. The emitted join
intrinsic promises only True. The stronger result of the interpreted
parent uses the proof of the worker body and the compatible driver.
A native rehearsal checks the worker receipt, the verifier, and the
byte-identical locked rebuild with the evidence cache off and Lean off
the tool path. It is an unreviewed local rehearsal.

Three edits are independently compiled and checked against their
changed Core bytes. Detaching the task instead of joining falls outside
the interpretation. Returning 8 against the worker's promised 7 fails
the projection and leaves the native obligation open. Changing the
fallback to 4 preserves the worker goal and changes the exact
interpreted outcomes to 4 and 7.

## Direct execution of the closure

Run the [scheduled Gate check](real_goals.md#scheduled-calls-of-decoded-core)
first. It and the atomic audit supply checked dependencies. Use the
same frozen checkout and a new work directory. The
[service planner](real_goals.md#shared-service-replay-driver) generates
the four worker sources and checks their Core identities against the
reviewed digests. The observer is built from the Makoto sources.

```sh
sh formal/lean/audit/S1/service.sh task_fork --work /tmp/s1-task-fork \
  --tasks /tmp/s1-host-tasks/proof --atomic /tmp/s1-echo-atomic/proof
```

[The launch reader](TaskExtract.lean) follows the parent from the entry,
checks the result conversion, join declaration and both branches and
retains the actual closure index. [The second driver](HostTaskFork.lean)
uses this index to start the indexed call engine. The worker has no
arguments and returns a u64. The request gives the child a separate
budget. The proof checks all allocation choices. A limit, invalid
operation, unhandled host instruction or value outside the selected
predicate fails the [entry check](HostTaskLaunch.lean).

[The outcome proof](HostTaskOutcomes.lean) removes permission to use
the fallback once a task exists. Every granted spawn can finish and
each join returns an allowed worker value. A refusal yields the decoded
fallback. With a singleton worker predicate the reachable results are
exactly those two alternatives. [The comparison](HostTaskAgreement.lean)
checks the same bytes with both interpreters, proves equal result sets
and establishes a bound of the child's fuel plus seven transitions
for the direct driver. The parent is still a projection of the two
switches. This proves no lockstep simulation of their temporary slots.

[The finite search](TaskSelectionTurns.lean) visits each possible live
identifier. A blocked task contributes no transition. If no task can
advance, the running pool fails. Each admitted scheduling step occurs
in the list, and each listed successor is an actual step. Forking
includes both the refusal and the new child. For abstract actions
[the inputs](TaskSelectionAnswers.lean) must account for every
observable continuation and every successful or failing lock result.
A missing list supplies no verdict. Task and cell payloads can carry
functions, so only the atomic branch requests a payload comparison.

[The decision proof](TaskSelectionDecision.lean) relates both Boolean
answers to bounded termination for all schedules. [Each prefix](TaskSelectionVerdict.lean)
retains its remaining time bound and has a valid terminating continuation.
At a decoded instruction without external effects, [one or two choices](TaskSelectionRepresentatives.lean)
suffice even when the input stream is unbounded. Actual host requests
still need their own proof. [The fork checker](TaskSelectionLimits.lean)
runs with allowances of n and n + 1. A negative answer followed by a
positive answer establishes the [least sufficient bound](TaskSelectionLeast.lean)
of n + 1. All six accepted worker checks have minimum nine.
The twelve adjacent claims failed. Ten transitions suffice but are
never minimal for these six checks.

[The direct check](TaskSelectionMinimum.lean) accepts an arbitrary
result predicate for the worker at the decoded index. It still
requires the launch pattern, signature and successful body check.
For the changed worker the minimum check passes with a predicate
requiring eight and fails with a predicate requiring seven. Its
original postcondition remains unproved.

[Automatic search](TaskSelectionCompute.lean) succeeds exactly when
the worker verifier accepts the bytes, budget and predicate. The
[frame proof](TaskSelectionCovered.lean) keeps the executable check
through each suspended instruction. [Every reachable table](TaskSelectionSupport.lean)
therefore has enough responses to decide every allowance.
[Bisection](TaskSelectionBisect.lean) starts with zero and fuel plus
seven. Its adjacent answers give the least uniform bound for all
schedules, including a failed spawn.

The fifth compiled input calls `box_try_new` inside the worker. It
returns seven on success and eight on refusal. The constant projection
declines this body. The direct driver found a minimum of 13 transitions
at both fuel eight and fuel 24 with depth eight and 40 steps available.
It refused both singleton predicates, either neighboring minimum,
fuel six and a trailing byte. The automatic search also refused the
detached program and the incorrect postcondition.

The replay audited 602 declarations in 39 modules. The four original
inputs checked six passing combinations of fuel, depth and step budgets and
18 negative controls. Fuel three, depth two and three steps suffice
for the released closure, its nested call and both returns. The false
worker postcondition control executes to eight. The direct check for
seven and the combined proof both refuse it. The fallback change to
four preserves the worker value. Detachment is outside the reader.

## Scope

The transfer rules constrain permissions across stacks. They permit
losing a handle. They do not track intrastack alias multiplicity,
handles returned through a worker payload, or handles recovered from
a shared cell. Lock calls run atomically under the existing total
callee assumptions. A host reply models a returning operation. The
base progress proof does not guarantee an external event, cancellation
or fairness. Termination requires the additional decreasing allowance. Production handle analysis for arbitrary validated
Core, preservation of every intermediate closure and temporary step,
and correspondence to the interpreter and native scheduler remain
open. The compiler observer, byte transport, native proof translation
and verifier retain the trust boundaries in the [main audit](README.md).

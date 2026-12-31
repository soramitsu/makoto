# Interpreter checks for the embedded arithmetic kernel

[frame_replay.sh](frame_replay.sh) runs five Makoto source readers, builds
the 43 Lean modules reachable from `RuntimeRefinement` and checks each
module again with `leanchecker`. The [Makoto replay package](frame_replay/src)
collects the reviewed sources, orders their imports and validates both
fresh and archived evidence. The source projections leave the generated
Lean definitions and audited kernel digest unchanged.

## Interpreter checks

* [runtime_rvalues](../NativeProof/runtime_rvalues.sh) follows the
  lifetime-bearing slot type. Borrowed values are read through an
  immutable reference and are cloned before mutation.
* [runtime_frames](../NativeProof/runtime_frames.sh) checks that
  taking a borrowed slot clears the old slot and clones its value,
  while a shared snapshot detaches on write. It checks the split
  between root lookup and projection, shared argument binding,
  writeback, the call path and the continuation stack.
* [runtime_entry](../NativeProof/runtime_entry.sh) checks the
  complete validation work list and the shape and type-stripping
  functions. It checks how explicit depth limits reach the machine.
* [runtime_refinement](../NativeProof/runtime_refinement.sh) checks
  initial depth settings, explicit overrides and cache invalidation.
* The [arithmetic reader](../NativeProof/runtime_arithmetic.sh) compares
  symbolic word operations with the independent Rust harness. It checks
  the optional comparison observer and its disabled initial state.

A recursive child call can now reuse a frame for certain borrowed
structs. The frame audit checks the eligibility guard, the initially
empty fold stack, the depth calculation, the fresh eligibility cache
and the dispatch that can create or resume suspended folds.
[CoreDecode.type](../NativeProof/CoreDecode.lean) permits only scalars,
word arrays and word slices as locals of the four decoded functions.
The first-local struct test therefore rules out the fold path for
this fragment. This reasoning specializes the audit to the kernel.
It does not verify the compact recursive implementation on trees.

## Measured checks

* All 43 modules imported by or including
  [RuntimeRefinement](../NativeProof/RuntimeRefinement.lean) compile
  with warnings as errors and pass `leanchecker`.
* The frame reader rejects 17 frame changes and four fold changes.
  The slot reader refuses nine slot changes and a changed carrier.
  Entry checks reject 19 changes. Bounds, shifts and the step gate
  also produce deliberately different models.
* The current refinement reader refuses 31 source changes. An extra
  early rejection gives the same acceptance rule. Each of five changed
  outcome conversions builds its source module and then fails in
  the downstream `RuntimeRefinement` proof.

## From the frame stack to the arithmetic checker

The [projected driver](FrameDriver.lean) represents a block by its
unconsumed suffix. A loop moves through the top, head and body phases.
Each statement and each pre-head costs one tick. Taking a branch,
popping a finished block and testing the loop condition cost none.
The driver checks the next call against the number of live frames.

[Argument transfer](FrameTransfer.lean) processes arguments in source
order. A mutable root leaves an empty slot in the suspended caller.
The proof shows that every successful binding agrees with reading
the arguments from the original caller. Returning a mutable parameter
empties its slot in the retiring callee. The resulting caller agrees
with the evaluator's writeback followed by its result store.

[The simulation](FrameSimulation.lean) reconstructs a successful call
of `RuntimeMachine.invoke` from any finite Boolean return of this driver.
The verdict and exact tick count agree. An evaluator height of twice
the tick budget plus one always suffices, including nested calls and
returns inside a loop head or body. The proof places no separate bound
on the number of zero-cost transitions.

[The host connection](FrameRefinement.lean) proves `Refines` for a
source with these local properties. An accepting call has a finite
history. Its initial state projects to the prepared entry frame.
Each source step preserves the projection, advances the driver once
or combines returning from a call with restoring its caller. The
accepting state projects to a Boolean return with no callers left.
[Matrix admission](FrameAdmission.lean) derives the argument bounds
and type checks for every matrix emitted by the host with the reviewed
signature and erased entry, even when every weight is zero.

### Indexed blocks and pending calls

The [executable model](FrameCursor.lean) keeps the complete statement
slice and its program counter. A callee carries its parameter count,
the result destination and a list of pairs of parameter ordinals and
mutable roots. On return it discards non-parameter locals, writes back
the recorded roots and stores the result last.

[Argument binding](FramePending.lean) proves that this sparse list
restores the same caller as walking the original arguments. The
[step proof](FrameStep.lean) projects each block to its remaining
suffix and relates the callee's pending record to its suspended
caller. It handles both popping a callee and restoring the caller in
one driver iteration. The proof covers all seven statement forms and
all three loop phases.

The [iteration bound](FrameCharge.lean) assigns one unit to each block
and to a loop in its body phase, three to a loop at its condition, and
zero to a pre-head. A charged transition adds at most four units.
Every free transition consumes at least one. The initial block costs
one, so five times the tick limit plus one bounds driver iterations.
[Execution](FrameExecution.lean) at this bound recovers every successful
return. Further iterations preserve both success and failure.

### Executable slot storage

The [slot model](FrameSlot.lean) distinguishes owned, shared and
borrowed values, plus uninitialized and two kinds of ghost slots.
[Copies and writes](FrameSlotOps.lean) retain the distinction between
a promoted array snapshot, a detached shared array and a materialized
borrowed value. [Calls](FrameSlotCalls.lean) carry the storage tag
through argument binding, truncation and sparse writeback.

The [driver](FrameSlotDriver.lean) keeps these tags in every frame.
Projecting away the tags after [each successful iteration](FrameSlotStep.lean)
agrees with stepping the indexed model on the original values.
[Storage.agrees](FrameSlotHistory.lean) derives `Cursor.agrees` from
finite accepting histories of these local operations. A host step that
leaves all represented state unchanged requires no driver iteration.
The proof uses the reviewed entry signature and erased equations when
passing this result to the host soundness theorem.

The [operation equalities](FrameSlotReflection.lean) also cover failed
reads and writes, inaccessible roots and out-of-range indexes. They
extend through [argument binding and restoration](FrameSlotReverse.lean)
to [both directions of each driver step](FrameSlotExact.lean).
[Finite execution](FrameSlotEquivalence.lean) recovers the exact
statement count, returned value and projected final slots for every
iteration allowance. If an indexed run fails or runs out of fuel,
the tagged run fails too. Two initial states with the same projected
contents always give the same projected result.

The [relation to an external interpreter](FrameSlotRelation.lean)
uses this converse to reconstruct storage histories from values.
A source transition on an accepting path may represent any finite
number of indexed iterations, including zero. Several indexed states
may correspond to one source state. It suffices to relate initial
arguments, each such transition and the accepting return. The proof
supplies the intermediate ownership tags and the slot histories.

The [address model](FrameHeap.lean) distinguishes shared allocations
from immutable borrowed inputs. It tracks holders in suspended frames
and saved snapshots as well as local aliases. A [write](FrameHeapOps.lean)
can reuse a unique allocation in place. It must detach when another
slot or snapshot holds that address. Borrowed values become owned on
write. All protected slots retain their previous values and tags.

The [owner count proof](FrameHeapCounts.lean) counts each shared slot
in the active frame and suspended callers, plus saved references.
A writer can reuse its allocation exactly when it holds the only
reference in this model. With several owners it must move to a fresh
address, retain the other owners and leave one owner at the new
address. Moving a mutable argument out of its slot preserves the count.
Promoting an owned array for a loan creates two owners.

The [assignment proof](FrameHeapAssignment.lean) covers whole copies
and single-index writes for arithmetic kernel values. It reads the
index before mutating the root and gives the exact tagged driver step.
[Conversely](FrameHeapRealization.lean), every successful tagged
assignment can be realized with addresses. A fresh address exists for
every finite set of holders.

[Argument binding](FrameHeapBind.lean) protects each acquired slot
while the next operand is evaluated. This includes a mutable argument
that has already moved out of the caller. [Sparse return](FrameHeapReturn.lean)
transfers the actual slot and stores the result last. Its projection
agrees on failures, including missing or repeated parameter slots.

The [address driver](FrameHeapDriver.lean) covers all seven
[statement forms](FrameHeapExecution.lean) and all three loop phases.
It uses the typed evaluator for primitive expressions. The
[lifting proof](FrameHeapLift.lean) realizes each successful tagged
statement from any heap representing the current slots. The
[transition theorem](FrameHeapPaths.lean) gives both directions,
including states with no successor. Any two legal address choices
produce the same tagged result for that step. Finite accepting histories
in this driver are equivalent to `Cursor.agrees` on host-generated
inputs.

The [frame loop](FrameEventPass.lean) keeps the active frame and
continuation at the end of each vector. [Dispatch](FrameEventDispatch.lean)
produces a signal before the driver handles it. The caller continues
at the next statement, and the driver checks depth before pushing a
callee. [Return](FrameEventStack.lean) pops the callee before locating
the caller and restoring its mutable roots.

[Finite paths](FrameEventHistory.lean) correspond in both directions
to tagged executions with the same iteration count, result, statement
count and final slots. Acceptance on generated inputs is equivalent to
`Cursor.agrees`. This covers the arithmetic fragment with contracts
disabled. Connecting Rust control flow, primitive operations and
reference behavior to these signals and transitions remains open.

### Source values and the pinned kernel

The [source-value driver](FrameRawDriver.lean) evaluates expressions
using ordinary [source operations](../NativeProof/RuntimeRaw.lean).
Whole-slot copies still use the storage model. A length read must fit
the 64-bit host `usize`. [Projection](FrameRawValue.lean) proves that
each operation has exactly the outcome of the proof-carrying evaluator
on a well-typed frame, including rejected operations.

[Result typing](FrameRawTypes.lean) covers every expression. Checked
[argument setup and writeback](FrameRawArguments.lean) preserve the
types of both the callee and the suspended caller. The
[stack invariant](FrameRawStack.lean) uses the signature of each pending
call and the unexecuted suffix of each block. [Preservation](FrameRawStep.lean)
covers all statements and loop phases. Consequently, the entry type
checks and the generated matrix arguments suffice for the entire run.
There is no separate typing assumption at each arithmetic operation.

[Acceptance equivalence](FrameRawHistory.lean) works in both directions
between the storage and source-value drivers. The [clock proof](FrameRawLimit.lean)
recovers each acceptance at the fixed budget of 50,000,001 iterations.
The [kernel instance](frame_raw_kernel.lean.inc) uses the typed functions
extracted by the digest-checking [reader](../NativeProof/kernel_model).
It checks all four signatures, the erased equations and the entry point.
The altered tag in the addition helper preserves erasure but fails the
checked table.

[Raw.execution](FrameRawProjection.lean) proves that the indexed and
source-value drivers yield the same optional Boolean and counter at
every iteration allowance on well-typed stacks. A checked program and
a host-generated argument list establish the initial typing condition.
For either Boolean result, `observedReport` then constructs the typed
interpreter report at the default limits. Its verdict and statement
count agree with the raw run.

The [event path proof](FrameRawEventStep.lean) replaces the typed
primitive evaluator with source operations. Static checking supplies
the operand types at each reached instruction. Copies still use the
whole slot, preserving a shared address or borrowed reference.
[At every fuel bound](FrameRawEventHistory.lean), the ordinary
source-value driver returns a Boolean exactly when a path of at most
that length returns the same Boolean at the same statement count.

The [word proof](FrameRawEventWords.lean) admits arbitrary arrays of
64-bit words and a 64-bit column count. It covers malformed matrix
shapes as well as all host-generated requests. An accepting event
path for each accepting call on these words establishes
`RuntimeRefinement.Refines`. For the [pinned program](frame_raw_events.lean.inc)
the signature and static checks are discharged. The proof reconstructs
an event path and typed report for every recorded result, including
rejections, and proves `Refines` for the finite call relation.

### Executable frame vectors

The [vector driver](FrameVectorRun.lean) runs the active frame and
continuation at the ends of their respective lists. It computes
[snapshots and writes](FrameVectorSlots.lean) with shared addresses,
updating a sole holder in place and detaching when aliases remain.
[Argument acquisition](FrameVectorArgs.lean) appends each argument
and writeback in order. [Statement execution](FrameVectorIssue.lean)
produces a signal for the [outer loop](FrameVectorPass.lean).

Each successful pass is an event. Conversely, any possible event
allows the [argument loop](FrameVectorAcquire.lean) and
[frame loop](FrameVectorEnabled.lean) to proceed using any allocator
that avoids live addresses. The [equivalence proof](FrameVectorExact.lean)
covers every iteration allowance and both the presence and absence of
a Boolean result. On entry with word inputs, the initial heap and the
choice of fresh addresses cannot change the verdict or statement count.

The [pinned criterion](frame_raw_events.lean.inc) reduces `Raw.covered`
to a successful computation on each accepting generated request.
Connecting those computations to all real Rust executions still
requires a proof of the Rust operations and control flow.

The [slot invariant](FrameVectorOriginSlots.lean) restricts slots
reachable from owned entry values to uninitialized slots, owned
values and shared word arrays. [Calls](FrameVectorOriginCall.lean)
preserve it through argument acquisition, truncation and writeback.
[All event paths](FrameVectorOriginEvents.lean) preserve it in the
current frame, suspended callers and returned parameter file.
Consequently [the borrowed first-slot test](FrameVectorOriginGuard.lean)
for fold descent always fails in this model. Every recorded row of
a successful run comes from such a state.

### Recorded matrix calls

The [observations](FrameRawObserved.lean) give the request, returned
Boolean and statement count of each of twelve calls. They define a
finite call relation without consulting either evaluator. The
[pinned replay](frame_raw_records.lean.inc) proves every result by
evaluating the ordinary source-value driver in Lean and checking the
proof in the kernel. A separate Rust comparison requires identical
outputs from the same inputs. The proof of `Observed.covered` therefore
needs no supplied history for this finite relation.

The one-column request with cells `[1,1,0]` and weight 1 returns true
after 95 statements. It also represents the row `[-1]` with any number
of zero-weight rows before and after it, up to 65,536 rows in total.
The two-column request for rows `[-1,1]` and `[0,-1]` with both weights
equal to one returns true after 247 statements. The pinned soundness
theorem excludes their simultaneous satisfaction for every integer
input. A changed count or verdict on the first call fails at every
iteration allowance. The relation also excludes an unrecorded call
and the reversed verdict for row `[1]`.

The [scalar batch](frame_raw_scalar.lean.inc) instantiates
`ScalarHost.Source` with these observations. Both matrices replay under
one common fuel bound, including the zero-weight extensions. This
discharges the interpreter premise for these calls only. Establishing
which calls every Rust verifier release makes remains separate.

The open obligation is `Raw.covered` for Rust. Every real accepting
invocation on host-generated inputs must yield an accepting history of
the source-value driver. This requires a semantics of Rust control flow,
primitive execution and memory effects, including the contents of
shared and borrowed slots. The type preservation theorem starts from
the extracted Core program.

### Executing a scalar release

[Execution.prepare](FrameRawPackage.lean) builds the entire request
list from the original Prelude, Core, Ofuda and named evidence files.
For each goal it compiles the suggested plan, regenerates the signed
matrices and pairs them with the corresponding weights. It checks
certificate identity, canonical encoding, selector, nonempty branches
and equal list lengths before pairing. A release with a given host
relation is equivalent to successful preparation and an accepting
host observation for every request on this list.

[Execution.run](frame_raw_release.lean.inc) then
[transports and executes](FrameRawCommands.lean) each request at the
fixed driver limit, using the four pinned kernel functions. It returns
one record per branch, in order, including repeated inputs. Each record
contains the transported cells, weights, column count, statement count
and Boolean answer. A rejected matrix, an incomplete run or a false
answer fails the entire replay.

For any package accepted by this execution, `derived` constructs the
release and the storage histories for its records. `reports` preserves
the exact verdict and statement count for every request in order.
`entryCorrect` and `structuredCorrect` prove total correctness from
successful execution alone. The converse `exactness` shows that any release with
covered storage histories has such an execution. For a separately
accepted release, `required` reduces the remaining interpreter check
to the accepting inputs in that release's regenerated list. Agreement
on unrelated calls is unnecessary. The proof does not establish that
the Rust verifier uses these package fields and sends those requests.

### Controls and replay

[The controls](FrameControls.lean) follow a helper that clears its
caller's loop flag and returns either Boolean. Both histories take nine
ticks. Lean excludes two wrong tick counts, both reversed verdicts and
the next operation at each resource limit. Six checks exercise the
transferred root, missing values and writeback.

The [executable controls](FrameCursorControls.lean) compute both
verdicts at 15 iterations and at the uniform bound. At 14 iterations
both runs are incomplete. The controls also check the tick limit,
a counter past the end, an empty continuation stack, two mutable
parameters among four arguments, and a result overwriting a restored
root. Reusing a consumed slot or referring to a truncated slot fails.

The [slot controls](FrameSlotControls.lean) compute both returns with
storage tags. The [Rust comparison](frame_slots.sh) extracts the
interpreter's `Slot` methods and `operand_slot` from the same snapshot
as the source readers. A [small harness](frame_slots.rs.in) supplies
value and frame carriers. It compares storage tags and contents for 94
examples, including empty arrays, the maximum word, past-end writes
and non-executable slots. Replacing a shared loan's snapshot with a
plain clone changed 30 rows.

The [ownership controls](FrameHeapControls.lean) exercise 192 arrangements
of locals, suspended callers and saved snapshots with strong references
only. They compare owner counts, pointer equality and payloads before
and after a write. The Rust methods matched every row. Copying each
snapshot into a separately allocated `Arc` preserved all 94 tag and
payload cases but changed 189 ownership rows. These checks cover the
extracted methods on these examples only.

Pass `--events` for the [full interpreter control](observers/s1_vm.mkt).
The earlier nine-tick sample is a model example. Its uninitialized
result on a path with no loop iterations prevents ordinary validation.
The [validated example](FrameEventControls.lean) initializes a result
before the loop, uses a fresh call temporary and writes the answer back
before the next iteration. The helper clears its mutable parameter.

The [comparison](frame_events.sh) builds the observer of the Makoto
interpreter with the compiler named by `MAKOTO_SEED`. Set `S1_RUNS` to a
trusted matching observer to reuse it instead. The eight runs of the former
Rust interpreter matched Lean on the Boolean, statement count and
final mutable referent. A skipped loop took four statements. A direct
return took nine and a conditional return took ten. Lower limits
stopped eight executions at the step bound and four at the depth bound.
The validator also rejected four variants that used the call temporary
after a potentially empty loop.

Run the [simulation replay](frame_simulation.sh) with the same tools as
the frame audit. It reruns the five source readers and checks 44
additional modules with 917 theorem declarations over 43 prerequisites.
To reuse trusted objects from the preceding fresh frame audit, append
`--checked "$work/replay/project/formal/lean/.lake/build/lib/lean"`.
The driver compares each reused module's source with the fresh closure.

```sh
bash formal/lean/audit/S1/frame_simulation.sh --work "$work/simulation" --jobs 2 --events
```

For the [source-value replay](frame_raw.sh), run the following command
with the same Kamotsu and an offline Cargo cache. Omit `--checked` to
rebuild the 84 prerequisite modules. Pass `--runner PATH` to reuse a
frozen `native_kernel_audit` executable from this source revision.

```sh
bash formal/lean/audit/S1/frame_raw.sh --work "$work/raw" --jobs 2 \
  --checked "$work/simulation/lean"
```

The audit checked 1,031 theorem declarations in 38 modules, including
the pinned instance. The [kernel controls](FrameRawCases.lean) test
the two nested-call outcomes, short fuel, arithmetic faults, invalid
array access and a cross-tag comparison. In a separate [executable
comparison](frame_raw_trials.lean.inc), all twelve Rust verdicts and
statement counts matched both Lean drivers. The cases include a wide product, a
two-column cancellation, zero weights, a bad sign and a short row.
This sample checks the implementation on those inputs only.

Append `--passes` to compare the state before each pass. The
[observer](frame_passes.rs.in) runs in a private copy of the Rust
interpreter. It records ticks, active and suspended frames, parameter
counts, pending writebacks, block lengths and positions, loop phases,
slot tags and typed values. It numbers shared allocations by first
appearance and records their strong counts without cloning them.

The [trace proof](FrameVectorTrace.lean) shows that recording leaves
the vector result unchanged. Each successful trace has one row for
each event on its path. The [reader](frame_passes.lean.inc) and
[comparison](frame_passes.sh) require identical rows and compare both
outputs with the independent uninstrumented adapter.

The [row decoder](FrameVectorReadStack.lean) reads the counted
[fields](FrameVectorReadParts.lean) from each Rust row. For every
[checked execution](FrameVectorReadEvents.lean), the row determines
the recorded stack, including all pending transfers and typed slot
contents. An extra suffix is rejected. A matching cursor records
the block length and position or loop phase. The code in a block
still comes from the pinned program.

The [parser proof](FrameVectorReadExact.lean) shows that re-encoding
any successfully decoded row recovers the original words. No proper
prefix or extension of that row is accepted. [Replay](FrameVectorReadReplay.lean)
consumes the supplied Rust observations in order. At each active state
it checks that the decoded row encodes the current stack, then computes
the next state from the pinned program. Returning requires an empty
input. A successful replay uniquely determines the rows, tick count
and answer. Conversely, every successful run from a checked entry with
well-sized arguments has a replay at the same budget.

The [alias proof](FrameVectorReadAliases.lean) shows that two live
slots receive the same sharing index exactly when they hold the same
allocation, including across frames. Injectively renumbering the
shared addresses and transporting the heap contents preserves the
entire row. The proof places no requirement on absolute addresses.

The 12 controls matched all 2,162 rows. Replacing a shared loan's
snapshot with a plain clone preserved every answer and tick count
but changed 371 rows. Replay rejected that trace. With `--release`,
the eleven loop package calls matched all 20,517 rows. The reader rejected every row with
one extra word or its last word removed, 45,358 edits in total.
This checks the recorded fields on these executions. It leaves the general Rust semantics proof open.

The comparison builds `makoto-front` and `makoto-interp` offline in a
private target. Set `FRAME_PASS_DEPS` to reuse trusted Rust libraries
from a matching `target/debug/deps` directory. The two independent
observations are under `passes/controls` and `passes/release` in the
work directory.

For the batch and package theorems, append `--scalar` and supply
checked objects for the scalar imports too. After running
[scalar_host.sh](scalar_host.sh) with `--work "$work/host"`, use

```sh
bash formal/lean/audit/S1/frame_raw.sh --work "$work/full" --jobs 2 --scalar \
  --checked "$work/simulation/lean" --checked "$work/host/lean"
```

The scalar run checked 1,095 declarations across 42 modules,
reusing 258 prerequisites after comparing their sources. Omit both
`--checked` arguments to rebuild the entire import tree.

### Comparing a release with Rust

The [release comparison](frame_raw_compare.lean.inc) takes a nonempty
scalar release and runs the executable replay in Lean. It submits each
transported request to the Rust audit adapter and compares every answer
and statement count. This control is independent of the general kernel
theorem. It does not trace the verifier's own choice of requests.

To reproduce the loop control from the repository root, use the same
Kamotsu executable for the build and verification. The following
example uses an unreviewed local release in a temporary package.
`--release` includes the scalar proof. Use `structured` in place of
`entry` to check the second route.

```sh
s1=formal/lean/audit/S1
work=$(mktemp -d)
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
cp -R "$s1/fixture" "$work/loop"
cp "$s1/entry_loop/main.mkt" "$work/loop/src/main.mkt"
: > "$work/loop/src/main.spec.mkt"
release=$work/loop/target/release
"$KAMOTSU" --package "$work/loop" build --release --unreviewed
"$KAMOTSU" --package "$work/loop" verify --unreviewed "$release/arith.ofuda" "$release/arith"
mkdir "$work/locked"
cp -R "$work/loop/Kamotsu.toml" "$work/loop/Kamotsu.lock" "$work/loop/src" "$work/locked/"
"$KAMOTSU" --package "$work/locked" build --locked --release --unreviewed
locked=$work/locked/target/release
"$KAMOTSU" --package "$work/locked" verify --unreviewed "$locked/arith.ofuda" "$locked/arith"
cmp "$work/loop/Kamotsu.lock" "$work/locked/Kamotsu.lock"
diff -r "$release/" "$locked/"
bash "$s1/frame_raw.sh" --work "$work/compared" --jobs 2 --passes \
  --release entry formal/lean/Makoto/Prelude.lean "$s1/entry_loop/core.json" \
  "$release/arith.ofuda" "$release/arith.evidence"
```

The separate locked build and verification reproduced the original
lock, Ofuda, artifact and six evidence files byte for byte.
Both routes accepted the six original receipts and generated the same
eleven requests. The answers and counts matched Rust on all eleven,
with 635 to 3,085 statements per call and 15,705 in all. Changes to
the Prelude, a Core argument, the Ofuda entry name and an evidence
file failed. Removing a receipt also failed. A changed statement count
failed the comparison. The successful request and response logs are
under `$work/compared/logs/release`.

### Comparing inputs from the Rust verifier

[frame_receipts.sh](frame_receipts.sh) invokes the existing
[Rust test hook](../../../../crates/kamotsu/src/native_proof/audit.rs)
for each released obligation in Ofuda order. The hook regenerates the
Ukehi goals and requires the ordinary native replay to accept the exact
evidence file. It records the typed weight vectors and the cell words,
weight words and column count passed to the interpreter. The reader
also checks that each observation used the pinned kernel Core.

The [input check](FrameReceiptInput.lean) treats these observations
as untrusted. It reconstructs each canonical original direct certificate
from the release identity and observed weights, then compares the bytes
with the named evidence file. The [width proof](FrameReceiptWidth.lean)
derives the sizes of both identities from the checked Ofuda and uses
the wire round trip to recover the decoded certificate. The check
regenerates the signed rows and compares the actual call arguments
after skipping zero-weight rows. It needs no equality assumption on
the external decoder or the internal matrix representation.

[Uniqueness](FrameReceiptUnique.lean) covers every weight, even the
zeros omitted in transport, and every receipt boundary. It preserves
the order of calls for any effectful callback, including a callback
that stops on its first error. The [execution theorem](frame_receipt_execution.lean.inc)
runs the recorded words through the pinned frame interpreter and
derives the typed reports and package correctness. Trust in the Rust
hook as an observation of production behavior remains separate.

The [converse](FrameReceiptCoverage.lean) reconstructs all receipt
groups for every accepted scalar host release. For a trace that passes
the input comparison, host acceptance is equivalent to a successful
return on each submitted call. This holds for any interpreter relation.
The `realization` theorem constructs a unique matching trace for every
successful independent package execution, with identical reports.

The [callback proof](frame_receipt_events.lean.inc) characterizes the
ordered reports directly by source operations. After comparison, each
recorded call is a generated request. A finite accepting path from
any one initial heap determines the statement count uniquely. Replay
recovers that count from every initial heap within the standard budget.
For a separate host release with this trace, it suffices to establish
such a path just for the calls on the trace.

After the loop build above, use the checked scalar frame objects and
the package from that run. The script uses jq for the obligation index.
The [Lean reader](frame_receipt_reader.lean.inc) reads all numbers from
the original Rust JSON and checks word bounds before conversion.

```sh
bash "$s1/frame_receipts.sh" --work "$work/inputs" --checked "$work/compared/lean" \
  --release entry "$work/loop" "$s1/entry_loop/core.json" "$release/arith.ofuda"
```

Use a fresh work directory with `structured` for the second route.
Omit `--checked` to rebuild the scalar frame proofs. By default Cargo
builds the observer and the independent interpreter adapter offline.
Pass `--observer PATH` and `--runner PATH` to reuse a matching Kamotsu
library test binary and `native_kernel_audit` from the same frozen
source revision. The toolchain identity must match the release.

The replay checked 87 theorem declarations across six modules over
273 source-matched prerequisites. Both routes matched all six actual
Rust receipt traces and eleven calls. The independent adapter matched
their verdicts and all 15,705 statements. Ten altered traces failed,
including changed weights, identifiers and arguments, extra or missing
records and swapped receipts. The per-receipt JSON is in
`$work/inputs/logs/observations`.

## Reproduction

For a fresh run use Kamotsu built from this checkout, Rust with the
2024 edition, Lean 4.30.0 and `leanchecker`. Run from the repository
root using a new working directory.

```sh
work=$(mktemp -d)
bash formal/lean/audit/S1/frame_replay.sh --work "$work/replay" --jobs 2
bash formal/lean/audit/S1/frame_replay.sh --archive "$work/replay"
```

The driver snapshots the 168 reviewed source files and its launcher,
then compares them again after execution. These include the Rust files
in Core and the interpreter, the kernel entry point, the 43 proof modules,
the reader packages and their fixtures. The report binds the five reader
logs, proof records and mutation transcript. Each changed proof gets a
fresh temporary directory. The current report SHA-256 is in
[current.sha256](frame_replay/current.sha256).

To verify the original published recording, use the same archive mode.

```sh
bash formal/lean/audit/S1/frame_replay.sh \
  --archive target/services-02/qualification-semantics-20261222/frames
```

The original digest is
`ec933f3323306b8f5da0094b3832aec4dbf6976c78e2a4ab39455b15cd44da99`.
It identifies 80 historical inputs, the normalized driver and four
helper definitions, 25 extraction refusals and five changed proofs.
The historical path reads source bytes from local Git revision
`75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f`.
No archived program runs. Both archive paths check the recorded
hashes, statuses and mutation counts without running Rust or Lean.
Set `FRAME_REPLAY` to a previously checked executable to skip the
local Makoto build as well.

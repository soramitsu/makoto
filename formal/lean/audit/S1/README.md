# Core 0.2 execution and rules 2

[The mixed-control proof](CORE-VC-MIXED.md) derives a unique finite
execution and an ordered trace of all nested calls from accepted
scalar releases. It combines ranked and recursive calls, branching and
nested loops. The [structured entry audit](CORE-VC-STRUCTURED.md)
regenerates the obligations of `main`, including calls that require
a precondition. The [entry proof](CORE-VC-ENTRY.md) also checks actual
caller arguments and terminal slots in a released program.

The [executable scalar verifier](CORE-VC-VERIFIED.md) checks Core and
Ofuda bytes and the named native receipts. It infers the verification
plans and proves execution for accepted scalar tables with a qualified
kernel. The [identity extension](CORE-VC-IDENTITY.md) recomputes the
tagged release digests inside Lean. The [ranked loan audit](nested_loan/BORROW-CHAIN.md) extends the
two nested-slice examples to arbitrary call depth, suspended callers and
non-tail operations. It also checks the 16 ordered statement templates
of one parameterized index family. [The certificate audit](nested_loan/BORROW-CERTIFICATES.md)
checks 96 released receipts for that family. General source correspondence,
control flow with loans, destruction and concurrent ownership remain open.

The [mixed-width procedure audit](CORE-VC.md) checks a syntax-directed
generator on decoded private procedures with mutable locals and nested
branches. Its two release cases transport the proofs of all 21 original
statements into the execution theorem. The [nested-loan audit](NESTED-LOANS.md)
and [program proof](nested_loan/PROGRAM.md) check write-back order,
typing, the two successful programs and three rejected alternatives.
Their reproduction commands are in the linked notes. These audits have
separate checks and share dependencies with the command below.

The [call extension](CORE-VC-CALLS.md) proves correctness across acyclic
tables of mixed-width procedures. The [recursive extension](CORE-VC-REC.md)
adds direct self-calls with lexicographic measures. It proves existence
and uniqueness of the terminal frame and result, including for execution
with entry tests removed. Both extensions check complete inventories and
take raw statement validity as an input to the general result. The
[loop proof](CORE-VC-LOOP.md) covers top-level sequential loops with
branching heads and bodies. The [direct receipt bridge](CORE-VC-NATIVE.md)
derives validity from checked scalar evidence within its supported fragment.

[Package.sound](Package.lean) proves `AllGoals core → Correct core` for
finite tables of interpreted functions and contracts. [Schema.lean](Schema.lean)
projects canonical Core bytes into typed syntax. Thirteen proofs connect programs
from the compiler to the execution model. [Release.lean](Release.lean)
checks an addition family through scheduled execution. [ScalarTable.lean](ScalarTable.lean)
checks whole tables of straight-line arithmetic functions. [FlowRelease.lean](FlowRelease.lean)
checks a countdown loop with a conditional call. [FlowGeneral.lean](FlowGeneral.lean)
proves total correctness for tables of procedures in the supported word
fragment, including a separate accumulator program. [FlowExtended.lean](FlowExtended.lean)
extends that result to early returns, loop jumps and direct recursion with
tuple measures. [MutRelease.lean](MutRelease.lean) covers whole-word
loans through branches, loops, early returns and direct recursion.
[ProjectionRelease.lean](ProjectionRelease.lean) checks two families of
same-root field and range loans. [DynamicRelease.lean](DynamicRelease.lean)
checks element and slice borrows at computed indices.
[ArrayRelease.lean](ArrayRelease.lean) checks variable-length argument
lists with computed endpoints, shared and exclusive loans, copies and moves.
[CrossRelease.lean](CrossRelease.lean) covers mixed slice calls inside
a conditional, a countdown loop and a directly recursive function.
[MultiRelease.lean](MultiRelease.lean) covers repeated calls on two arrays
under nested guards in each of those three forms.
[LinearRelease.lean](LinearRelease.lean)
checks by-value transfers and cleanup of boxed words.
[HeapBridge.lean](HeapBridge.lean) interprets all declared non-environment
heap contracts and checks the direct wrappers in a production package.
This maintainer audit does not raise the assurance stage of a release.
The [field drop audit](#field-drops-at-joins) separately constructs Core
tables and compares the validator with a model of ownership at joins.

## Reproduce

Use the pinned Rust and Lean versions from the repository, Python 3.11 or
newer and the native Linux release tools from the `s1-proofs`
job. Run from the repository root in a frozen source tree with its own
Cargo target directory.

```sh
export RUSTUP_TOOLCHAIN=1.94.1 KAMOTSU_EVIDENCE_CACHE=off LEAN_NUM_THREADS=2
cargo fetch --locked
cargo build --release --locked --offline -p kamotsu
python3 -B formal/lean/tests/check_tokens.py
python3 -B formal/lean/audit/S1/check.py --release --controls --kamotsu target/release/kamotsu
```

`--release` selects the Rust build for the observer. Without `--kamotsu`,
the command still observes the compiler and runs the Lean checks, but skips
native releases. Without `--controls`, it observes the 72 original programs
and skips their source mutations.
Use `--jobs 4` to check independent modules concurrently. The default is
one worker. The maximum is five. Each worker runs Lean and leanchecker,
and dependent modules wait for both to succeed.
The script builds all Lean modules in a new temporary directory, replays each
with `leanchecker` and audits the transitive dependencies of the named
conclusions. The allowed foundations are `propext`, `Classical.choice` and
`Quot.sound`. No installed Makoto compiler depends on this audit.

The [Apple ARM64 run](../../../../docs/native-proof-tasks.md#combined-apple-arm64-qualification-on-2026-12-20)
with controls and a frozen compiler checked 284 modules and 1,685
conclusions, including 74 verified release variants and 127 refusals.
The storage, loan and task drivers use overlapping modules and report
their results separately.

## Proof structure

* [Control](Control.lean) defines execution independently of the conditions
  being proved. A finite prefix may stop inside an unbounded computation.
  It retains every reached assertion and invariant. [Rules](Rules.lean)
  and [Soundness](Soundness.lean) prove safety for all such observations.
  Total functions additionally have a well-founded termination tree covering
  every successor and at least one complete return. Recursive calls and
  loops use separate orders. The proof has no fuel cutoff.
* [Generator](Generator.lean) emits a finite list of guarded predicates and
  a relation to fresh output states. `Forward.exact_wp` proves equivalence to
  the structural verification condition for every command and continuation.
  [Join](Join.lean) and [Cuts](Cuts.lean) justify version allocation, guarded
  branch facts, unaffected locals, loop initialization and pre-head reasoning.
  [Binders](Binders.lean) proves that sorting and deduplicating surviving
  declarations preserves the common prefix and resolves occurrences by
  identity. The checker rejects inconsistent reuse and out-of-scope versions.
  [Masks](Masks.lean) derives the initialization intersection from execution
  under supplied primitive and call effects. It handles nested exits and
  shows why one round of intersection suffices. The proofs require the
  incoming branch guards, storage effects and slice preservation.
  [Examples](Examples.lean) includes nondecreasing recursion, nested exits and
  a bad assertion before divergence.
* [Expressions](Expressions.lean) relates typed expression domains to unique
  evaluations. [Defined](Defined.lean) checks ordered clauses and arbitrary
  well-formed outcomes. [Ghost](Ghost.lean) checks scoped proofs, guarded
  quantifiers and an empty ledger. [Refinement](Refinement.lean) checks
  implementation requirements and trait guarantees and proves publication
  preserves correctness. Operators, domains and prior lemma proofs are
  supplied at the interpreted level.
* [Words](Words.lean), [Values](Values.lean), [Instructions](Instructions.lean)
  and [Switch](Switch.lean) cover local execution, first-match binding and
  moves. [Loans](Loans.lean) checks snapshots and ordered write-backs,
  including two disjoint terminal ranges. [Heap](Heap.lean) models 17
  non-environment operations. Eleven have declarations in
  `std/intrinsics.spec.mkt`. The [contract proof](#heap-contracts-and-direct-calls)
  checks all eleven against the typed Core clauses. [Allocations](Allocations.lean) connects
  reservation and append to the control proof for every oracle stream.
  [Environment](Environment.lean) covers capture and snapshot lookup,
  including a short destination, malformed records and a changing host.
  The model uses the signed 64-bit slice extent bound.
* [Effects](Effects.lean) proves caller storage confinement and preservation of
  the input stream and output prefixes for every observation, given checked
  primitive transitions, loan boundaries and grants. [Host](Host.lean)
  proves that the guarded write and result facts characterize the permitted
  replies. The caller owes no host precondition. The adapter supplies the
  H4 argument tuple. The [host table check](host_table.py) compares all 51
  Rust signatures, return types and effects with the 50 standard declarations
  and the built-in wipe rule. Lean compares the extracted status and window
  shapes to its table for every record. The stat operations write a 64-byte
  metadata window on success. Those bytes can change between calls. The
  signal wait accepts only 2, 3 or 15 on success. The controls change 13
  declarations and seven Rust records individually. Four changed shapes
  still parse, and Lean checks that they disagree with the model.
* [Tasks](Tasks.lean) defines the task and cell tables and scheduling relation.
  [Stacks](Stacks.lean) proves safety for arbitrary interleavings of
  resumable calls, branches and loops under a compatible primitive driver.
  The entry postcondition retains its original input. A join can use the
  worker result type and refinement. [Locks](Locks.lean) covers a total
  callee under a mutex and wrapping atomic addition. [Spawn](Spawn.lean)
  proves both allocation outcomes reachable and excludes other results.
  [Sync](Sync.lean) checks the remaining scheduler calls including permit
  consumption and cancellation. It simulates each returning call with a
  fresh reply. The draft-only `runtime_workers` contract is rejected.
  Progress needs valid handles and a nonwaiting action. No fairness or
  termination guarantee applies to the scheduler.
* [Package](Package.lean) enumerates each callable index once. The table
  carries proofs of index coverage and agreement between body contracts
  and declarations. The theorem yields declaration safety, correctness of
  execution under implementation and trait contracts, effect confinement
  for checked policies and scheduled safety for compatible drivers.

## Decoding production packages

[SchemaSyntax](SchemaSyntax.lean) represents the serialized declaration,
type, executable, specification and ghost tables. The [reader](Schema.lean)
requires exact reconstruction with every field and span. The projection
theorem uses the injectivity of [CoreBytes](../../../native/windows/CoreBytes.lean).
The reader checks the entry and example callee indices, and requires distinct,
in-bounds parameter slots. A recursive family has a depth budget of 128.
The reader rejects unknown fields, duplicate keys and noncanonical defaults.
The validator still supplies typing, ownership and full scope checks.
The [corpus check](SchemaCorpus.lean) exercises the same decoder in the
Lean VM on eight digest-pinned Core files, including the Norito golden.
Their 228 function records, 95 specification functions and seven lemmas
measure syntax coverage only. The kernel checks the individual release proofs
separately.

### Heap contracts and direct calls

With the prerequisites above, select the heap proof and its controls alone.

```sh
python3 -B formal/lean/audit/S1/check.py --release --jobs 3 --heap-only \
  --kamotsu target/release/kamotsu
```

[HeapRecords](HeapRecords.lean) constructs the generic Core declarations
in `std/intrinsics.spec.mkt`. Each record specifies the exact parameter
types, modes, local slots, result, effects, clause origins, option binders
and typed expressions. [HeapEval](HeapEval.lean) evaluates the expressions
on the entry snapshot, returned mutable roots and result. It checks the
bounds of every index, update and subrange. The second write in a swap
reads the entry slice. Reservation uses mathematical addition even when
the sum would exceed the addressable range. An invalid guard or undefined
selected arm fails the interpreted clause. The interpreter handles the
closed fragment of these records with a depth budget of twelve.

[HeapProof](HeapProof.lean) proves two equivalences for arbitrary
element values and every recognized declaration. The input formation
requirements and interpreted preconditions are equivalent to `Heap.Pre`.
On this domain, the typed well-formed replies satisfying the interpreted
postconditions are precisely the replies in `Heap.Post`. A successful
reservation gives a lower bound on capacity. A refusal preserves both
contents and capacity. Neither the allocation oracle nor its position is
visible to the continuation. [HeapBridge](HeapBridge.lean) transfers the
equivalences to the control rule for every continuation, proves execution
for every oracle and accounts for the writes to distinct whole roots.

The [fixture](heap/main.mkt) has eleven private wrappers instantiated at
`u8`. The [observer](heap_cases.py) checks the 37,892 canonical Core bytes
with digest `sha256:2baf3f6663af905dd50446c3972f99995bc3f354924e72e747d9c91a822b1258`.
The kernel decodes the full table and checks each direct call target,
forwarded argument order and modes, result slot and copy or move at
return. It compares the complete intrinsic record with the generic
declaration and the interpreted inline entry clauses with the callee
preconditions. For any decoded table of those bytes, the resulting
theorem identifies the call and its heap transition on every admitted
input. The observer pins the original terms and emitted statements
before elaboration. Lean proves all five precondition statements. The
release check independently verifies the ordinary and locked builds.

Removing all five guards reopens the push, removal, extension and both
swap preconditions. Lean checks a counterexample to each emitted statement.
The [semantic controls](HeapControls.lean) also reject a full push, a
wrapped reservation, capacity growth on failure, a read after overwrite
in a swap, a dropped suffix and a changed allocation payload. The
failure arm of allocation remains possible. An additional source edit
calls `mem_swap`, `vec_insert`, `vec_pop`, `vec_reverse`, `vec_swap_remove`
and `vec_truncate`. Core validation accepts these six operations, which
have value semantics and no declared contracts. Rules 2 refuse every
one with `U0007` and name its actual caller.

The proof takes element formation, layouts, ownership and the Copy
bound for extension from the checked program. The wrapper argument
adapter covers direct root arguments and simple returns. General
argument evaluation, projected loans, the Rust symbolic executor,
destructors, allocator internals and the generated C implementation
remain outside this correspondence.

### Vector reservation and storage

This is a separate replay from the main audit and `--heap-only`. Use
the same toolchain and observer prerequisites as for the direct calls.

```sh
python3 -B formal/lean/audit/S1/reserve_storage.py --release --jobs 1 \
  --kamotsu target/release/kamotsu
```

With the controls below, the driver replays 28 modules and checks the
assumptions of 74 conclusions.

[HeapReserve](HeapReserve.lean) relates the S1 transition to the
[64-bit growth plan](../NativeProof/WideReserve.lean). It checks the
exact capacity, success flag and allocator cursor against the typed
Core declaration. Applicable inputs have machine-word lengths, counts
and capacities, a nonzero stride and an ordered header. A reservation
already covered by spare capacity consumes no oracle entry. A size
refusal also consumes none. An allocator refusal consumes one.

[HeapStorage](HeapStorage.lean) relates live values to the process
helper's byte block. Success copies the whole old allocation including
spare capacity, and the process model zeroes the new tail. The
[history proof](HeapLifetime.lean) handles arbitrary lists of requests
without resetting the cursor. A successful replacement invalidates the
old generation permanently. A refusal leaves the block, identity and
capacity unchanged. A final release removes all permissions.
[Readback](HeapReadback.lean) recovers every element and its accessible
byte range under an explicit fixed-width encoding condition. The
concrete `u8` version discharges that condition.

[HeapSequence](HeapSequence.lean) uses the [decoded reserve site](ReserveSite.lean.inc)
at wrapper 6 of the 37,892-byte Core fixture. The same declaration and
wrapper requirements apply at every position of each request sequence.
The proof accepts repeated pointer bits in the abstract model to check
that they cannot revive a stale generation. The process helper allocates
a distinct block before freeing a nonempty one. Other controls include
refusal followed by a successful retry, overflow and a zero-capacity
sentinel.

[HeapOwners](HeapOwners.lean) combines vectors with separate element
types, layouts and immutable contents. Reserve and release events are
atomic, sharing one oracle and cursor. The initial live blocks must
be valid and disjoint. Each grant supplies a non-null address with
exclusive end at most `2^64`. Its full range must be fresh before the
old block is freed, including all spare capacity. Denials, requests
already covered and arithmetic refusals need no candidate address.

For any permitted history the proof maintains disjoint physical ranges,
exclusive logical access to each byte and readback under the fixed-width
premise. Permissions bind the owner, generation and offset to the actual
64-bit address sum. Release retires the owner permanently.
[Controls](HeapOwnersControls.lean) reject self-overlap, a collision
in another owner's spare capacity and an address wrap. A six-event
history reuses both the numerical address and generation under a
different owner without restoring the old permission.

The model assumes fresh allocator replies and atomic events. It leaves
initialization of spare elements, alignment, enforcement of permissions
by raw pointers, destructor behavior, concurrent accesses and the C
implementation of allocation, copy and free open.
The zeroed-tail argument applies to the process helper
in [tasks.rs](../../../../crates/makoto-cgen/src/tasks.rs). The library
and scheduler have distinct reallocation paths.

### Checked addition and scheduled execution

[production.rs](production.rs) observes the checked program, its canonical
bytes, and every raw obligation and emitted statement. Binder occurrences
are indexed by position. [Production](Production.lean) recovers the two
operand slots and bound and checks the whole declaration and statement
shape, apart from source spans. The spans still contribute to the original
bytes. [CoreBytes](../../../native/windows/CoreBytes.lean) proves uniqueness
of the projection. [Interpreted](Interpreted.lean), [Addition](Addition.lean)
and [Table](Table.lean) connect the raw terms to expression evaluation,
actual frame execution, and the package generator. [Scheduled](Scheduled.lean)
constructs a terminating schedule and proves the only possible return.
The proof ranges over every admitted pair of unsigned 32-bit inputs.

| Source observed with controls | Native result | Independent check |
| --- | --- | --- |
| `x + y`, bound 4294967295 | 8/8 | Correct and terminating |
| `y + x`, same bound | 8/8 | Correct and terminating |
| `x + x`, same bound | 6/8 | Overflow and false result |
| `x + y`, bound 4294967296 | 7/8 | Overflow |

The eight obligations are the symbolic overflow and postcondition checks
and six obligations from the positive and negative examples. Both successful
cases build twice in fresh package copies using one immutable tool. The
second build uses the first lock. Each independent verification runs with
the evidence cache disabled and Lean off the tool path. The script compares
the full lock and publication bytes. Both failures must report the exact
open obligation IDs and leave no release. Changed inventories, hypotheses,
binders, clauses and extra functions also have rejection tests.

### Tables of checked arithmetic functions

[Scalar](Scalar.lean) proves the obligation rule by induction over any
number of checked unsigned 32-bit additions, subtractions and multiplications.
An operand must refer to an input or an earlier temporary. Overflow must be
discharged before the result equation and bounds enter the context.
The proof extends the valuation, preserves every earlier fact and executes
the corresponding Core instruction. The returned value satisfies the
specified arithmetic expression for every admitted input.

[ScalarTable](ScalarTable.lean) reads each function and contract from the
decoded table, preserving its index. It supports immutable word arguments,
consecutive temporary destinations, a final copy return and one result
equation. Premises may compare arithmetic expressions by equality or
non-strict upper bound. It supports a unit entry point, unused print
declarations and sealed positive and negative examples. Unsupported
functions or expressions reject the whole projection. The theorem
`Straight.from_bytes` requires the exact rules version, ordered goals and
rendered statements and a proof of every raw goal. It proves correctness
for every accepted decoding of those bytes.

The [fixture](scalar/main.mkt) and [specifications](scalar/main.spec.mkt)
produce 14,126 bytes and 33 goals. Nine cover the four function bodies and
24 cover their eight examples. Lean proves the observed raw goals without
trusting the search results. The native verifier independently accepts the
release and its locked rebuild. Reusing the second input in place of the
third in `combine` changes the reconstructed inventory. Lean refutes the
second overflow goal. Native release also rejects the postcondition.

### Countdown loop with a conditional call

In the [flow fixture](flow/main.mkt), `drain` calls `prev` when its counter
exceeds one and otherwise resets it to zero. [FlowDecode](FlowDecode.lean)
recovers the table from Core. [FlowGen](FlowGen.lean) reconstructs the
ordered goals, including Boolean branch conditions and the fresh call result.
The seven checks cover subtraction overflow, both postconditions, invariant
entry and preservation, termination and the call precondition.

[FlowExec](FlowExec.lean) interprets private, pure procedures with word
parameters and results, Boolean or word slots, and checked calls.
The unit entry point cannot be called. [FlowTerms](FlowTerms.lean) checks
the sorts and positions of occurrences. The printer preserves line endings,
and `Inventory.rendered` proves that joining the checked lines recovers
every statement. [FlowTrace](FlowTrace.lean) recovers each procedure's
goals from the site-sorted inventory. Validity passes back through sequences,
both arms, the head and body of a loop, and calls.

The general theorem composes the following steps.

* [FlowScope](FlowScope.lean) checks both arms even if one is unreachable.
  [FlowJoin](FlowJoin.lean) reindexes the right arm's declarations, drops
  one-sided definitions and checks the equations selecting the final
  versions. The [link to decoded procedures](FlowLink.lean) checks statement
  sites and uses the evaluated guard to select the reached arm.
  [FlowCompose](FlowCompose.lean) obtains its output valuation by applying
  the induction hypothesis to that arm.
* [FlowFrame](FlowFrame.lean) derives initialization, frame preservation
  and slot typing for resumed executions. [FlowCut](FlowCut.lean) keeps
  the old binder values and refreshes the initialized, written slots.
  [FlowLoop](FlowLoop.lean) uses preservation before descent and checks
  the saved measure against the old valuation. [FlowIteration](FlowIteration.lean)
  proves the invariant at the first head and after each reached back edge.
  On the false edge it keeps the state after the test, including any
  assignments made in the loop head.
* [FlowCall](FlowCall.lean) substitutes arguments in formal order, derives
  the callee's precondition from the incoming facts and extends the valuation
  for every result allowed by its postcondition.

[FlowRelease](FlowRelease.lean) compares the raw goals and the lines of
each printed statement. For the [countdown family](FlowFamily.lean) with
bounded constants, `Bridge.generated_iff` proves that validity of the
matching inventory is equivalent to the forward conditions. For the
observed bytes, Lean proves termination and a unique result of zero for
every seed from 0 through 100.

The [controls](flow_controls.py) include a second valid program. It
subtracts two, requires an input greater than one and changes the result
contract accordingly. The negative cases change the call argument, reset value,
exit test, subtraction or input bounds. Lean exhibits a counterexample for
each of nine false goals across eight changed programs. The native release
check requires exactly those goals to remain open.

| Source edit | Open obligation |
| --- | --- |
| Pass zero to `prev` | Call precondition |
| Strengthen the precondition of `prev` from `x > 0` to `x > 2` | Call precondition |
| Reset to one | Termination |
| Reset to 101 | Invariant preservation |
| Stop the loop at one | Caller postcondition |
| Subtract zero | Callee postcondition |
| Allow seed 101 | Invariant entry |
| Subtract two under the original contract | Overflow and callee postcondition |

### General control flow over private word procedures

[FlowGeneral](FlowGeneral.lean) proves `Total.released` for any table
projected from canonical bytes by `decodeFlow`. It requires the executable
[static checks](FlowStatic.lean), successful reconstruction of the full
inventory, and validity of every raw goal. [FlowEntry](FlowEntry.lean)
constructs the first valuation from admitted arguments. [FlowSteps](FlowSteps.lean)
checks each read, write, assertion and return. [FlowTriple](FlowTriple.lean)
composes execution proofs covering every finite prefix and termination.
Structural induction covers nested statements. Induction on the call
graph supplies the actual execution of each callee. The result covers all
procedures, including those never reached from the empty unit entry point.

The original generator permits unsigned 32-bit value arguments and results, checked
addition, subtraction and multiplication, comparisons, assignments,
assertions, conditional branches, loops ranked by a register and calls along
an acyclic graph. Both arms must return or both must fall through.
Loops have a normal head and a normal back edge. Contracts read parameters
and the result, with mathematical arithmetic and conjunction. Calls cannot
overwrite the parameters used for the entry snapshot.

The [accumulator](accumulate/main.mkt) has a two-argument callee and two
modified loop variables. Its [audit](accumulator.py) derives the table
directly from the observed Core bytes. It checks all nine goals and proves
that every unsigned 32-bit input terminates with that same value. Changing
the increment in the call from one to zero violates preservation at seed
two. The control checks the changed inventory and rejects reuse of the old
one. The countdown uses the same general theorem as well as its separate
equivalence proof.

### Early returns, loop jumps and recursion

[Extended.released](FlowExtended.lean) requires a successful projection,
checked procedure interfaces, an exact match to the ordered raw goals and
printed statements, and validity of every goal. It proves total correctness
for every procedure in the decoded table. The [compiler](FlowCompile.lean)
checks each statement it visits. It recovers the obligations even on
paths that no concrete input takes. The countdown and accumulator replay
under both generators.

* [FlowEdges](FlowEdges.lean) separates normal completion, return, break
  and continue. [FlowBranches](FlowBranches.lean) retains the guard and
  guarded facts of a single surviving arm. A returned value satisfies the
  procedure postcondition at its own site. Only normal paths reach the
  next statement.
* [FlowJumps](FlowJumps.lean) checks preservation and descent at each
  continue and at ordinary fallthrough. [FlowRounds](FlowRounds.lean)
  relates each jump to the saved measure and invariant of its target.
  An outward jump crosses one loop boundary at a time. A head with no
  normal completion skips the condition and body.
* [FlowExits](FlowExits.lean) numbers the false edge zero and breaks in
  site order. It reconstructs surviving declarations in allocation order,
  deduplicates shared versions and reindexes each edge. An execution of
  the selected edge supplies a valuation for the joined path.
* [FlowCore](FlowCore.lean) computes candidate procedure priorities.
  [FlowDecode](FlowDecode.lean) checks every distinct callee has lower
  priority, including forward references. `Extended.acyclic` rules out
  cycles between distinct procedures. [FlowRecursion](FlowRecursion.lean)
  substitutes actual arguments in the callee's measure and compares it
  with the caller's entry snapshot. The same tuple order governs loop
  edges and recursive calls.

The [production checks](extended.py) prove termination and result zero for
every unsigned 32-bit input of each procedure in the first column. Each
edit changes the expected rows, admits a checked counterexample to one
goal and prevents reuse of the original inventory.

| Procedure | Goals | Checked edits |
| --- | ---: | --- |
| [descend](extended/rec.mkt) | 4 | Wrong base result, stationary call, negative starting measure |
| [drain](extended/jump.mkt) | 5 | Stationary continue, wrong break result, negative starting measure |
| [clear](extended/nested.mkt) | 9 | Wrong else result, stalled outer continue, wrong outer break |
| [reset](extended/order.mkt) | 2 | Wrong value on the arm that reaches the second break |
| [begin](extended/forward.mkt) | 11 | Forward call violating the helper's precondition |

For `begin` the helper has a positive-input precondition. The proof of
the caller covers zero as well. In `reset`, the first version allocated
inside the branch reaches the second break. Interchanging allocation
order and break order changes the observed inventory.

### Tuple measures

[FlowTuple](FlowTuple.lean) proves well-foundedness for every fixed
finite list of expressions. At the first differing position the old
integer must be nonnegative and the new integer strictly smaller.
All earlier values must be exactly equal, even when negative. All
later values may reset. For example, `(1, 0) → (0, 100)` is admissible.
A final descent from zero to a negative number is also admissible.
Mapping integers to `max(0, m + 1)` justifies the strict step at one
position. Using that mapping to test prefix equality would identify
distinct negative values.

`Tuple.descent_spec` relates the right-associated disjunction emitted
for the full list to this order. Empty and mismatched tuples cannot
prove a descent. Decoding checks every component, including in a
loop whose only exit is a break. [FlowLoop](FlowLoop.lean) keeps the
saved tuple stable across later allocations. [FlowRecursion](FlowRecursion.lean)
reads the original entry parameters for every recursive comparison.

The [tuple audit](tuple_cases.py) proves termination and result zero on
the full input domains. Each edit leaves one false termination claim.

| Procedure | Goals | Checked edits |
| --- | ---: | --- |
| [descend](tuple/pair.mkt) | 7 | Stationary second component, larger first component, reset without descent |
| [drain](tuple/chain.mkt) | 11 | Unequal negative prefix, descent from a negative value, stationary fallthrough |

### Whole-word loans and mutable parameters

[Mutable.released](MutRelease.lean) proves total correctness for every
procedure in a matching table, including procedures unreachable from
`main`. [MutDecode](MutDecode.lean) checks private procedures with `u32`
value, shared and exclusive parameters, unit or word results, checked
arithmetic, assignments, assertions, comparisons, branches, ranked loops
and direct calls. It checks actual modes, live slots and writable roots.
When both arms continue, only their common initialized locals survive.
When one arm returns or jumps, the other determines the live slots.
Call destinations require a unique initializer across all paths.
Only a loop body can be a jump target. A branch cannot jump back into
the loop whose guard it is computing.

* [Owned](Owned.lean) allows repeated shared readers. An exclusive root
  must be distinct from the destination and from every other argument,
  including copies. [OwnedTransfer](OwnedTransfer.lean) takes the lent
  slots out of the caller, restores them from their formal positions and
  clears those positions in the returned frame. `Mutable.loan_return`
  connects this operation to every returning execution of an admitted
  call at a decoded site. Its premises include initialized actuals and
  the callee precondition. [MutCall](MutCall.lean) establishes those
  premises from the symbolic path and the emitted precondition goals.
* [MutPath](MutPath.lean) keeps the entry bindings for `old` distinct
  from current versions. [MutStore](MutStore.lean) checks the right
  side and any overflow obligation before installing a fresh version.
* [MutBindings](MutBindings.lean) introduces an optional result and
  one final value per exclusive formal. The names count only the
  mutable arguments. [MutLinks](MutLinks.lean) allocates caller versions
  in local-id order, substitutes the callee postconditions and relates
  each new version to its matching returned value in formal order.
  The destination equation comes last.
* [MutOrder](MutOrder.lean) orders distinct callees by a checked graph
  priority. Direct recursion uses lexicographic descent from the
  procedure entry arguments. The decoder requires a measure exactly
  when a procedure calls itself. A call after a write uses the current
  actuals to evaluate the callee's measure and preconditions.
* [MutCompile](MutCompile.lean) checks each leaf's declaration prefix
  and scope before composing paths. [MutBranch](MutBranch.lean) reuses
  the value-parameter join, including paths with no surviving arm.
  [MutEdges](MutEdges.lean) carries the caller's frame along every exit.
  [MutJumps](MutJumps.lean) checks the postconditions at each return,
  using the original entry bindings even after a recursive reborrow.
* [MutLeaf](MutLeaf.lean) marks the result and each exclusive argument of
  a call, including calls with no result. [MutLoop](MutLoop.lean) gives
  fresh symbols to every marked live slot at the loop cut. It proves
  preservation and descent on normal back edges and targeted continues.
  A break carries the state after writeback to the exit join of its
  target loop. The execution proof keeps untouched slots stable.

The [mutable audit](mutable_cases.py) and [control cases](control_cases.py)
derive the result and final parameters for every admitted input of each
caller.

| Caller | Goals | Verified behavior | Checked edits |
| --- | ---: | --- | --- |
| [twice](mutable/swap.mkt) | 6 | Two swaps restore both words and return the original second word | Overwritten temporary, wrong entry value, reversed second call |
| [update](mutable/mixed.mkt) | 8 | A unit helper writes two roots in reverse slot order and preserves its shared argument | Overflow boundary, wrong argument, wrong writeback |
| [clear](mutable/ahead.mkt) | 4 | A later procedure clears a local between two assertions and preserves the input | Incorrect assertion before or after the call |
| [choose](control/branch.mkt) | 3 | Either arm sets the exclusive root to the original shared input and returns it | Wrong write in either arm |
| [drain](control/loop.mkt) | 13 | A unit call transfers one unit per iteration between two roots and preserves the sum | Weaker writeback contract, growing measure, excessive precondition |
| [descend](control/recursion.mkt) | 4 | A recursive reborrow clears the word and returns zero | Stalled recursion, wrong base case, underflow |
| [reach](control/combined.mkt) | 11 | A loop selects a recursive helper or a decrement, reaches the shared lower bound and returns the original input | Lost entry value, stalled branch |
| [clear](control/early.mkt) | 6 | The recursive arm returns the result of the reborrow immediately and the base path returns the cleared root | Wrong early result or base case |
| [reset](control/jump.mkt) | 7 | A unit call updates the word before a labeled continue or break, leaving and returning zero | Stalled continue, wrong break value |
| [nested reset](control/deep.mkt) | 10 | Updates in the inner loop reach the outer loop's back edge or exit | Stalled outer continue, wrong outer break value |

With `--controls`, the [loan matrix](loan_matrix.py) enumerates all
729 ordered triples of value, shared and exclusive arguments over
three mutable word slots. Lean checks the expected verdict of every
triple. With `--kamotsu` each triple is also checked in a fresh source
package. The compiler must accept 402 lists and diagnose the other
327 with `E0652`. These checks precede any contract proof and are
counted separately from false obligations.

## Field and range loans

[ProjectionDecode](ProjectionDecode.lean) checks two complete function
tables. Each contains the five built-ins, a helper named `put`, a caller
named `fill` and an empty entry point. The decoder fixes the signatures
and instruction sequence and reads the literal arguments, stores and
contract values. [ProjectionGoals](ProjectionGoals.lean) constructs the
ordered conditions. [ProjectionTerms](ProjectionTerms.lean) interprets
the typed expressions and [ProjectionPrint](ProjectionPrint.lean) checks
the binder scopes and printed statements. The [observer](production.rs)
exports the raw terms before proof search. The [comparison](projection_cases.py)
also checks the definitions, statement digests and changed rows.

* For [fields](projection/fields.mkt), the helper receives the two
  `u32` fields of one pair. [Fields.iff_safe](ProjectionProof.lean)
  proves that all four goals hold exactly when both stores agree with
  the helper and caller postconditions. The controls change each store
  and one caller postcondition. Borrowing the same field twice fails
  separately with `E0660`.
* For [ranges](projection/ranges.mkt), the helper receives two mutable
  slices of one fixed byte array of length at most 65,535. The
  [proof](ProjectionRangeProof.lean) characterizes all ten goals.
  Since each helper precondition guarantees only a nonempty slice,
  only index zero is safe for every admitted input. The caller must
  supply two nonempty, disjoint, in-bounds windows in either order and
  promise the actual array length. Seven edits test both indices,
  overlap, an empty window, an excessive endpoint, reversed endpoints
  and a false length.

[Projection.released](ProjectionRelease.lean) applies these equivalences
to the observed inventory and canonical Core. [Execution](ProjectionExec.lean)
checks both snapshots, the helper stores and both writeback orders.
The range caller's contract promises only the length. The execution
theorem also identifies the two written bytes and proves that every
other element is unchanged. For each edit Lean checks a concrete
counterexample to the exact row reported open by the native release
test. It also proves that the original inventory cannot match the
changed program.

The [field](ProjectedFields.lean) and [range](ProjectedRanges.lean)
lemmas operate on frames independently of these two table shapes. They
cover paths through records, boxes and indexed elements, and restoration
of two disjoint slices. [Controls](ProjectionControls.lean) exercise
nested paths, conflicts and malformed ranges.

## Moves and drops

[LinearDecode](LinearDecode.lean) reads private by-value procedures
over `Box<u32>` and words. Each admitted procedure yields a word
program for the payloads and a plan for the owned slots. The decoder
checks moves at the original argument positions, unboxing, drops,
return values and the destination of a call. [LinearSlots](LinearSlots.lean)
proves that each successful transfer consumes live owners and installs
results in vacant slots. [LinearFrame](LinearFrame.lean) relates the
primitive transfers to the frame operations.

[LinearFlow](LinearFlow.lean) checks both arms, loop back edges, jumps
and returns. [Linear.released](LinearRelease.lean) proves total
correctness of the word program for a valid matching inventory and a
separate ownership result for the same decoded table. Every finite
path through a checked plan can pause at a cut or return with no live
owned slots. The ownership result allows arbitrary callee result
payloads. It does not prove a heap implementation of a destructor.

The [release cases](linear_cases.py) cover an [early return](linear/split.mkt)
with forwarding and discard, a [loop](linear/cycle.mkt) swapping two
boxes, and a [recursive call](linear/recursion.mkt) with reversed
arguments and cleanup before reassignment. Seven goals pass. Six edits
have checked counterexamples to the indicated rows. Three uses after
move fail with `E0650` and a repeated argument fails with `E0652`.
Separate decoded controls reject copies of boxes, double drops,
missing cleanup, overwriting live owners and inconsistent transfers
at joins.

### Field drops at joins

Run the focused proof and validator comparison from the repository root.

```sh
export RUSTUP_TOOLCHAIN=1.94.1 LEAN_NUM_THREADS=2 CARGO_INCREMENTAL=0
python3 -B formal/lean/audit/S1/check.py --release --drops-only
cargo test --locked --offline -p makoto-validate
```

The [validator](../../../../crates/makoto-validate/src/validate.rs)
records a hole when a field is dropped. A hole on either incoming path
blocks an overlapping read or drop. Replacing an owner requires a hole
on every incoming path. If every child might have been dropped but some
child can still be live, the parent might still owe a destructor.
The [regressions](../../../../crates/makoto-validate/src/validate/profile_02.rs)
exercise early returns, nested conditionals, a loop break, and two
branches that release opposite fields before releasing the tail.

For a `#[linear]` struct, dropping the last affine field leaves the
wrapper's own [move obligation](../../../../kotowari/03-core.md) in
force. The validator tests reject both a return and a whole-wrapper
overwrite after such a drop. They accept `Unpack(Move x)` for a
single-field wrapper and replacement of a dropped field when a sibling
remains initialized.

[DropLinear](DropLinear.lean) records a separate obligation at the
wrapper's path. The proof follows any incoming path without a move
through field drops, valid replacements, parent normalization and
joins. The wrapper remains live even if the other branch moved it.
The validator must then reject a return that abandons the wrapper
and an overwrite of either the wrapper or any ancestor. Two
counterexamples show how the old rule could accept both operations
after the final field was dropped. The positive control transfers
the whole aggregate.

[DropJoins](DropJoins.lean) proves the union and intersection rules for
arbitrary field paths, including folding child holes into a parent.
[DropActions](DropActions.lean) tracks the number of installations and
releases at each owned leaf. [DropFlow](DropFlow.lean) derives the S1
verification conditions using a separate summary for each continuation.
For any checked body, every finite execution prefix avoids an ownership
fault. At return, each owned leaf has as many releases as installations
and each borrowed leaf retains exactly one live value. The
[nested loop](DropRounds.lean) replaces a vector and continues to the
outer loop, or breaks out of both. The loop rule requires a checked
back edge and makes no termination claim.

[DropFrames](DropFrames.lean) relates a leaf operation to `dropPlace`
and `assign` given its focused frame and alignment. For arbitrary
contents of the three byte vectors, it also proves that the sibling
of the released field remains readable after the tail is released.
Dropping this last vector clears the root.

The [probe](drop_matrix.rs) enumerates eight drop sets in each arm
and eight continuations in each of two modes. One mode drops the
remaining vectors and returns. The other replaces the missing owners
of a mutable reference before return. All 1,024 verdicts agree with
[DropCases](DropCases.lean). The validator accepts 16 and reports
`E0923` on every refusal. A write inside a dropped pair also reports
`E0904`. The kernel also checks the two previously missed executions.
One returns with a live vector and the other overwrites an owner on
the path with no drop. The full `--controls` run includes this comparison.

The same probe compares another 80 Core programs with the linear
wrapper model. These exercise direct and nested owners, a surviving
sibling in either struct, conditional unpacking, forwarding, and
whole or projected replacement. The validator accepts 7 and rejects
73. Of the refusals, 70 report `E0923`, 15 report `E0904`, and 12
report both. The focused audit checks 50 named conclusions and
all 1,104 validator verdicts.

The model assumes a complete layout of field leaves and declared
linear obligations, valid incoming owners and the classification
of moves and affine drops. A move transfers ownership out of the
tracked place. The linear probe treats unpacking followed by dropping
the payload as one transfer. It counts replacement payloads as incoming
owners. It does not track where their storage was allocated. The
proof does not derive the layout, frame alignment, or the analysis
of arbitrary Core programs from the Rust implementation. The observer
checks a finite family of hand-built Core tables. It generates no
source release or new Ukehi obligations.

## Dynamic array loans

The [six fixtures](dynamic_cases.py) pair each control form with an
element loan and a slice loan. The slice starts at the computed index
and ends at a literal upper bound. The helper writes a literal byte
at the borrowed element or at the first position of the slice.

| Control form | Element goals | Slice goals | Written positions |
| --- | ---: | ---: | --- |
| Guarded branch | [1](dynamic/branch.mkt) | [4](dynamic/window.mkt) | The input index when the guard succeeds |
| Countdown loop | [5](dynamic/loop.mkt) | [8](dynamic/windows.mkt) | Every index below the initial count |
| Recursive call | [4](dynamic/recursion.mkt) | [7](dynamic/descent.mkt) | Every index below the initial count |

[DynamicDecode](DynamicDecode.lean) reads the array length, store value,
loan mode and control form. [DynamicRules](DynamicRules.lean) relates
validity of the ordered rows to the bounds and descent conditions.
[DynamicTotal](DynamicTotal.lean) specifies execution on a readable array
of the decoded length with a `usize` input. The countdown forms require
the input to be at most the declared limit. For every fuel value above
the input, the frame interpreter returns the same state and preserves
the length and every position outside the writes. Twelve source edits
each leave one goal open. Lean checks a counterexample and excludes
reuse of the original inventory.

For a slice, the helper precondition guarantees only that its input is
nonempty. Testing a one-byte input forces the helper's store index to
zero. For the countdowns, starting at one rules out subtracting more
than one. [DynamicAccess](DynamicAccess.lean) constructs the checked
offsets, returned loan and resulting array for the last possible index.
This supplies the premises of the termination row even if the proposed
decrement is zero. The loop proof uses the invariant bound at that point,
which can differ from the input limit.

The general [frame theorem](DynamicFrame.lean) applies to successful
`S1.Run` derivations with present frames. Each reached call selects its
loans from the current frame. Primitives must preserve a failed frame
or fail themselves. A component outside every returned loan and result
slot survives the call. For local instructions the proof requires its
whole root to stay unchanged. [DynamicFootprint](DynamicFootprint.lean)
uses the actual indices in each frame, including paths through fields,
variants and boxes. [DynamicPairs](DynamicPairs.lean) checks readback
of disjoint slices and both writeback orders for an element and a
disjoint slice. These lemmas alone do not establish termination.

## Projected calls with mixed ownership

[MixedArgs](MixedArgs.lean) pairs actual arguments with active formals in
declaration order. A ghost parameter leaves a gap in the local IDs.
[MixedAdapter](MixedAdapter.lean) evaluates value operands, removes moved
slots, snapshots references and restores exclusive outputs before installing
the result. The adapter assumes validated Core types, Copy declarations and
effects. The caller supplies evaluated constants and any scratch allowance.
[MixedTrace](MixedTrace.lean) gives the call rule for structured control
flow. Its premises include the callee contract, any required descent
and successful write-back for allowed outputs.

[MixedPaths](MixedPaths.lean) reconstructs the ordered disjointness tests
for arbitrary lists of projected loans. It follows common field, variant,
dereference and index prefixes. Different roots and two shared references
need no row. An exclusive overlap at a path prefix fails. The first differing
indices or terminal ranges determine the arithmetic test. The proof assumes
that each referenced index slot holds the value of its current symbolic
binder. [ArrayPairs](ArrayPairs.lean) and [ArrayBind](ArrayBind.lean)
establish that alignment for the decoded array family.

For [these packages](array_inputs.py), `fill` makes one call to `put` on
a mutable byte array. The argument list may interleave elements and slices
in either reference mode with copied bytes and optionally one moved
`Box<u8>`. The caller uses inline size inequalities. Both endpoints can
come from earlier additions or subtractions of unsigned literals.
[ArrayDecode](ArrayDecode.lean) checks the provenance and order of every
temporary. [ArrayGate](ArrayGate.lean) requires the general Core adapter
to recover exactly the same plan from the actual call.

[ArrayGoals](ArrayGoals.lean) regenerates all helper bounds, caller bounds,
overflow, disjointness and precondition rows. [ArraySteps](ArraySteps.lean)
and [ArrayExecute](ArrayExecute.lean) relate each fresh binder to the
instruction that produces its value. [ArrayRows](ArrayRows.lean) tests
helper requirements by assigning length one to required slices and zero
to the others. A valid store or load must use position zero of a required
slice. [ArrayBody](ArrayBody.lean) executes the access and consumes any box.
[WindowLists](WindowLists.lean) proves that every restore order gives the
same array, with the returned exclusive values, unchanged shared values
and all bytes outside the exclusive projections preserved.

[ArrayRelease](ArrayRelease.lean) proves this execution for every input
satisfying the original caller facts. Its 21 fixtures cover 197 obligations,
including all six orders of a mutable slice, a shared slice and a byte.
Nineteen edits each leave one obligation open. Lean checks a counterexample
to the exact row and rules out reuse of the old inventory. Conversely,
two valid programs have identical rows. [ArrayStores](ArrayStores.lean)
checks that one writes the copied byte 5 and drops the box, while the other
writes its payload 9. Both consume the owner in the caller and the callee.
The frontend also rejects a duplicated move and two uses after consumption.

## Mixed slice calls across control flow

Each [program](cross_inputs.py) borrows two ranges of the same array,
`p[k..k + first]` exclusively and `p[k + gap..hi]` for reading. A branch
uses the guarded input as `k`. A loop or direct self-call decrements the
counter before the helper runs. The helper writes a copied byte, reads
the first shared byte, consumes a boxed byte or drops the box after
writing the copy. In the last two cases a failed `box_try_new` skips the
helper. The countdown still proceeds. Only these temporary packages
request the `alloc` capability and use a verification policy allowing it.

[CrossDecode](CrossDecode.lean) checks the helper and caller bodies,
arithmetic temporaries, switch bindings, allocation contract and the
plans obtained from the actual call statements. [CrossGoals](CrossGoals.lean)
regenerates the ordered inventory, including facts local to each arm,
the splice for the returned mutable slice and the choice of array version
after the join. [CrossAlignment](CrossAlignment.lean) relates the
option result to the heap model and the numbered separation test to
the checked frame slots. The observer checks binder identity inside the
option match. The independent printer checks the spelling of that binder
and every line of the emitted statements.

[CrossNecessary](CrossNecessary.lean) and [CrossSufficient](CrossSufficient.lean)
prove an equivalence for every decoded shape. The helper must access
position zero. The two ranges must satisfy
`0 < first ≤ gap`, `k + gap < hi` and `hi ≤ p.len()` at the largest
index admitted by the guard or loop cut. The loop must admit the initial
counter, each countdown must subtract exactly one and the promised
length must equal the input length. [CrossWitness](CrossWitness.lean)
constructs a successful allocation and a well-formed return at the
join, so even a zero step must pass the subsequent strict rank test.

[CrossTotal](CrossTotal.lean) proves termination for all admitted inputs
and allocation schedules. It identifies every written and untouched
position and proves the option and box slots are free again. Shared reads
use the current array. For example, starting with `[1,2,3,4]`, a descending
run at indices 2, 1 and 0 with a gap of one propagates 4 to all positions.
[CrossRelease](CrossRelease.lean) links these results to the observed
bytes and inventory. The twelve fixtures cover 163 obligations. Fifteen
edits each have a concrete counterexample to the precise failing row.
One widens the loop invariant while leaving the input bound unchanged.
Others isolate nondecreasing steps, underflow, overlap, empty or oversized
ranges, invalid helper accesses and incorrect final lengths.

## Repeated calls on two arrays

[MultiDecode](MultiDecode.lean) reads a private procedure with two mutable
byte arrays of independently declared sizes, an index and a byte. The
helper copies the second borrowed cell into the first and writes the
byte to the second. A branch uses the input index. A countdown loop or
directly recursive procedure uses the decremented counter. Each body
starts by borrowing both arrays at that index in parameter order.
Further calls can reverse the roots and use a literal for the first
index. A guard compares the index with a positive literal. The nonempty
then arm and the continuation can both contain more calls and guards.
The else arm is empty. The decoder tracks site and temporary numbers
through skipped blocks and checks the exact operands of both bounds
checks against the two loan paths.

[MultiGoals](MultiGoals.lean) rebuilds every ordered row, including
the guarded facts, both returned values and both fresh versions at each
join. [MultiOrder](MultiOrder.lean) separately enumerates the actual
call statements and proves that the two bounds IDs per helper agree in
order with the entire bounds inventory. [MultiSufficient](MultiSufficient.lean)
allows arbitrary byte replies when proving that later indices still fit.
[MultiNecessary](MultiNecessary.lean) derives the converse. Index zero
reaches every nested call. The largest admitted index checks both
lengths, including at loop heads above the entry limit. The smallest
positive counter tests subtraction and strict descent. [MultiProbe](MultiProbe.lean)
constructs one valuation for each such path through all preceding updates.

[MultiReplay](MultiReplay.lean) executes the helper assignments and
the argument plans of the decoded calls. The enclosing decoded shape
supplies guard and index operands. [MultiTotal](MultiTotal.lean) proves
the exact pair of outputs for every admitted input and sufficient fuel.
Each output byte comes from one of the original arrays or the byte
argument. A position outside the reached writes keeps its original
value. [MultiRelease](MultiRelease.lean) ties the result to the same
Core bytes and statements. The [six programs](multi_inputs.py) cover
52 obligations. Eleven edits each falsify one identified row, including
an access in the innermost guard and an access after both joins.

## Remaining boundary

[Inventory](inventory.py) detects changes to constructor names and contract
availability. Its counts measure vocabulary. Semantic correspondence still
requires the validator's typing, ownership and effect checks, an interpretation
of the remaining decoded programs and contracts, a proof relating the Rust
version allocator, joins, loop masks and rule order to the model, and checks
for the production intrinsic and host adapters. Host reply restrictions are
runtime assumptions. Task handle discipline and the full runtime scheduler
trace also need a production bridge. The mixed control proof covers one
helper site with two ranges in a fixed order and an optional box.
The repeated-call proof covers two distinct array roots and one byte
transfer helper. Combining multiple slice or box calls with these joins,
nonempty alternatives, nested loops, more roots, nested places and
additional helper bodies remains open.
Partial moves, other noncopy aggregates, allocator and destructor
behavior, indirect calls, mutual recursion, public contract cases and
procedures allowed to diverge remain open. The per-call
simulation hides scheduler metadata, and the snapshot scanner is independent
of the Rust implementation.
The Rust observer and release identity checks remain outside Lean. A change
in that boundary must be reflected in the [task list](../../../../docs/native-proof-tasks.md).

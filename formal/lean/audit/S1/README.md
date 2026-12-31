# Core 0.2 execution and rules 2

The data packets form one line of proofs about general Core. The
[data semantics](data_full.md) and its [static checker](data_static.md) cover
complete programs in one frame. [Calls](data_call.md), [loans](data_loan.md),
[slices](data_slice.md) and [vectors](data_vec.md) extend them to a stack of
frames. [Valid obligations](data_goal.md) make programs correct whose calls
pass values, shared and exclusive references, and [accepted certificates](data_cert.md)
of the route `direct` make scalar obligations valid. Each guide names its premises, its finite tests
and what it leaves out.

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
projects canonical Core bytes into typed syntax. The following proofs connect programs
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
[ChainRelease.lean](ChainRelease.lean) covers repeated mixed slice and
box calls that rotate the roles of three arrays.
[ForestRelease.lean](ForestRelease.lean) covers finite lists of arrays,
computed endpoints and repeated calls through nested conditionals.
[GridRelease.lean](GridRelease.lean) covers independent endpoint bases,
two nested loops and a branch on a byte of the current array.
[NestRelease.lean](NestRelease.lean) covers a running sum over a list
of nested countdowns and short-circuit comparisons of current bytes.
[WeightedRelease.lean](WeightedRelease.lean) covers weighted updates
and Boolean trees that can read the same array or cell repeatedly.
[SignedScaleRelease.lean](SignedScaleRelease.lean) covers a signed
countdown with a runtime factor and initial bias.
[InterleaveRelease.lean](InterleaveRelease.lean) covers calls before,
inside and after nested loops with accumulated runtime products.
[DispatchRelease.lean](DispatchRelease.lean) follows branches on current
array bytes between calls and loops.
[SignedSliceRelease.lean](SignedSliceRelease.lean) checks signed runtime
slice endpoints and the resulting byte store.
[DualSliceRelease.lean](DualSliceRelease.lean) and
[DualMixRelease.lean](DualMixRelease.lean) check independently computed
signed endpoints for a store and a mixed call.
[SplitMixRelease.lean](SplitMixRelease.lean) checks six endpoint inputs
for three loans inside nested countdowns.
[SignedTreeRelease.lean](SignedTreeRelease.lean) checks signed expressions
over counters and inputs at arbitrary countdown depth, including
truncating division and remainder.
[FrameLoopRelease.lean](FrameLoopRelease.lean) checks a snapshot invariant
on a writable root. [MultiFrameRelease.lean](MultiFrameRelease.lean)
tracks two snapshots across nested loops with moving slice bounds.
[WideMixRelease.lean](WideMixRelease.lean) handles any number of distinct
roots from three upwards at one call. [ScatterMixRelease.lean](ScatterMixRelease.lean)
allows disjoint slices of the same array alongside other roots.
[WovenRelease.lean](WovenRelease.lean) checks two wide call sites with a
branch on a current byte inside two countdowns.
[BlendActualRelease.lean](BlendActualRelease.lean) derives execution
from valid rows for trees with live guards, independent signed
coefficients and accumulated indices.
[LinearRelease.lean](LinearRelease.lean)
checks by-value transfers and cleanup of boxed words.
[HeapBridge.lean](HeapBridge.lean) interprets all declared non-environment
heap contracts and checks the direct wrappers in a production package.
This maintainer audit does not raise the assurance stage of a release.
The [field drop audit](#field-drops-at-joins) separately constructs Core
tables and compares the validator with a model of ownership at joins.

## Reproduce

Use the pinned Rust and Lean versions from the repository, Bash, jq and
the native Linux release tools from the `s1-proofs` job. Run from the
repository root in a frozen source tree with its own Cargo target directory.

```sh
export RUSTUP_TOOLCHAIN=1.94.1 KAMOTSU_EVIDENCE_CACHE=off LEAN_NUM_THREADS=2
cargo fetch --locked
cargo build --release --locked --offline -p kamotsu
export KAMOTSU="$PWD/target/release/kamotsu"
bash formal/lean/tests/check_tokens.sh
bash formal/lean/audit/S1/check.sh --release --controls --kamotsu target/release/kamotsu
```

`--release` selects the Rust build for the observer. Without `--kamotsu`,
the command still observes the compiler and runs the Lean checks, but skips
native releases. Without `--controls`, it observes the 141 original programs
and skips their source mutations.

The [Makoto production driver](../../../native/s1_production/README.md)
validates each observation and assembles the Lean modules. It combines
the [fixed proofs](render/fixtures/Replay.json) with generated case plans,
checks the eight compiler goldens against their pins and writes the final
assumption audit. The ordinary plan checks 3,335 conclusions, or 3,881
with controls. With `--jobs 1` Lean follows the declared order. Larger
values bound the number of concurrent Lean and leanchecker pairs. Each
group waits until every local dependency has passed both checks.

The [input generator](inputs/src/main.mkt) builds 100 of these programs
and their 145 source edits across 19 array, branch and loop families.
Each [fixture](inputs/fixtures) specifies the program parameters, expected
Core identity, obligation count, changed rows and concrete counterexamples.
An edit replaces fields of the original parameters. Makoto renders both the
source and the expected Lean shape before the Rust observer runs. The
[case planner](case_plan/src/main.mkt) reads this same batch and expands
the ordered module and theorem names, including a separate counterexample
for each open goal in a multi-goal edit. The 19 families account for
3,095 baseline obligations and 4,875 obligations in the changed programs.

Run `formal/lean/audit/S1/inventory.sh --controls` for the independent
constructor audit. The [reviewed lists](inventory/rules) bind each Rust
enum and Lean constructor family to its source file. The 24 controls
include operator expansion, renamed constructors, mismatched host and heap
operations and the six excluded arbitrary-precision constructors. The
[host audit](inventory/hosts/src/main.mkt) checks 52 Rust records against
51 standard declarations and the built-in wipe rule. It generates
`HostTable.lean` from the contract clauses and `HostObserved.lean` from
the Rust signatures. The Windows audit reads the same status and write
bounds with `--shapes`. A new host operation requires review of both
the inventory and the Lean model.

The [evidence renderer](render/README.md) covers 75 programs and 136
source edits across 13 families, including Array, Cross and Multi from the
batch above. It generates the signed programs and their models from the
same decimal bounds, checks source edit sites and binds concrete samples
to observed goals. [Lean templates](render/templates) supply the proof
scripts. The [production driver](../../../native/s1_production/README.md)
checks Rust observations, projects the ordered goals and checks releases.
With controls on or off,
the 77 files including two support modules matched the original generators
byte for byte. Run `formal/lean/audit/S1/render/test.sh` to check the ten
additional family plans, source generation, edits and malformed samples.
The same package emits the accumulator, flow controls and heap contracts.
The heap checks bind both five-goal inventories by digest and require all
six missing-contract diagnostics to name their expected first callers.

The [matrix checks](render/matrix/src/main.mkt) compare binder names,
carriers and changed digest positions in the original observer order.
They also produce all 729 call sources and compare 1,104 drop decisions
with the production validator. Run `formal/lean/audit/S1/render/matrix/test.sh`
to exercise the call matrix and changed-row tests. Pass a compiled
[drop observer](observers/drops.mkt) as its sole argument to compare the full
validator output and check missing, reordered and altered rows.

The [decoder controls](inputs/controls/src/main.mkt) apply 50 independent
edits to the observed Core of twelve programs. Each [rule](inputs/controls/rules)
names a path through fields and array indices. A replacement must match its
expected old operand. A copy follows a second path, and a removal selects one
array entry. The adjacent Lean fragments check decoder refusal and, for the
wide helpers, execution on concrete frames.

Run `formal/lean/audit/S1/inputs/run.sh` to print the full JSON batch, or
pass paths such as `formal/lean/audit/S1/inputs/fixtures/Array.json` to
inspect one family. Pipe the batch to `formal/lean/audit/S1/case_plan.sh`
for the roots, module names and theorem names. Run
`formal/lean/audit/S1/inputs/test.sh` to compare each family and the
combined plan against the original builders' byte digests and exercise
malformed edits. Run `formal/lean/audit/S1/case_plan/test.sh` to check the
planner separately and `formal/lean/audit/S1/inputs/controls/test.sh` for
the decoder edits. Select a current Kamotsu with `--kamotsu`
on the full audit, or set `KAMOTSU` or PATH for the scripts. The two
restricted heap and drop runs skip input generation and planning.

Independent modules are checked by two workers. Use `--jobs 1` to reduce
peak memory, or up to `--jobs 5` for a faster run. Each worker runs Lean
and leanchecker, and dependent modules wait for both to succeed.
The script builds all Lean modules in a new temporary directory, replays each
with `leanchecker` and audits the transitive dependencies of the named
conclusions. The allowed foundations are `propext`, `Classical.choice` and
`Quot.sound`. No installed Makoto compiler depends on this audit.
Every replay must pass before the combined assumption audit starts.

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
  H4 argument tuple. The [host table check](inventory/hosts/src/main.mkt) compares all 52
  Rust signatures, return types and effects with the 51 standard declarations
  and the built-in wipe rule. Lean compares the extracted status and window
  shapes to its table for every record. Stat calls may return fresh data
  within a 64-byte prefix. A successful signal wait returns 2, 3 or 15.
  The controls change 13 declarations and seven Rust records individually.
  Four changed shapes still parse, and Lean checks that they disagree with
  the model. [HostBuffers](HostBuffers.lean) proves the corresponding
  integer sequence facts in both directions. The [Windows gate audit](real_goals.md#the-two-gate-bounds)
  applies the random-byte case to a loop and checks two released statements.
  The [host signature and dispatch audit](real_goals.md#windows-host-call-sites)
  checks all 52 host signatures against Rust and visits the 57 call sites
  in the five Windows rules v2 programs. The same archive command checks
  [typed host calls](real_goals.md#host-calls-on-typed-stores), buffer
  updates and immediate reuse after success or error. The
  [call machine](real_goals.md#host-calls-in-the-call-machine) proves a
  bounded host rule and executes the decoded Gate draw and Crypto
  signing wrapper under the declared reply contracts. The
  [mixed engine](host_box.md) tracks fresh and retired identities across
  ordinary calls with both host and box operations.
* [Tasks](Tasks.lean) defines the task and cell tables and scheduling relation.
  The [Echo audit](real_goals.md#echo-mutex-callback) follows lock
  acquisition, callback execution, publication and unlock on released Core.
  The [counter test](real_goals.md#echo-exclusive-counter-updates) checks
  the three original bodies and four exclusive updates together.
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
The syntax has no `BigInt` or `BigUint` types, constants, bitwise operations
or output records. A package that uses one does not decode, so no theorem
here applies to it. The [inventory](inventory/src/main.mkt) lists these exclusions.
The validator still supplies typing, ownership and full scope checks.
The [corpus check](SchemaCorpus.lean) exercises the same decoder in the
Lean VM on eight digest-pinned Core files, including the Norito golden.
Their 228 function records, 95 specification functions and seven lemmas
measure syntax coverage only. The kernel checks the individual release proofs
separately.

### Heap contracts and direct calls

With the prerequisites above, select the heap proof and its controls alone.

```sh
bash formal/lean/audit/S1/check.sh --release --jobs 3 --heap-only \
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
`u8`. The [observer](render/src/main.mkt) checks the 37,892 canonical Core bytes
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
bash formal/lean/audit/S1/check.sh --reserve-storage --release --jobs 1 \
  --kamotsu target/release/kamotsu
```

The [Makoto planner](render/src/reserve.mkt) combines the heap proof
inventory with the [storage modules and conclusions](render/fixtures/Reservation.json).
It selects the qualified assumption checker and places the reserve site
theorem after the guarded and unguarded wrapper proofs. With the controls
below, the driver replays 28 modules and checks the assumptions of 74
conclusions.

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

The [observer](observers/production.mkt) prints the checked program, its canonical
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

The [controls](render/fixtures/Flow.json) include a second valid program. It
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
modified loop variables. Its [audit](render/fixtures/Accumulator.json) derives the table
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

The [production checks](render/fixtures/Extended.json) prove termination and result zero for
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

The [tuple audit](render/fixtures/Tuple.json) proves termination and result zero on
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

The [mutable audit](render/fixtures/Mutable.json) and [control cases](render/fixtures/Control.json)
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

With `--controls`, the [loan matrix](render/matrix/src/main.mkt) enumerates all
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
the binder scopes and printed statements. The [observer](observers/production.mkt)
exports the raw terms before proof search. The [comparison](render/fixtures/Projection.json)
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

The [release cases](render/fixtures/Linear.json) cover an [early return](linear/split.mkt)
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
The Makoto matrix checker uses `KAMOTSU` or the `kamotsu` on PATH.

```sh
export RUSTUP_TOOLCHAIN=1.94.1 LEAN_NUM_THREADS=2 CARGO_INCREMENTAL=0
bash formal/lean/audit/S1/check.sh --release --drops-only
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

The [probe](observers/drops.mkt) enumerates eight drop sets in each arm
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

The [six fixtures](render/fixtures/Dynamic.json) pair each control form with an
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

For [these packages](inputs/fixtures/Array.json), `fill` makes one call to `put` on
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

Each [program](inputs/fixtures/Cross.json) borrows two ranges of the same array,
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
Core bytes and statements. The [six programs](inputs/fixtures/Multi.json) cover
52 obligations. Eleven edits each falsify one identified row, including
an access in the innermost guard and an access after both joins.

## Repeated slice and box calls on three arrays

[ChainDecode](ChainDecode.lean) reads a sequence of allocation attempts
inside an upper-bound branch, a countdown loop or a direct recursion.
Every success moves one box and passes three nonempty slices to `put`.
The helper copies the first byte of the shared slice into the first
mutable slice and writes the boxed byte into the other mutable slice.
Each site can permute the three separately sized arrays and choose
different literal upper bounds. All three arrays must occur in mutable
positions somewhere in the sequence. A failed allocation skips that
site alone. The decoder checks fresh option and box slots, shadowed
names, range temporaries and the exact call operands.

[ChainOrder](ChainOrder.lean) relates the decoded sites to the ordered
bounds and precondition IDs. [ChainOuter](ChainOuter.lean) also generates
the control, arithmetic and exit rows. Each call has six range checks and
three nonemptiness checks. [ChainSufficient](ChainSufficient.lean) proves
validity for arbitrary replies satisfying the slice contracts. The two
replies are in formal order, while the joined versions follow caller slot
order. [ChainNecessary](ChainNecessary.lean) proves the converse by
granting just the selected allocation. The preceding switches remain
satisfiable even for the last index admitted by the loop invariant.
An all-failure path tests descent without assuming any successful helper.

[ChainReplay](ChainReplay.lean) executes the decoded allocator and helper
calls, helper body and final recursive call. [ChainAlignment](ChainAlignment.lean)
connects a heap attempt to the option facts and switch arm.
[ChainSchedule](ChainSchedule.lean) counts attempts in execution order,
including failures, starting at any oracle position. [ChainRelease](ChainRelease.lean)
relates the resulting arrays to decoded execution for sufficient fuel.
Each output byte comes from the same index in an input array or the byte
argument. Unwritten cells retain their values. Starting with only the
arguments, each option and box slot is empty on return and the remaining
temporaries hold only scalars or are empty.

The [three fixtures](inputs/fixtures/Chain.json) cover 24 branch, 28 loop and
27 recursion obligations. Six edits each falsify one row. They exercise
an oversized slice, an empty shared slice after two grants, a cut above
the entry limit, subtraction underflow, stalled recursion and an incorrect
third length.

## Computed slices across a variable number of arrays

[ForestDecode](ForestDecode.lean) accepts a list of independently sized
mutable byte arrays, an index and a byte. A caller can sequence calls,
nest tests of `k < limit`, execute either arm and continue after the join.
The counter `k` is the input, a decremented loop variable or the argument
of the next recursive invocation. Each allocation success passes three
distinct roots and the moved box to the same `put` helper. Each slice is
`k + lo .. k + hi` with its own two constants. The caller can specify
output lengths in any order, including for roots that it only reads.

[ForestGoals](ForestGoals.lean) generates the six checked additions,
six range comparisons and three nonemptiness obligations at each site.
[ForestFlow](ForestFlow.lean) keeps the two arms' local binders separate
when generating their obligations. The continuation sees both sets of
variables and the facts guarded by their respective conditions.
[ForestOrder](ForestOrder.lean) connects every ordered ID to the decoded
sites, outer control and contracts. The loop cut selects exactly the
roots appearing in exclusive loans and preserves each other input.

[ForestReach](ForestReach.lean) constructs a valuation for each selected
site after earlier allocations fail. [ForestPosts](ForestPosts.lean)
checks that return premises are satisfiable independently of the claimed
lengths. [ForestInterval](ForestInterval.lean) proves the decision over
each counter interval, including empty intervals and an example spanning
all 64-bit inputs. [ForestRelease](ForestRelease.lean) relates the
decision to the complete inventory, including counter descent and exit
clauses. Its execution theorem uses the [decoded plans](ForestReplay.lean)
and counts every attempted allocation. The [byte trace](ForestRunOrigin.lean)
follows copies across roots and offsets back to an input byte or a
specific successful allocation. Option and box slots are empty on return.

The [four compiled fixtures](inputs/fixtures/Forest.json) cover 193 obligations.
Nine edits exercise an empty shared slice, a late out-of-bounds write,
an oversized slice, reversed endpoints, addition overflow, the last
recursive root, a shared root above the entry limit at a loop cut,
invariant entry and a false length. Each failure has a Lean counterexample
to the exact row refused by the native release.

## Nested countdowns and byte guards

[GridDecode](GridDecode.lean) checks two countdowns over a finite list
of mutable byte arrays. The outer counter starts at `i`. Each iteration
resets the inner counter to `j`. Both decrement before the body. The
guard reads one byte and compares it with a byte literal. Each arm
attempts one allocation and on success calls the same three-slice helper
as above. The guard index and each lower and upper endpoint independently
select the outer or inner counter plus a checked constant offset.

[GridGoals](GridGoals.lean) generates both sets of loop obligations,
the checked guard read, the two ordered call paths and the exit lengths.
[GridDecodeOrder](GridDecodeOrder.lean) recovers the sites and the roots
written at both cuts from the decoded plans. The inner exit supplies
the outer preservation hypotheses. The inner preservation hypotheses
include both branches' conditional writebacks.

[GridInterval](GridInterval.lean) checks the rectangle admitted by
the two invariants. For a nonempty rectangle the two corners with one
counter maximal and the other zero suffice. Together they maximize
each endpoint and test both ways a lower bound can overtake an upper
bound. [GridReach](GridReach.lean) realizes each pair of counters and
justifies the guard access before assuming its value. A byte equal to
the threshold takes the false branch. Zero takes the true branch for
any positive threshold. At threshold zero the guard must still be
safe but the true branch is unreachable.

[GridRelease](GridRelease.lean) proves equivalence to validity of the
matching inventory, including the output lengths. For each admitted
input and allocation oracle, [GridRun](GridRun.lean) proves completion
with exactly `i * j` allocation attempts, byte provenance and cleared
option and box slots. [Execution examples](GridRunExamples.lean) show
how a write changes a later decision and how refusing an allocation
can change the next byte read.

The [three compiled fixtures](inputs/fixtures/Grid.json) cover 44, 45 and 44
obligations. Nine source edits reopen ten goals. The maximum guard
offset admits separate counterexamples to arithmetic overflow and
array bounds. Raising the zero threshold to 129 exposes a previously
unreachable oversized slice on a byte of value 128.

## Running sums and short-circuit comparisons

[NestDecode](NestDecode.lean) reads a nonempty list of countdowns.
Each level resets its own counter from `i` or `j`, decrements it and
adds it to the enclosing sum. The sum starts at zero. Every guard
index and slice endpoint may use either the final counter or the
accumulated sum plus its own constant. The guard compares two bytes
using `<` or `>`. It may combine two such comparisons with `&&` or
`||`. The guard reads distinct roots, which may be modified by the
calls. The proof is by induction over the list. The existing Core
reader still limits the depth of the trees it accepts.

[NestGoals](NestGoals.lean) emits five obligations per level. A
subtraction and sum must fit even if the next loop has no iterations.
[NestInterval](NestInterval.lean) checks the largest sum at each
reached level. At the innermost loop the sum equals the preceding
sum plus the final counter. The largest endpoints occur when both
are maximal. Comparing endpoints cancels the final counter, leaving
only the extrema of the preceding sum to check. This gives an exact
decision without enumerating any counter domain.

[NestReach](NestReach.lean) builds valuations for all admissible cuts.
[NestLogic](NestLogic.lean) assigns bytes so that the second comparison
is reached and either final result is possible. Its own bounds rows
use only the declarations on the reached path. The join includes the
constant path's declarations too, in a different order for each
operator. [NestRunShort](NestRunShort.lean) proves that a skipped
comparison performs neither its reads nor its index arithmetic.
[NestRelease](NestRelease.lean) connects the row decision to execution
of the decoded call plans. The number of allocation attempts is the
product of the selected input counts, including refusals. The proof
tracks the origin of each resulting byte and clears both arms' option
and box slots.

The [six compiled cases](inputs/fixtures/Nest.json) cover 304 obligations. They
include a single counter equal to the sum, four levels with shared
guard roots, an empty inner loop after a near-limit sum and both
short-circuit operators. Thirteen source edits produce fourteen false
rows. [Execution controls](NestRunExamples.lean) also change a later
decision by changing which earlier allocation succeeds.

## Weighted countdowns and Boolean trees

[WeightedDecode](WeightedDecode.lean) reads a nonempty stack of loops.
Each level copies its decremented counter into `k`, multiplies it by a
literal weight, adds a literal bias to the enclosing sum and adds the
product to that intermediate value. The sum starts at zero. Both
constants are unsigned machine words and may be zero. The final `k`
and weighted sum are available as bases for each load and slice bound.
[WeightedDecodeOrder](WeightedDecodeOrder.lean) relates the row IDs to
separate traversals of the loop and guard sites and of the call plans.

[WeightedGoals](WeightedGoals.lean) emits seven obligations per loop
and four per byte comparison. A predicate is a tree of `!`, `&&` and
`||` over byte loads compared with `<`, `>`, `<=`, `>=`, `==` or `!=`. The left and
right subtrees may both contain joins. Only the path reaching a read
must justify its index. Merged facts use the declaration order of both
arms. [WeightedGuard](WeightedGuard.lean) recovers the resulting flag
from those facts. [WeightedProbe](WeightedProbe.lean) constructs such
valuations with the actual contents of every byte array. In particular,
two reads of the same cell always agree within a guard.

[WeightedRelease](WeightedRelease.lean) proves an equivalence between
validity of the matched rows and safety at the admitted loop cuts
together with the length postconditions. This tests the actual branch
selected for each array valuation. [WeightedInterval](WeightedInterval.lean)
provides a sufficient check for the compiled examples. It checks the
maximum weighted sum at every reached depth and the four corners of
the rectangle of prefix sums and last counters. This preserves the
dependence between the final counter and its contribution to the sum,
including a zero weight. [WeightedPaths](WeightedPaths.lean) follows
the lazy operators and records strict byte comparisons on each path,
normalizing `a > b` to `b < a` and `a <= b` to the negation of `b < a`.
Equality excludes both strict orders. The path check rules out strict
self-comparisons and contradictory results for the same operands. Other infeasible paths
can leave this sufficient check inconclusive.

[WeightedRun](WeightedRun.lean) proves completion for every allocation
schedule. It tracks changed bytes between visits, their origins and
the cleared owning slots. [Execution controls](WeightedRunExamples.lean)
exercise a change in a later branch after an earlier write. The
[six compiled cases](inputs/fixtures/Weighted.json) cover 330 obligations. Ten
edits each reopen one row, including multiplication, bias and final
addition overflow before an empty inner loop. Two cases hide an invalid
read and call behind an impossible test. Changing one operand makes
the read reachable and blocks the release. In the sixth case, two
non-strict comparisons force the bytes to agree. Changing `>=` to `<=`
makes a later disequality possible and exposes an invalid load.

## Signed runtime factors

[SignedScaleDecode](SignedScaleDecode.lean) reads an `i64` countdown,
factor and initial bias. Each iteration computes `n * factor + out`
and then decrements `n`. The signed inventory accepts negative integer
literals and checks their exact printed form. The other scalar inventories
retain their existing literal restrictions.

[SignedScaleValid](SignedScaleValid.lean) proves that validity of the
14 ordered obligations is equivalent to preserving the invariant and
meeting the exit contract at every admitted cut. This includes separate
checks for the product and sum even when a bias would cancel an overflow.
[SignedScaleRun](SignedScaleRun.lean) proves the returned value is the
initial bias plus the runtime factor times the triangular number of the
initial counter. The [three cases](render/fixtures/SignedScale.json) cover a factor
interval crossing zero and both signed extrema. Seven edits leave nine
false obligations for arithmetic, preservation and exit.

## Calls interleaved with scaled countdowns

[InterleaveDecode](InterleaveDecode.lean) reads a tree of countdowns
and fallible slice and box calls. Each loop starts from either input
counter. After decrementing it, the body uses the product of the new
counter and the shared runtime `usize` scale. Each loop can use this
product directly or add it to the enclosing index. Calls outside loops
use the first input. A continuation resumes the enclosing index,
keeping the effects of completed calls. Each call can choose a fresh
triple of distinct roots and its own six endpoint offsets.

[InterleaveGoals](InterleaveGoals.lean) gives each loop a cut over just
the roots written by its body. A loop exit drops the body's binders but
advances the version, temporary, shadow and site numbers. A call adds
15 rows. A loop adds five rows, including a product check even for an
empty body. Accumulation adds a sixth row for overflow of the sum.
[Sufficiency](InterleaveSufficient.lean) uses monotonicity of unsigned
products, sums and constant offsets. [Necessity](InterleaveNecessary.lean)
sets inputs to their upper limits, takes a positive cut at its cap and
declines earlier allocations to reach a selected call. The
[valuation](InterleaveReach.lean) realizes the maximum parent index
and product together. A zero cap still
requires entry and leaves the body unreachable.

[InterleaveRun](InterleaveRun.lean) follows the actual allocation cursor
across loop boundaries, tracks byte origins and proves that owning slots
are vacant on return. The [five cases](inputs/fixtures/Interleave.json) cover
252 obligations with nested and sibling loops, five roots, a zero scale,
a zero-trip loop and accumulated indices. Seven edits each reopen one
row for an endpoint, invariant entry, returned length or overflow of
the product or sum.

## Branches on current bytes between calls

[DispatchDecode](DispatchDecode.lean) reads calls, countdowns and
branches in either arm and in the continuation. A guard compares
`p[root][index + offset]` with a constant threshold from 1 through 255.
[DispatchGoals](DispatchGoals.lean) checks the addition and array
access before the branch. Each arm starts with the incoming versions
of the roots. The join conditions the arm facts on the test and merges
only the roots that can change.

[DispatchReach](DispatchReach.lean) constructs valuations for both
outcomes using independent arrays filled with zeroes or 255s and
declining earlier allocations. A guard releases its root at the join.
A nested guard may also reuse it after a loop cut gives a fresh value
to that root. Roots outside the loop's write set keep their values.
[DispatchRun](DispatchRun.lean) evaluates the test on the actual array
after preceding calls. The [execution examples](DispatchRunExamples.lean)
show how a successful write changes a later branch and takes the number
of allocation attempts from three to four. The [five cases](inputs/fixtures/Dispatch.json)
cover 284 obligations. Six edits each reopen one guard, endpoint,
invariant or postcondition row.

## Signed slice arithmetic

[SignedSliceDecode](SignedSliceDecode.lean) reads four runtime `i64`
inputs, the computations `lo = start + step * delta` and
`hi = lo + width`, the conversions to `usize` and a mutable slice
call. [SignedSliceValid](SignedSliceValid.lean) uses all four endpoint
products to bound the signed multiplication. The 14 rows check each
intermediate operation, both casts, the nonempty range and the contracts.
[SignedSliceRun](SignedSliceRun.lean) proves the write at `lo`, the
length and preservation of every other byte. The [three cases](render/fixtures/SignedSlice.json)
cover 42 obligations. Eight edits leave thirteen false rows.

[DualSliceCorners](DualSliceCorners.lean) checks two independent triples
of signed inputs. The lower endpoint is `start + step * delta` and the
upper endpoint is `finish + stride * shift`. Both products must fit even
when the following addition would cancel an overflow. All four corners
of each product are considered. The two triples are independent, so the
largest lower endpoint and smallest upper endpoint can occur together.
[DualSliceValid](DualSliceValid.lean) proves that safety is equivalent to
validity of the ordered rows. [DualSliceRun](DualSliceRun.lean) gives
the final array contents for every admitted input.

[DualMixRelease](DualMixRelease.lean) uses that range on three distinct
arrays of equal length. The decoded procedure computes the endpoints
before allocating the box. A refusal preserves all three arrays. A
grant copies the shared byte into the first array and the boxed byte
into the third, each at the lower endpoint. The proof tracks the owning
slots and the other temporaries through call replay. Two [store cases](render/fixtures/DualSlice.json)
and one [mixed case](inputs/fixtures/DualMix.json) cover 54 rows. Nine edits reopen
thirteen rows, and five Core mutations test the decoder.

### Signed expression trees at arbitrary countdown depth

[SignedTreeDecode](SignedTreeDecode.lean) follows any finite sequence
of nested countdowns, each initialized from either of the two caller
counts. The innermost body can combine any enclosing decremented
counter, signed input or earlier signed result using checked `i64`
addition, subtraction, multiplication, division and remainder. An earlier
expression can feed several later expressions. [SignedTreeFlow](SignedTreeFlow.lean)
recovers each operation's operands and the six checked conversions to
`usize` from the decoded statements.

[SignedTreeGoals](SignedTreeGoals.lean) generates each arithmetic check
before adding its result to the premises. Division and remainder each
emit a `div_zero` row excluding both a zero divisor and the pair
`(i64::MIN, -1)`. [SignedTreeDivision](SignedTreeDivision.lean) proves
the result fits from the operand types and the domain check. Division
truncates toward zero. A nonzero remainder has the dividend's sign.
The six endpoint conversions precede the allocation. A grant checks
three ranges and the helper's three nonempty preconditions.
[SignedTreeValid](SignedTreeValid.lean)
proves that row validity is equivalent to safe arithmetic and loans at
every tuple of counter values and signed inputs admitted by the cuts.
The converse builds valuations through all enclosing loops and a
successful allocation. [SignedTreeFinite](SignedTreeFinite.lean) gives
an exhaustive decision procedure for the small fixture domains.
[SignedTreeRelease](SignedTreeRelease.lean) relates those rows to
execution with the decoded helper and allocation plans.

[SignedTreeRun](SignedTreeRun.lean) proves the number of attempts is the
product of the selected counts. A zero count skips all inner arithmetic.
The [execution controls](SignedTreeRunControls.lean) check four levels,
the origins of the copied and boxed bytes, two refused draws and a
protected byte at every prefix. A failed allocation cannot mask a
signed overflow or a negative conversion earlier in that iteration.

The [Deep and Products fixtures](inputs/fixtures/SignedTree.json) cover 37 and 46
obligations respectively. Deep multiplies the outer counter by a
signed runtime factor across three levels. Products uses four levels
and computes all six endpoints, including the sum of two products
of separate counters. Three edits reopen a negative conversion, an
oversized upper bound and an empty loan. Five Core edits exercise a
wrapping cast, a stale counter slot, a forward reference, a cast of
its own destination and an incorrect range alias.

Quotient and NegativeDivisor use a counter to form a positive or
negative divisor and feed both results into slice indices. Twin gives
division and remainder independent inputs. These three releases passed
native verification and reproduced identical locked builds. Their 33,
32 and 25 rows bring the family to 173 obligations. Setting both
divisors to zero reopens both domain rows. Using `i64::MIN` and `-1`
for one operation reopens just its row. Three Core mutations change
an operator, move an operand or read a future result.
[Division controls](SignedTreeDivisionControls.lean) cover all four sign
combinations, the two domain faults and the resulting array contents.

The [native interval rule](../../../../crates/kamotsu/src/native_proof/linear4/intervals.rs)
uses `makoto-linear/4-signed-ranges/1`. It bounds quotients using the
four corners of operand intervals when the divisor interval excludes
zero. It bounds remainders using the dividend's sign and magnitude
and the largest divisor magnitude. Verification rejected four rehashed
edits apiece to Quotient's `s15.overflow.1` and NegativeDivisor's
`s16.overflow.1`. The edits selected the frame or plain profile,
removed the prepared flag or zeroed the weights. The Rust interval
derivation remains trusted. For a focused replay run
`cargo test --release --locked --offline -p kamotsu --lib signed_ranges_for_truncating_division`.
The SignedTree proof fixes one helper site, three distinct arrays and
one moved box. Branches between arithmetic steps remain open.

### Independent endpoints in nested mixed calls

[SplitMixDecode](SplitMixDecode.lean) follows six independently bounded
`i64` parameters through checked conversions to `usize` before either
countdown starts. On each inner iteration, the procedure adds the two
decremented counters to obtain `k`, then tries to allocate a box. A
grant reaches three separate half-open ranges on distinct byte arrays.
The table uses the converted offsets.

| Array | Loan | Range | Effect of the helper |
| --- | --- | --- | --- |
| `p0` | Exclusive | `k+a .. k+b` | Copies the byte at `p1[k+d]` to `p0[k+a]` |
| `p1` | Shared | `k+d .. k+e` | Preserves every byte |
| `p2` | Exclusive | `k+f .. k+g` | Stores the boxed byte at `p2[k+f]` |

[SplitMixGoals](SplitMixGoals.lean) reconstructs 33 ordered obligations.
Three concern the helper, six check conversions, eight concern the loops
and one checks the counter sum. The grant arm contributes six additions,
six range checks and three helper preconditions.
[SplitMixValid](SplitMixValid.lean) proves that validity is equivalent to
a finite check. All six input minima must be nonnegative. If both counter
limits `u` and `v` are positive, let `K = (u - 1) + (v - 1)`. For each
loan the largest lower offset must be strictly less than the smallest
upper offset, and `K` plus the largest upper offset must fit that array.
The converse constructs valuations at both maximal loop cuts. It uses
separate choices of offsets for strict order and for the upper limits,
deriving each intermediate bound from the corresponding row.

[SplitMixRelease](SplitMixRelease.lean) checks the endpoint slots and
call order against decoded Core. [Replay](SplitMixReplay.lean) uses the
decoded plans and helper body. For initial counts `i` and `j`, the
[execution proof](SplitMixRun.lean) accounts for exactly `i * j`
allocation attempts, including refusals that leave all arrays unchanged.
It traces each output byte to an input cell or a granted box and proves
that the two owning slots are vacant on return. The proof fixes two
countdowns, a common counter sum and one helper site. The
[signed tree theorem](SignedTreeRelease.lean) covers the separate
case of independent counter expressions evaluated inside the loops.

The [Nested and Skipped fixtures](inputs/fixtures/SplitMix.json) passed all 66 obligations
on arrays of lengths 11, 13 and 15. Both native releases passed independent
verification and byte-identical locked rebuilds. Nested allows up to twelve attempts.
Skipped sets the outer limit to zero, so an oversized last endpoint
is harmless while a negative offset still fails conversion. Three
source edits reopen seven rows, one for each empty or oversized loan
and one for the negative cast. Five Core edits test wrapping conversion,
a doubled counter, two reused endpoint operands and a stale range alias.
[Execution controls](SplitMixControls.lean) check repeated indices,
mixed grants and refusals, byte origins, faults and empty traversals.

## Preserving a byte across loop cuts

[FrameLoopDecode](FrameLoopDecode.lean) checks one immutable index
`i + offset` on either writable array. Its `snapshot_flow` theorem
recovers both operands of the invariant from Core. They read the same
cell, with `old` applied to the array on the right. Both arrays may change
elsewhere. [FrameLoopGoals](FrameLoopGoals.lean) emits separate read
checks at entry, at the cut and after the join. The preservation row
must reestablish the equality before the next iteration can use it.

[FrameLoopValid](FrameLoopValid.lean) proves an exact criterion. The
largest index must fit, the initial count must respect the invariant
limit and the exit threshold must admit every allowed input byte.
When the invariant permits a positive counter, all three ranges must
fit and the watched byte must lie outside the mutable range on its
root. [The converse](FrameLoopRestore.lean) uses all-one replies on
zero arrays to witness any overlap permitted by the helper contract.
[Execution](FrameLoopRun.lean) preserves the byte after every prefix
of attempts, including refused allocations, and clears the owning slots.

The [two fixtures](inputs/fixtures/FrameLoop.json) cover 66 obligations. Left watches a
byte before the first write. Right watches the exclusive end of the
second write. The full audit with `--controls` above also checks two
overlaps, a tighter exit threshold and five malformed Core variants.
Each source edit reopens exactly one row. For a focused native check,
run `cargo test --release --locked --offline -p kamotsu --lib joined_slice_reads_preserve_explicit_loop_frames`.
The [native matcher](../../../../crates/kamotsu/src/native_proof/linear4/branch_reads.rs)
uses `makoto-linear/4-frame-reads/1` to relate the joined read to the
incoming cut read. Verification refused four rehashed changes to
`main::fill#s1.invariant_preserved.2` using the branch profile, the
plain profile, a missing prepared flag or zero weights.

This family fixes one countdown with one mixed call on three distinct
arrays. It requires the explicit snapshot invariant. A fresh array's
length and byte type alone cannot justify preserving any earlier read.

[LoopCells](LoopCells.lean) also proves an execution property for nested
calls. It tracks an absolute byte through every prefix of the schedule.
For Blend it checks all arms and visits at the actual weights, including
an index change between levels. For SignedTree the premise is exclusion
from both writable ranges for every admitted counter tuple. A later
test can refer to the same cell with a different base and offset.

### Two snapshots and moving slices across nested loops

[MultiFrameDecode](MultiFrameDecode.lean) recovers two explicit
snapshot equalities at each cut, one for each writable array. Both
countdowns start from `j`. The inner counter resets on each outer
iteration. After both decrements the three slices use `i + n0 + n1`
as their base. The two watched addresses remain fixed at independent
offsets from `i`. [MultiFrameGoals](MultiFrameGoals.lean) orders the
read checks and invariant rows so the second preservation proof can
use the first. The inner exit supplies both arrays to the outer
preservation proof.

[MultiFrameValid](MultiFrameValid.lean) proves an exact safety test.
When both cut limits `u` and `v` are positive, the counter sum ranges
from zero through `(u - 1) + (v - 1)`. Each watched byte must precede
every writable slice on its array or lie at or beyond its largest
exclusive end. [The converse](MultiFrameRestore.lean) realizes every
intermediate sum and uses arbitrary equal-length helper replies to
expose overlaps. The test also checks the counter limits, both
snapshot bounds, the three ranges and both exit thresholds.
[Execution](MultiFrameRun.lean) accounts for `j*j` allocation attempts
and proves both watched bytes unchanged after every prefix.

The [First and Second fixtures](inputs/fixtures/MultiFrame.json) swap which snapshot
precedes the writes. Together they passed 132 obligations and reproduced
their locked releases byte for byte. Two overlaps at the largest counter
sum and two tighter exit tests each reopen one row. Eight Core mutations test the two
invariant pairs, the inner reset and the moving index.
[MultiFrameControls](MultiFrameControls.lean) checks five executions,
six offset choices and six combinations of entry and cut limits.

The [native matcher](../../../../crates/kamotsu/src/native_proof/linear4/intervals.rs)
uses `makoto-linear/4-offset-frames/1` for the two inner preservation
rows in each program. It bounds each splice relative to the watched
base using premises active on that path. Rust matching and interval
inference remain trusted. For a focused replay run
`cargo test --release --locked --offline -p kamotsu --lib joined_slice_reads_across_two_changing_counters`.
For both programs the verifier rejected four rehashed edits to
`main::fill#s6.invariant_preserved.2` selecting the earlier frame profile,
selecting the plain profile, removing the prepared flag or zeroing the weights.

## Signed call trees and correlated reads

[BlendDecode](BlendDecode.lean) follows each countdown's coefficient
operand back to a runtime `i64` parameter. Starting with the caller's
`i`, a loop computes its new index after decrementing its counter.

```text
a = parent as i64
d = counter as i64
w = d * coefficient
h = a + w
index = h as usize
```

[BlendGoals](BlendGoals.lean) places each arithmetic check before the
corresponding binder. The index selects the base for both slice endpoints
and for guards. Nested loops can choose separate parameters or reuse an
earlier one. The continuation resumes at its enclosing index.

[BlendPath](BlendPath.lean) checks absolute addresses for each index
in the current interval. When the index changes, a comparison can
constrain a read through a different expression for the same address.
At an individual call, [BlendCells](BlendCells.lean) keeps facts on
cells outside both half-open write ranges. The argument allows any
reply of the required length and covers refusal. At a branch join,
[BlendJoin](BlendJoin.lean) follows the selected definition. A comparison
survives if both arms preserve its cell, even if they write elsewhere
in that array. This check recurses through nested joins. A loop cut
retains comparisons on roots outside the loop's write set.
[BlendFeasible](BlendFeasible.lean) constructs a byte satisfying each
allowed outcome when the retained comparisons admit a witness.

[BlendSufficient](BlendSufficient.lean) proves row validity using the
finite interval and guard checks. In the other direction,
[BlendActualRelease](BlendActualRelease.lean) takes decoded Core,
the matching inventory and valid rows. It proves execution, cleanup,
byte provenance and every length postcondition. Neither the interval
check nor separation of guard addresses is a premise.

[BlendContext](BlendContext.lean) starts with the actual input bytes,
counts and factors. A reached prefix leaves room to assign the unused
declarations. [BlendActualCall](BlendActualCall.lean) tests the grant
path before [BlendReply](BlendReply.lean) realizes the actual result,
including a refused box. [BlendActualFork](BlendActualFork.lean) reads
the current byte and extends only the chosen arm, reserving the other
arm's declaration slots. [BlendActualCut](BlendActualCut.lean) uses the
same inputs at each loop cut, a possible remaining count and legal
arrays agreeing on every unmodified root. [BlendDerive](BlendDerive.lean)
combines these steps inductively. Each executed call fits, all five
arithmetic operations at each reached cut are safe and the resulting
arrays realize the next prefix. A legal initial state witnesses that
the final length checks have satisfiable premises.

The separate [interval equivalence](BlendNested.lean) still uses
`Shape.Apart` to construct two endpoint valuations at every active cut.
It prevents a probe from assigning a conflicting value to an earlier
test. Execution from rows does not require these probes.

The [eleven programs](inputs/fixtures/Blend.json) cover 461 obligations. In one,
an invalid slice lies in the false arm of a byte comparison with 25.
The earlier comparison with 20 and an intervening shared read make
that arm unreachable. Changing 25 to 17 makes byte 17 a counterexample.
All eleven derive execution via `released_of_valid`.
Shift needs the fact that advancing to index 3 forces the earlier
read at `i + 1` to be at 3. Side and After read immediately before
and at the exclusive end of a write. Then, Else, Both, Nested and Near
test a write in one or both arms, nested joins and an exclusive endpoint.
These eight prove `Guarded` and refute both `Safe` and `Apart`. Fourteen
edits reopen fifteen rows. Overlap uses a reply permitted by the helper
contract. BothBad copies an actual byte that changes the guard outcome.
[BlendReadProof](BlendReadProof.lean) proves the semantic steps of the
native branch read rule. Matching these steps to Rust terms remains
trusted. The [execution examples](BlendRunExamples.lean)
also check changed bytes after grants, declined allocations and faults
at each of the five arithmetic sites.

## Arbitrary numbers of arrays in one mixed call

[WideMixDecode](WideMixDecode.lean) checks a single fallible call with
`n ≥ 3` distinct byte arrays and one moved box. Every slice starts at
the runtime index `i` and has its own constant upper endpoint. The
first loan is shared. On a grant the [helper](WideMixHelper.lean)
writes the boxed byte into the second slice and copies the first
slice's initial byte to every remaining slice. [Replay](WideMixReplay.lean)
uses the decoded calls and helper body. It proves the origin of every
output byte, preservation of lengths and cleanup of the option and
box slots. A refusal leaves the caller unchanged.

[WideMixRelease](WideMixRelease.lean) accounts for exactly `4*n`
obligations, one helper bound, two range checks and one precondition
per loan. [Validity](WideMixValid.lean) is equivalent to checking
`limit < end[j] ≤ size[j]` for every root. The converse constructs a
grant at `i = limit` and satisfies each prefix in order. The
[four- and seven-root programs](inputs/fixtures/WideMix.json) passed 44/44 obligations.
Three source edits each reopen one row. Five Core mutations change a
root, alias slot, loan mode, box transfer or final store. The four-root
execution control checks both allocation outcomes and an empty donor
outside the contract. The proof fixes the common lower operand,
helper body and formal order.

### Disjoint loans from repeated roots

[ScatterMixDecode](ScatterMixDecode.lean) allows `n ≥ 3` slice arguments
to name the same array more than once. Each has its own bounded
runtime start and constant end. [ScatterMixRelease](ScatterMixRelease.lean)
counts `4*n` rows plus one disjointness check per pair of slices on
the same root, including the shared donor. The checks follow formal
argument order. [Validity](ScatterMixValid.lean) requires each largest
start to be strictly below its end, each end to fit the array, and
the two widest possible slices of every such pair to be disjoint.
Touching at an exclusive end is allowed.

[Restoration](ScatterMixRestore.lean) applies all mutable returns to
the caller, including successive updates of the same array.
[ScatterMixOrigin](ScatterMixOrigin.lean) identifies the boxed byte,
the copies from the original shared slice and every unchanged cell.
[Replay](ScatterMixReplay.lean) clears both owning slots. A refused
allocation leaves the caller unchanged.

The [four- and seven-loan cases](inputs/fixtures/ScatterMix.json) use three and four
roots and cover 17 and 32 rows. Three overlap edits each reopen one
disjointness check. Five malformed Core variants change a root, an
alias slot, a loan mode, the box transfer or a helper store. Four
execution checks compare both allocation outcomes on adjacent and
overlapping slices. On a grant the overlap stops the call before the
helper runs.

### Two wide calls around a live byte test

[WovenDecode](WovenDecode.lean) checks two nested countdowns and two
calls on `n ≥ 3` distinct arrays. After decrementing both counters the
caller computes `k = n0 - n1 + c` in signed arithmetic and converts
both `k` and the runtime input `c` to `usize`. The first site attempts
the call at `k`. The [guard](WovenGuard.lean) reads `p1[k]` after
that attempt, so a grant can change the branch decision. A byte below
the threshold triggers the second attempt at `c`. Both sites use the
same constant end for each array.

[WovenOrder](WovenOrder.lean) counts `7*n + 15` rows, with the guard's
bounds check between the two groups of call obligations.
[WovenValid](WovenValid.lean) proves that when both limits are positive,
the least permitted `c` must be at least `v - 1` for inner limit `v`.
Every end must exceed the largest permitted `c` plus `u - 1` for outer
limit `u` and fit its array. Those bounds also suffice for both calls.
[Execution](WovenRun.lean) counts between `i*j` and `2*i*j` allocation
attempts for starting counts `i` and `j`. The [schedule](WovenSchedule.lean)
tracks which positions received a granted write and gives the origin
of every output byte.

The [Four and Five fixtures](inputs/fixtures/Woven.json) passed all 43 and 50 rows
respectively and reproduced their locked releases. In Four,
lowering the minimum bias to zero allows a negative first index.
Shortening the fourth slice can make it empty. The edits target the
first conversion to `usize` and the fourth nonempty-slice precondition.
Five Core edits change the subtraction, guard root, second index,
range alias or box transfer. Five execution checks include a grant
only on the second draw. It writes 99 to `p1[2]`, which suppresses
the next guarded call even though the next allocation is refused.

## Archived packets

The packets under `target/services-02` bind the sources at `75826d8b`,
including the [Core schema](SchemaSyntax.lean). Run their `--archive`
readers from a checkout of that revision and pass the packet paths as
absolute paths. The current schema also records `clear_registers`, so
the readers refuse this tree. The proof modules that need no generated
input compile against it. Recording a new packet needs a fresh run and
a new report digest.

[Windows file and counter proofs](real_goals.md#released-file-and-counter-statements)
check the original file example and the three Echo counter functions.
The corresponding semantic lemmas cover the read window and both
assignments to ordered counters.

[The combined audit](real_goals.md#direct-proofs-of-every-windows-rules-v2-question)
requires a direct proof for each of the 419 Windows rules v2 questions,
including the 199 that the ordinary generator omitted. The
[constructor rule](real_goals.md#ordered-counter-constructors) proves a
separate validity and execution equivalence for ordered records.

[Box allocation inside blocks](data_box_nested.md) checks both branches,
switch arms, loop heads and repeated loop bodies in one activation. It
uses the existing oracle and reserves at most one fresh owner per step.

## Remaining boundary

[Inventory](inventory/src/main.mkt) checks the host operations against both the
typed syntax and the effect model. It detects changes to constructor names
and contract availability. The syntax reader preserves `clear_registers`
and omits its false default on the wire. The private procedure proofs
exclude that attribute. Register clearing needs a machine-code proof.
Semantic correspondence still
requires the validator's typing, ownership and effect checks, an interpretation
of the remaining decoded programs and contracts, a proof relating the Rust
version allocator, joins, loop masks and rule order to the model, and checks
for the production intrinsic and host adapters. Host reply restrictions are
runtime assumptions. Task handle discipline and the full runtime scheduler
trace also need a production bridge. The nested mixed proofs fix the
helper body, the formal modes and one moved box per success. The
weighted guard proof fixes one allocation attempt per innermost
iteration. The interleaved and live branch proofs
allow many attempts at each depth. The finite guard check may consider
unreachable indices. Further work includes relating reachable indices
and coefficients to earlier tests, tracking snapshots whose own addresses
change, and carrying more than two snapshots through nested cuts. Woven
fixes the two sites, two loop levels and signed expression. Combining
general signed expression trees with interleaved branches, repeated
roots and arbitrary call counts remains open. So do comparisons of
computed values, predicates on other types, nested places, further
helper bodies, arbitrary formal modes and multiple moved owners per call.
Partial moves, other noncopy aggregates, allocator and destructor
behavior, indirect calls, mutual recursion, public contract cases and
procedures allowed to diverge remain open. The per-call
simulation hides scheduler metadata, and the snapshot scanner is independent
of the Rust implementation.
The Rust observer and release identity checks remain outside Lean. A change
in that boundary must be reflected in the [task list](../../../../docs/native-proof-tasks.md).

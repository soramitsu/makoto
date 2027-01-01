# Independent audit of native source proofs

This optional maintainer audit uses the pinned Lean kernel to check mathematical models of the embedded Makoto witness checker and statements in Ukehi's actual source logic. Ordinary Makoto compilation, release and verification use the installed Makoto tools. [Native profile](../kotowari/A3-native-linear.md)

The audit distinguishes the original profile-3 release corpus from
profile 4. The [decoder fixtures](../formal/lean/audit/NativeProof/evidence_decoder.sh)
cover both versions, with an optional Boolean `prepared` field whose
canonical spelling is `true` when present. The earlier counts of released
certificates below describe the profile-3 corpus. For either profile, the
[statement generator](../toolchain/obligations/ob_term.mkt) of the toolchain
and the link from each regenerated goal to the original source remain
separate obligations.

The toolchain is written in Makoto, and the source audits below read and run
its modules. An older count that was taken with the Rust implementation, last
at revision `48cecfbf`, is marked as measured with the former Rust program.
Such a count is a record and says nothing about the present modules. Where an
argument stops at the implementation, it stops at the named Makoto module, and
so at what turns this module into a program. That is the Makoto front end, the
C emitter, the C compiler and the
[compiler seed](../toolchain/README.md#start-without-rust).

## Structured control and nested loans

The [three mixed releases](native-proof-tasks.md#s1-control-and-loans-on-2026-12-21)
join nested field slices and scalar loops. [Typed local rules](../formal/lean/audit/S1/LOAN-CONTROL.md)
derive progress and termination on a separate continuation machine,
including jumps to enclosing loops. The proof assumes a particular
borrower interface. The [27-goal application](../formal/lean/audit/S1/LOAN-SPARSE.md)
checks the full statement types and the sparse arithmetic calls,
and evaluates the declared return condition from the decoded Core.
[Static lengths](../formal/lean/audit/S1/LOAN-LENGTHS.md) and
[relational call summaries](../formal/lean/audit/S1/LOAN-SUMMARIES.md)
cover the indicated array, borrower and ranked call fragments.
[Contract inference](../formal/lean/audit/S1/LOAN-RULES.md) and
[Core recognition](../formal/lean/audit/S1/LOAN-RECOGNIZE.md) now
derive the local rules and interface for successful recognition of a
specific family. This includes two production counters and arbitrary
compositions of the supported nested fragments. Recognition checks
the Core bytes independently of production certificate acceptance.
Deriving the semantic rules from arbitrary accepted
Core, specifications and production witnesses remains open.

## Core 0.2 and rules 2

The [mixed-width generator](../formal/lean/audit/S1/CORE-VC.md)
takes a successful projection of the Core bytes, an exact comparison
against the ordered rules-2 inventory and validity of the raw goals.
[CoreVC.from_bytes](../formal/lean/audit/S1/CoreVCRelease.lean)
then proves safe, terminating execution with postconditions for the
accepted private procedures and every admitted argument list. The
literal statement bridge discharges validity for two measured packages
with 21 obligations. Independent native verification and locked
rebuilds check their receipts separately. The general theorem does
not derive validity from the production verifier or establish that
arbitrary printed identifiers elaborate to the intended Lean types.

The [acyclic proof](../formal/lean/audit/S1/CORE-VC-CALLS.md)
derives each callee's behavior by induction on the checked ordering of
procedures. The [recursive proof](../formal/lean/audit/S1/CORE-VC-REC.md)
also permits direct self-calls with decreasing tuples. They prove
existence of a terminal frame and result and agreement of all successful
executions with that result, with or without dynamic entry tests.
The additional releases verified eight and seven statements respectively.
They leave mutually recursive calls, borrowing and arbitrary effects open.

A separate [loop proof](../formal/lean/audit/S1/CORE-VC-LOOP.md)
allows arbitrary finite sequences of top-level while loops with branching
heads and bodies, and proves uniqueness for all budgets at which they
return. The [direct receipt bridge](../formal/lean/audit/S1/CORE-VC-NATIVE.md)
discharges the validity premise for the represented scalar language.
It checks the ordered original terms and all binder positions, derives
validity from kernel replay and composes with the acyclic, recursive
and loop proofs. A well-formed table requires distinct receipt bytes.
The [four checked releases](../formal/lean/audit/S1/CORE-VC-NATIVE.md#direct-receipts-for-calls-loops-and-recursion)
supply 25 native receipts. In the modeled semantics their conclusions
include the exact absolute difference for signed bytes, the loop that
counts an unsigned byte and lexicographic recursion on two unsigned
bytes. The [order proof](../formal/lean/audit/S1/CoreVCNativeOrdered.lean)
shows that permuting the payloads while retaining certification of the
same formatted inventory must preserve them position by position.
The checker also proves successful execution on the short arithmetic
path. It gives no completeness guarantee for failed short checks.
The [identity audit](../formal/lean/audit/S1/CORE-VC-IDENTITY.md)
connects the file octets and statement hashes to the decoded goals
and certified calculations in its supported release format. The
[structured entry](../formal/lean/audit/S1/CORE-VC-STRUCTURED.md)
also regenerates the entry obligations. For the mixed scalar fragment,
[Machine.release](../formal/lean/audit/S1/CoreVCMixedMachine.lean)
derives a finite transition bound and progress at every reachable
prefix. Every call is admitted and every completed call satisfies
its contract. [The release replay](../formal/lean/audit/S1/CORE-VC-MIXED.md)
checks three actual caller programs with 28 receipts. The theorem
assumes a qualified arithmetic kernel. Relating the handwritten
readers, obligation generator and execution rules to the production
modules for all accepted Core remains open. These are the
[obligation generator](../toolchain/obligations/ob_exec.mkt) and the
[interpreter](../toolchain/interp/int_exec.mkt).

The [nested path theorems](../formal/lean/audit/S1/NESTED-LOANS.md)
cover restoration through struct fields, array and vector indices and
terminal slices. The [whole-program instantiations](../formal/lean/audit/S1/nested_loan/PROGRAM.md)
derive `AllGoals` and `Correct` for two specific programs and refute
`AllGoals` for three negative controls. They retain the S1 finite-run
cut alternative. Copy now verifies all ten native receipts, including both
[nested slices](../formal/lean/audit/NativeProof/FIELD-SLICES.md).
Each false program has exactly its refuted obligation open. Combining
the proof for these programs with arbitrary Core features and generated
obligations remains open.

The [ranked loan proof](../formal/lean/audit/S1/nested_loan/BORROW-CHAIN.md)
handles suspended calls and non-tail writeback. For a family of six
in-bounds releases, the [certificate linkage](../formal/lean/audit/S1/nested_loan/BORROW-CERTIFICATE-LINK.md)
binds the 96 certificates to the original statements and checks 222
ordered identities. These proofs use their own loan semantics. The
mixed scalar theorem above does not yet include loaned arguments.

The [field-drop audit](../formal/lean/audit/S1/README.md#field-drops-at-joins)
covers a validator precondition for reasoning about owned values.
A possibly missing field prevents an overlapping read. Replacing an
owning field requires that every incoming path has released it.
Collapsing child holes must preserve any outstanding destructor or
linear move obligation. The bounded comparison exercises actual Core
validation. General agreement of the
[validator's analysis](../toolchain/validate/val_body.mkt) with the abstract
execution rules and soundness of the generated destructors remain open.

The [host table](../formal/lean/audit/S1/inventory/hosts/src/main.mkt) covers all
52 Core operations, including `os_steady_ns`. It compares signatures,
effects, permitted results and write windows. The [reply model](../formal/lean/audit/S1/Host.lean)
allows fresh metadata on each stat call. Proving that each C host
implementation supplies only permitted replies remains open.

The [heap audit](../formal/lean/audit/S1/README.md#heap-contracts-and-direct-calls)
identifies all eleven declared heap contracts with their transition
relations in both directions. It checks typed replies, including the
preservation of contents and capacity on a failed reservation. For the
direct wrappers it also decodes the complete production Core and
verifies argument forwarding and return modes. The other six heap
operations lack these declarations. The compiler rejects attempts to
use those contracts. The separate [storage proof](../formal/lean/audit/S1/README.md#vector-reservation-and-storage)
relates the reservation record and S1 transition to the machine-word
plan over arbitrary request histories. Its process-heap model preserves
the encoded bytes on growth and retires the old generation even when
pointer bits recur. The [owner proof](../formal/lean/audit/S1/HeapOwners.lean)
maintains disjoint byte ranges, access by only one owner, and readback
across interleaved atomic operations. It assumes disjoint initial spans
and fresh, non-wrapping grants. The actual allocator, layouts, raw pointer
access, synchronization and destruction in the C runtime require separate
justification.

The [loan restoration proof](../formal/lean/audit/S1/LOAN-REGIONS.md)
covers an arbitrary number of separated terminal element and range
loans across arrays and vectors. It proves order independence and reads
back the callee's outputs from the caller. It requires successful setup
and local reply formation, including unchanged slice lengths. General
nested projection paths, validation of callee replies and production
obligation generation remain open.

The [task ownership audit](../formal/lean/audit/S1/TASK-RIGHTS.md)
shows how a local transfer proof and an initially empty permission set
establish valid handles throughout an arbitrary schedule. Even when a
new task inherits an existing worker handle, join chains cannot form a
cycle. The stack result uses a compatible primitive driver for host
responsiveness. It does not infer real-time progress, scheduler fairness
or cancellation from a successful proof. Connecting these local
permissions to arbitrary accepted Core programs remains open.

The [S1 audit](../formal/lean/audit/S1/README.md) separates three claims.

1. For every finite interpreted function table with matching signatures
   covering all callable indices, [Package.sound](../formal/lean/audit/S1/Package.lean)
   derives correctness from the obligations. The [forward generator](../formal/lean/audit/S1/Generator.lean)
   agrees with a structural verification condition for every continuation.
   Reached assertions include finite prefixes of diverging executions.
   Total functions require well-founded call and loop orders. The [scheduler](../formal/lean/audit/S1/Stacks.lean)
   allows any interleaving under the stated primitive and result-type rules.
   The base theorem takes handle validity and nonwaiting actions as
   progress premises. [TaskStacks](../formal/lean/audit/S1/TaskStacks.lean)
   derives them under the additional local transfer and host conditions.
2. The [typed projection](../formal/lean/audit/S1/Schema.lean) checks complete
   Core trees by re-encoding them, including spans. It checks selected table
   indices and bounds recursion to 128 levels per family. The
   [arithmetic table proof](../formal/lean/audit/S1/ScalarTable.lean) interprets
   straight-line unsigned 32-bit functions with checked addition, subtraction
   and multiplication. It reconstructs the raw goals and their printed
   statements directly from the decoded functions, contracts and examples.
   The [addition projection](../formal/lean/audit/S1/Production.lean) checks
   a closed Core shape with two variable operand slots and an input bound.
   Lean reconstructs all ordered terms, hypotheses and statement spellings.
   [Release.lean](../formal/lean/audit/S1/Release.lean) proves that the
   observed bytes admit a unique projection and that all admitted inputs
   terminate with the specified sum. The proof includes a concrete schedule.
   The [countdown proof](../formal/lean/audit/S1/FlowRelease.lean) relates
   seven ordered goals to the forward conditions for a loop with a guarded
   call. For the observed program, every admitted seed terminates with
   result zero. [Total.released](../formal/lean/audit/S1/FlowGeneral.lean)
   proves total correctness for every decoded private word table passing
   the static checks and matching a valid inventory. The accumulator uses
   this theorem over the full unsigned 32-bit input range.
   [Extended.released](../formal/lean/audit/S1/FlowExtended.lean) checks
   early returns, labeled jumps, forward calls and direct recursion. Its
   [five fixtures](../formal/lean/audit/S1/render/fixtures/Extended.json) add 31 goals and
   eleven single-goal failures. The [tuple checks](../formal/lean/audit/S1/render/fixtures/Tuple.json)
   add 18 goals and six failures. The [mutable call checks](../formal/lean/audit/S1/render/fixtures/Mutable.json)
   add 18 goals and eight failures. The [loan control cases](../formal/lean/audit/S1/render/fixtures/Control.json)
   add 54 goals and sixteen failures. The [field and range cases](../formal/lean/audit/S1/render/fixtures/Projection.json)
   add 14 goals and ten failures. The [boxed word cases](../formal/lean/audit/S1/render/fixtures/Linear.json)
   add seven goals and six failures. The [dynamic array cases](../formal/lean/audit/S1/render/fixtures/Dynamic.json)
   add 29 goals and twelve failures. The [mixed array calls](../formal/lean/audit/S1/render/templates/ArrayAccepted.lean.in)
   add 197 goals and nineteen failures. The [mixed control cases](../formal/lean/audit/S1/render/templates/CrossAccepted.lean.in)
   add 163 goals and fifteen failures. The [two-array cases](../formal/lean/audit/S1/render/templates/MultiAccepted.lean.in)
   add 52 goals and eleven failures. The [three-array cases](../formal/lean/audit/S1/render/src/chain.mkt)
   add 79 goals and six failures. The [nested mixed cases](../formal/lean/audit/S1/inputs/fixtures/Forest.json)
   add 193 goals and nine failures. The [two-loop cases](../formal/lean/audit/S1/inputs/fixtures/Grid.json)
   add 133 goals and ten false rows in nine edits. The [nested sum cases](../formal/lean/audit/S1/inputs/fixtures/Nest.json)
   add 304 goals and fourteen false rows in thirteen edits. The [weighted cases](../formal/lean/audit/S1/inputs/fixtures/Weighted.json)
   add 330 goals and ten failures. The [signed factor cases](../formal/lean/audit/S1/render/fixtures/SignedScale.json)
   add 42 goals and nine false rows in seven edits. The [interleaved cases](../formal/lean/audit/S1/inputs/fixtures/Interleave.json)
   add 252 goals and seven failures. The [live guard cases](../formal/lean/audit/S1/inputs/fixtures/Dispatch.json)
   add 284 goals and six failures. The [signed slices](../formal/lean/audit/S1/render/fixtures/SignedSlice.json)
   add 42 goals and thirteen false rows in eight edits. The [signed call trees](../formal/lean/audit/S1/inputs/fixtures/Blend.json)
   add 461 goals and fifteen false rows in fourteen edits. Independent signed endpoints
   for a [store](../formal/lean/audit/S1/render/fixtures/DualSlice.json) and a
   [mixed call](../formal/lean/audit/S1/inputs/fixtures/DualMix.json) add 54 goals
   and thirteen false rows in nine edits. The [per-loan cases](../formal/lean/audit/S1/inputs/fixtures/SplitMix.json)
   add 66 goals and seven false rows in three edits. The [snapshot cases](../formal/lean/audit/S1/inputs/fixtures/FrameLoop.json),
   [Deep and Products](../formal/lean/audit/S1/inputs/fixtures/SignedTree.json)
   and [wider calls](../formal/lean/audit/S1/inputs/fixtures/WideMix.json) add 66, 83
   and 44 goals respectively, with one false row in each of nine
   source edits. The [signed range and nested snapshot fixtures](#signed-ranges-and-loop-frames-at-bounded-offsets)
   add 222 goals across five releases and eight false rows in seven
   source edits. The [repeated roots](../formal/lean/audit/S1/inputs/fixtures/ScatterMix.json)
   and [wide nested calls](../formal/lean/audit/S1/inputs/fixtures/Woven.json) add 142 goals
   and five false rows across five edits. Across all 140 fixtures,
   142 source variants pass independent verification and identical
   locked rebuilds. The release gate refuses 248 invalid variants.
   See the [task list](native-proof-tasks.md) for the
   full inventory. Source diagnostics for invalid loans and moves are
   counted separately.
3. The [observer](../formal/lean/audit/S1/observers/production.mkt) and
   [release comparisons](../formal/lean/audit/S1/production.sh) still mediate
   between the installed tools and the checked objects. A general proof
   requires a semantics for all remaining decoded forms, a correspondence
   proof for Ukehi's symbolic execution and declarations, coverage of host and
   synchronization adapters, and a verified connection to each evidence
   format. The [host proof](../formal/lean/audit/S1/Host.lean) establishes
   write confinement under the declared reply restrictions. The 52 operations
   include file and path metadata reads with a 64-byte write window and
   no assumption of repeatable contents. The Core reader retains
   `clear_registers`. Register clearing itself is outside this source model.
   The reply restrictions
   and the [extraction of host clauses](../formal/lean/audit/S1/inventory/hosts/src/main.mkt)
   remain trusted. The [effect proof](../formal/lean/audit/S1/Effects.lean)
   assumes checked primitive and call boundaries. The [binder proof](../formal/lean/audit/S1/Binders.lean)
   requires well-scoped arm declarations and compatible shared identities.
   The [loop proof](../formal/lean/audit/S1/Masks.lean) derives pre-head
   initialization from structural paths given the primitive effects.
   For the private word fragment, [FlowFrame](../formal/lean/audit/S1/FlowFrame.lean)
   checks the written roots over actual resumed executions.
   [FlowCompose](../formal/lean/audit/S1/FlowCompose.lean) supplies the
   selected arm's valuation and [FlowIteration](../formal/lean/audit/S1/FlowIteration.lean)
   proves the invariant at reached heads.
   [FlowRounds](../formal/lean/audit/S1/FlowRounds.lean) uses the target
   loop's saved rank for each continue and
   [FlowExits](../formal/lean/audit/S1/FlowExits.lean) checks the selected
   exit with shared declarations in allocation order.
   [FlowRecursion](../formal/lean/audit/S1/FlowRecursion.lean) checks
   the callee measure against the immutable entry arguments.
   [FlowTuple](../formal/lean/audit/S1/FlowTuple.lean) requires exact equality
   of earlier components and a strict decrease from a nonnegative value
   at the selected position. Later components may reset.
   [MutRelease](../formal/lean/audit/S1/MutRelease.lean) proves total
   correctness with whole-word loans. [MutBranch](../formal/lean/audit/S1/MutBranch.lean)
   joins the surviving paths. [MutLoop](../formal/lean/audit/S1/MutLoop.lean)
   carries changes to loaned roots through cuts, exits and targeted
   continues. [MutCall](../formal/lean/audit/S1/MutCall.lean) checks
   recursion against the entry measure and restores exclusive roots.
   [MutJumps](../formal/lean/audit/S1/MutJumps.lean) checks every return
   against the entry and final states.
   [ProjectionRelease](../formal/lean/audit/S1/ProjectionRelease.lean)
   characterizes validity of the observed rules for two restricted
   function tables with literal stores to borrowed fields or slices.
   The [execution proof](../formal/lean/audit/S1/ProjectionExec.lean)
   checks both orders of writeback. The range caller promises only
   length preservation. The proof that all other bytes are unchanged
   follows from the decoded stores and frame operations.
   [DynamicTotal](../formal/lean/audit/S1/DynamicTotal.lean) checks a
   guard, a countdown loop and a direct self-call in the frame interpreter.
   Each writes a byte through an indexed element or through the first
   position of a slice with a computed start and a literal upper bound.
   The proof identifies the written indices and preserves every other
   element of the input array.
   [DynamicRelease](../formal/lean/audit/S1/DynamicRelease.lean) binds
   that result to the decoded tables and observed rows. The helper has
   no postcondition specifying byte values. The exact writes follow
   from executing its decoded store. A separate [frame theorem](../formal/lean/audit/S1/DynamicFrame.lean)
   covers successful runs through nested control and recursive reborrows
   under explicit primitive and call assumptions.
   [MixedPaths](../formal/lean/audit/S1/MixedPaths.lean) checks the
   disjointness tests for general projections given the correspondence
   between frame slots and current symbolic values.
   [ArrayRelease](../formal/lean/audit/S1/ArrayRelease.lean) establishes
   that correspondence for one direct call on a byte array with computed
   bounds and a variable number of references and values. It checks
   argument binding, the helper store, optional consumption of a boxed
   byte and order-independent restoration. The [two boxed stores](../formal/lean/audit/S1/ArrayStores.lean)
   have identical valid obligations and different effects. Core decoding
   supplies the distinction. The [general call rule](../formal/lean/audit/S1/MixedTrace.lean)
   still requires validated modes and effects, a proved callee contract
   and sufficient write-back and termination conditions.
   [CrossRelease](../formal/lean/audit/S1/CrossRelease.lean) connects
   complete inventories to one mixed slice site in a branch, a countdown
   loop or a directly recursive function. Validity characterizes the
   arithmetic, separation, access, descent and length conditions.
   [CrossTotal](../formal/lean/audit/S1/CrossTotal.lean) proves exact
   writes for arbitrary patterns of successful and failed allocations.
   The [allocation proof](../formal/lean/audit/S1/CrossAlignment.lean)
   connects the modeled heap result to the option premises and the
   selected switch arm. The allocator and actual reclamation of memory
   remain outside the model.
   [MultiRelease](../formal/lean/audit/S1/MultiRelease.lean) connects
   sequences of calls and nested positive upper-bound guards to two
   independently sized arrays in each of the three control forms.
   Each helper borrows one mutable byte per root. The first uses the
   cursor for both indices. Subsequent calls may reverse the roots
   and use a literal first index. The [order proof](../formal/lean/audit/S1/MultiOrder.lean)
   pairs all bounds IDs with decoded calls. [Replay](../formal/lean/audit/S1/MultiReplay.lean)
   reads the argument plans and helper assignments from Core and uses
   the decoded shape for guards and index operands. It proves exact
   outputs and preservation of untouched cells for this transfer helper.
   Nonempty else arms, nested loops and repeated transfers of multiple
   moved owners remain outside this family.
   [ChainRelease](../formal/lean/audit/S1/ChainRelease.lean) handles
   repeated allocation switches with a shared slice, two mutable slices
   and a moved byte box on success. Each site can change which of the
   three distinct roots it reads and which two it writes. The decoded
   call plans and helper body determine the transfers. The decoded shape
   supplies the outer control, switches and range endpoints.
   [ChainSchedule](../formal/lean/audit/S1/ChainSchedule.lean) relates
   the counter and site choices to a sequential heap oracle. Every
   attempt consumes an answer. Starting from the arguments, the proof
   establishes the three output arrays and emptiness of the option and
   box slots. It assumes the modeled heap operation and leaves physical
   allocation and reclamation open.
   [ForestRelease](../formal/lean/audit/S1/ForestRelease.lean) generalizes
   the caller to any finite list of arrays. Both endpoints of each slice
   are checked additions to the current counter. Calls may repeat inside
   nested conditionals, in either arm and after a join. The outer body
   runs once, in a countdown loop, or under direct recursion.
   [ForestOrder](../formal/lean/audit/S1/ForestOrder.lean) relates the loop
   cut to exclusive loans in the decoded plans. The proof retains the
   incoming version of a shared-only root. Validity of the matched rows
   is equivalent to the counter interval check and the declared output
   lengths. [ForestReplay](../formal/lean/audit/S1/ForestReplay.lean)
   executes decoded call plans and the helper statements. Control and
   range expressions use the checked projection. The proof assumes the
   same modeled heap and a fixed helper with three distinct slice roots
   and a single moved box.
   [GridRelease](../formal/lean/audit/S1/GridRelease.lean) checks two
   nested countdowns with one byte comparison and an allocation in
   each arm. The checked guard index and each slice endpoint may
   independently use either counter plus an offset. [GridReach](../formal/lean/audit/S1/GridReach.lean)
   derives the read bound before using a chosen byte to reach a branch.
   For a zero threshold only the false arm needs valid ranges.
   [GridRun](../formal/lean/audit/S1/GridRun.lean) threads the current
   arrays and allocation cursor through both loops. It proves byte
   provenance and cleanup of the owning slots for every allocation
   schedule. The same helper and heap assumptions apply.
   [NestRelease](../formal/lean/audit/S1/NestRelease.lean) generalizes
   this to a list of countdowns. Each level adds its decremented
   counter to a checked running sum. The decision retains the dependence
   between that sum and the innermost counter. Guards compare bytes
   from two distinct roots and may combine two comparisons on four
   distinct roots with `&&` or `||`. This independence permits the
   [valuation proof](../formal/lean/audit/S1/NestLogic.lean) to exercise
   the second comparison and either final branch. The [execution proof](../formal/lean/audit/S1/NestRunShort.lean)
   checks the short-circuit path separately. The induction is independent
   of depth within the existing Core reader's limits.
   [WeightedRelease](../formal/lean/audit/S1/WeightedRelease.lean) allows
   a literal unsigned weight and bias at each level. It covers arbitrary
   trees of negation, conjunction and disjunction over all six byte
   comparisons. The [valuation proof](../formal/lean/audit/S1/WeightedNecessary.lean)
   preserves equality of repeated reads from the same cell and requires
   safety only for the reached reads and selected call. Validity of
   the matched rows is equivalent to this condition at every permitted
   loop cut, including the arithmetic checks and length contracts.
   The [interval check](../formal/lean/audit/S1/WeightedInterval.lean)
   used by the examples is sufficient and can be conservative.
   [Execution](../formal/lean/audit/S1/WeightedRun.lean) re-evaluates
   each guard on the current arrays. The same helper and heap assumptions
   apply. [SignedScaleRelease](../formal/lean/audit/S1/SignedScaleRelease.lean)
   proves a separate signed countdown with a runtime factor and bias.
   The product and sum each require an `i64` range check. Signed integer
   literals are enabled explicitly for this scalar inventory and for
   [signed slices](../formal/lean/audit/S1/SignedSliceRelease.lean).
   The latter uses four corner products to bound two independently
   varying factors. It checks each signed operation, both conversions
   to `usize`, the nonempty slice and the helper's byte postcondition.
   [Writeback](../formal/lean/audit/S1/SignedSliceRun.lean) preserves the
   other bytes of the fixed array.
   [InterleaveRelease](../formal/lean/audit/S1/InterleaveRelease.lean)
   permits mixed calls before, inside and after nested countdowns. It
   checks a shared runtime unsigned multiplier at each positive cut.
   Each level can add the product to its parent index. The
   [valuation](../formal/lean/audit/S1/InterleaveReach.lean) preserves
   the parent and product together until the checked sum.
   The [converse](../formal/lean/audit/S1/InterleaveNecessary.lean)
   uses independently chosen cuts and allocation outcomes. These are
   models of the generated hypotheses and need not be concrete runs.
   The [execution proof](../formal/lean/audit/S1/InterleaveRun.lean)
   checks the actual iteration counts and allocation order separately.
   [DispatchRelease](../formal/lean/audit/S1/DispatchRelease.lean)
   models mixed calls, branches and countdowns in arbitrary order. Its
   decoder requires independent active guard roots and thresholds from
   1 to 255. The [converse](../formal/lean/audit/S1/DispatchNecessary.lean)
   uses arrays of zeroes or 255s and earlier allocation failures to
   exercise either arm. At a loop cut only written roots can receive
   new colors. [Execution](../formal/lean/audit/S1/DispatchRun.lean)
   instead computes the schedule from current bytes and actual draws.
   [BlendRelease](../formal/lean/audit/S1/BlendRelease.lean) checks
   signed runtime weights and live byte guards in one call tree. Each
   level selects a coefficient by the decoded multiplier operand.
   [Guard feasibility](../formal/lean/audit/S1/BlendFeasible.lean) is
   exact for retained tests of the same cell with a prior byte witness.
   The [row proof](../formal/lean/audit/S1/BlendSufficient.lean) and
   [execution proof](../formal/lean/audit/S1/BlendRun.lean) use absolute
   addresses at each possible index. Comparisons survive a direct call
   outside both writable ranges. At a [join](../formal/lean/audit/S1/BlendJoin.lean)
   a test survives when both arms preserve the cell. At a loop cut
   the check still forgets written roots. [Execution from rows](../formal/lean/audit/S1/BlendActualRelease.lean)
   requires neither address separation nor a separate safety proof.
   The [induction](../formal/lean/audit/S1/BlendDerive.lean) uses actual
   bytes, coefficients and allocation outcomes to realize reached
   premises. It recovers intermediate bounds, byte provenance and length
   contracts. [Address separation](../formal/lean/audit/S1/BlendNestedReach.lean)
   remains a premise of the [interval equivalence](../formal/lean/audit/S1/BlendNested.lean).
   [DualSlice](../formal/lean/audit/S1/DualSliceRelease.lean) proves the
   two independent signed endpoint calculations safe exactly when their
   corner checks hold. [DualMix](../formal/lean/audit/S1/DualMixRelease.lean)
   covers a shared dynamic window on three distinct equal-length arrays.
   [SplitMix](../formal/lean/audit/S1/SplitMixRelease.lean) checks six
   independent signed offsets and three distinct array lengths at one
   helper site under two countdowns. It fixes a common counter sum
   and checks all casts before either loop.
   [FrameLoop](../formal/lean/audit/S1/FrameLoopRelease.lean) checks the
   explicit snapshot invariant at entry, preservation and exit. It
   covers an unchanged cell on either writable root of one mixed call.
   [MultiFrame](../formal/lean/audit/S1/MultiFrameRelease.lean) checks
   two simultaneous snapshot invariants across two nested loop cuts.
   [SignedTree](../formal/lean/audit/S1/SignedTreeRelease.lean) covers
   arbitrary countdown depth at one site with six independently computed
   endpoints. Its checked operators are addition, subtraction,
   multiplication, truncating division, remainder and casts.
   [LoopCells](../formal/lean/audit/S1/LoopCells.lean)
   proves prefix preservation under exclusion from the writable ranges.
   That execution property alone cannot add an invariant to a generated
   row. [WideMix](../formal/lean/audit/S1/WideMixRelease.lean) covers
   arbitrary arity with one shared source followed by distinct exclusive
   roots, a common lower index and individual constant upper bounds.
   [ScatterMix](../formal/lean/audit/S1/ScatterMixRelease.lean) handles
   same-root disjointness and independent runtime lower bounds at one site.
   [Woven](../formal/lean/audit/S1/WovenRelease.lean) covers two wide
   calls on distinct roots in nested loops. The second call depends on
   a byte read after the first attempt.
   A general proof of the [generator](../toolchain/obligations/ob_exec.mkt)
   remains open.
   The [length search](../toolchain/nativesearch/ns_tree.mkt)
   proposes an existing premise split followed by option constructor
   splits. The native tree checker regenerates both children at each
   split and checks all leaves. The search has no role in verification.
   [LinearRelease](../formal/lean/audit/S1/LinearRelease.lean) derives
   payload correctness and ownership safety from two projections of
   each private by-value procedure. The ownership proof permits arbitrary
   call results and checks that returns leave no live boxes. It does
   not establish heap reclamation. Projected calls through arbitrary
   control flow, partial moves and other noncopy aggregates remain open.
   A universal correspondence with the production modules remains open. The constructor
   inventory only detects drift. The audit makes no production promotion,
   machine-code refinement or change to the trust assigned to a profile.

## Checks that lapse in the Core validator

The Core validator is part of the trusted base of a native certificate. Ukehi
raises an obligation at a bounds, range or variant check, and none at the later
use, because validated Core keeps a check only while its place cannot have
changed. That rule was too weak in three ways:

- A new check of a `Vec` also renewed an index that had been checked against an
  earlier length.
- A change of an element through one index kept the facts about the same element
  under another index, and allowed a write below an element that was dropped.
- An exclusive loan of a range of vectors kept the lengths of those vectors.

At `5b1c1a10` every obligation of `replace` in the
[regression test](../toolchain/package-tests/stale-index.sh) was proved, and its
release wrote eight bytes outside its heap block. This was observed with the
former Rust compiler. The rules are stated in
[ch. 03 §6.3](../kotowari/03-core.md), and the front end reports `E0668`.
Replay a certificate that was made before this repair with the repaired
compiler, which validates the Core again.

Ordinary source reached one of the three errors. An error in Ukehi, which refused
all writes below a payload, hid another. No source program is known for the third.
The [ledger](assurance-ledger.md) records them as NP-06 and NP-07. No released
Norito, SHA-2 or fixture goal changed. The
[program search](../formal/search/README.md) looks for further errors of this kind
in the front end, the validator, Ukehi and the goal translation.

```sh
sh toolchain/validate/check.sh
sh toolchain/package-tests/check.sh target/toolchain/makoto-seed stale-index
```

## Variables with one identity in the goal evaluator

The proof rules look a variable up by its identity and do not track which binder is
nearest. Ukehi can copy a term, so one identity can stand for two variables at one
place of a goal. The evaluator read such a goal wrongly in two ways:

- It replaced the variable of a quantifier by the value of a goal variable. The goal
  `x = 0 ⊢ ∀ x, x = 0`, with one identity for both, was accepted.
- When the name of a `Some` arm was in use, it skipped that arm and assumed the body
  of a later one.

The checker now refuses a goal in which an identity repeats in scope. It tests the
regenerated goal, the prepared goal, each subgoal and the input of each translation.
[Scopes](../toolchain/nativeproof/np_goal.mkt) An arm whose name is in use yields no fact.
Opening a quantifier gives its copies in the premises new identities. No source program
is known to reach either error. A repository audit found both, not an outside review.

```sh
sh toolchain/nativeproof/check.sh target/toolchain/makoto-seed programs cases
bash formal/lean/audit/NativeProof/evidence_decoder.sh --wire
```

## Writes below a payload

Ukehi refused each write below an in-place payload binding with the internal error
`U0002`, because it asked for the type of the payload record itself. It now raises the
refinement obligations of the components on the path and skips that record. The change
depends on the validator repair above. With the older validator, a proved release
could write through a null pointer after another index had removed the payload.
The tests check that such programs are refused. They do not repeat the write.

## Pure contract models under profile 4

[Pure contract models](../kotowari/A3-native-linear.md#pure-contract-models)
bind an algorithm for all admissible arguments, including its mutable
post-state. The reference for each linked function is the executable
definition in the previous checked release. The [pins](../libraries/studies/host-callers/contracts/models.tsv)
are fixed source inputs. Verification reconstructs the complete graph and
compares its digest before using any instance.

This interpretation trusts the [graph encoder](../toolchain/interp/int_model.mkt),
the Core digest domain and collision resistance, in addition to the
interpreter and projection assumptions below. The encoder must preserve
the meaning of each reachable operation, constant, type and write,
including aliasing and recursive edges. Its renumbering and erasure need
an independent semantics-preservation proof. Matching pins say nothing
about conformance to an external specification or the correctness of
a different algorithm. The independent receipt reader checks selector
routing and wire data. It does not prove the encoder or transfer sound.

The compiler applies the relation at concrete calls in eligible tests
and [symbolically in ordinary functions](../kotowari/A3-native-linear.md#symbolic-callers).
The [symbolic executor](../toolchain/obligations/ob_exec.mkt)
must preserve the entry snapshot, guard each path and attach the entire
result and mutable output tuple to the same return. Ordinary witnesses
forget the new facts and their private binders. Symbolic witnesses are
checked against the regenerated goal. No evidence supplies the caller
state, model graph or expected value of an assertion.

The [Lean argument](../formal/lean/audit/NativeProof/SymbolicModels.lean)
covers pure call congruence, guarded return summaries and erasure under
explicit path simulation and freshness hypotheses. Instantiating these
hypotheses for arbitrary executions of the production modules remains a
trust boundary.
A helper postcondition or loop invariant may support a caller while the
corresponding callee obligation is open. Only complete package replay
and the assumption ledger establish the release gate. The arithmetic
checker is unchanged.
[Source replay and ARM64 qualification](arm64-qualification-inventory.md)
have distinct trust boundaries.

The [symbolic receipt audit](../formal/lean/audit/NativeProof/symbolic_receipt.sh)
builds and verifies a [small library](../formal/lean/audit/NativeProof/symbolic_window.mkt)
with Lean outside the native tool path. It checks the ordered goal and
evidence digests and the selected profile at every site. Lean then checks
each original implication, compares its conclusion to a separately written
claim without any premises, and checks all the hypotheses and the claim
together for every admissible input reaching the site. The last check
uses explicit values for local binders and source domains written independently
of the generated conditions. In particular the inactive branch includes
`u32::MAX`. Replacing the model premise by `False` leaves the implication
provable but prevents a witness even at zero. These checks are specific
to this fixture. General path simulation and freshness are still assumed.

## Finite contracts under profile 4

[Finite equations](../kotowari/A3-native-linear.md#finite-function-contracts)
extend the trusted rules-2 translation for programs that declare them.
The [callee check and caller transfer](../toolchain/interp/int_contract.mkt)
play different roles. The first compares each equation with a bounded
pure Core computation. The second resolves calls from the checked table
alone. [Projection](../toolchain/obligations/ob_contract.mkt) binds reached
values to the versions at the assertion. The [ground checker](../toolchain/obligations/ob_ground.mkt)
consumes the resulting logical hypothesis and the original claim.

The arithmetic proof covers the prepared goal. The bootstrap additionally
trusts value decoding and typing, the interpreter, erasure of proof-only
state, determinism, mutable argument binding and write-back, exhaustive
transfer, variable projection and ground evaluation. The evidence reader
can check the shape and identity of a prepared certificate without proving
that these operations are sound. An independent proof still needs to relate
the typed equations to the Core call semantics and show that every reached
state satisfies one projected disjunct. In particular, unreachability
requires a completed transfer. Failure to find a case cannot prove it.

The [contract tests](../toolchain/package-tests/proof-contracts.sh) and the
[release test](../toolchain/package-tests/proof-contracts-release.sh) exercise
both loop visits, mutable outputs, an unreachable assertion, a reachable
false assertion, a failed precondition, absent and unused false equations,
a different implementation satisfying both equations, changed evidence,
locked rebuild and verification with Lean hidden. [Substitution tests](../toolchain/driver/dr_compat_check.sh)
exercise extension, removal and positional layout changes. The
[ARM64 inventory](arm64-qualification-inventory.md) covers a separate
question about generated machine code.

## Closed assertions under profile 5

The [closed-test rule](../kotowari/A3-native-linear.md#6-closed-test-assertions)
retains the modular checker and adds a distinct top-level receipt for complete
reductions of deterministic tests. Its trusted base includes the eligibility
scan, canonical statement and site mapping, Core interpreter and strict
specification evaluator. The arithmetic reader audits below cover the
modular route. The new reduction requires separate checks of determinism,
erasure, evaluation and correspondence to Core. These remain independent
formal proof obligations. A test-specific reduction gives no theorem about
other inputs or the [linked machine instructions](arm64-qualification-inventory.md).

## Trait refinement under profile 4

The [front end](../toolchain/front/fr_items.mkt) selects a concrete
implementation and binds its contract to the trait parameters by position.
When the implementation states its own contract,
[Ukehi](../toolchain/obligations/ob_items.mkt) checks each of its requirements
under the trait's input conditions. For each trait guarantee it starts from
arbitrary well-formed outputs and final mutable referents satisfying the
implementation's guarantees. A stronger fact seen in the body cannot stand
in for a missing postcondition. The
[trait tests](../toolchain/package-tests/service-traits.sh) leave the goal
open when an implementation requires more or guarantees less than its trait.
The [release test](../toolchain/package-tests/proof-traits.sh) replays the
goals of an accepted implementation. A control of the former Rust generator
also showed that an edited clause origin cannot introduce an extra
hypothesis. It has not been repeated with the Makoto generator.

Definition lookup keeps the original qualified member name. The Lean printer
encodes this name only when emitting an identifier. The
[independent printer](../formal/lean/audit/NativeProof/StatementPrinter.lean)
reconstructs that spelling from the unescaped name. The input-bound, mutable
setter and reflexivity controls reproduced all 11 released statements.
The typed readers, one of them the former Rust reader, agreed on 134 controls
and accepted all 11 certificates.
Agreement on statements
and successful arithmetic replay leave selection of the implementation,
binding of `Self`, copying of default bodies and translation of trait contracts
in the trusted Makoto front end and Ukehi. These tests give no machine-code
refinement result.

## Contiguous write-backs under profile 4

The [contiguous splice theorem](../formal/lean/audit/NativeProof/ContiguousSplice.lean)
starts with two writes to adjacent intervals covering the entire original
list. Each replacement must have the width of its interval. The theorem
proves that the final list is the concatenation of the replacements, its
length is unchanged and each output subrange recovers the corresponding
replacement. Each original subrange equals the slice passed to the call.
These equations include empty intervals and imply equality of reads at
every integer index, including out-of-range reads.

The proof uses `Makoto.Seq`, the [splice definition](../formal/lean/audit/NativeProof/GuardedSplice.lean)
and a local definition of `list_slice` from [A1 §11.2](../kotowari/A1-logic-encoding.md).
The [prelude correspondence](../formal/lean/audit/NativeProof/ServicePrelude.lean)
identifies both operations with the definitions in `Makoto.V2`.
Seven counterexamples cover a gap, an overlap, a missing prefix or suffix,
each wrong replacement width and a negative slice start. Lean 4.30.0 and
`leanchecker` accepted the proof with only `propext` and `Quot.sound`.
The [fact selection proof](../formal/lean/audit/NativeProof/SpliceSelection.lean)
extracts those guards from true hypotheses in a single environment.
It splits top-level conjunctions, follows aliases through an intermediate
equality and establishes the four subrange equations for the selected
split. The remaining link to the [recognizer](../toolchain/nativeproof/np_prepare.mkt)
is the translation of real syntax into that fact model, including the
identity and scope of the terms each name represents.
The [guard extractor](../formal/lean/audit/NativeProof/splice_selection.sh)
lifts the seven tests from `add_split` on a closed double splice.
Lean checks that the resulting Boolean expression equals the proved selector.
The audit detects 15 edits to the Makoto source, including dropping any one
of the seven guards, swapping endpoints or reading under disjunction.

The [release statement audit](../formal/lean/audit/NativeProof/service_sources.sh)
checks this result directly for the three released `split::merge` goals.
After verification it reconstructs the original statements from syntax,
derives the cut and width equations from their hypotheses, and rewrites
the conclusions using the contiguous write-back theorem. This proves
the two ordering premises and the count premise without trusting the
recognizer's choice of aliases. Lean and `leanchecker` checked the definitions
and all three propositions. The same audit covers every bounds-selected
statement on the four service fixtures, including two of the write-backs.

| Package | Bounds | Contiguous | Distinct statements proved | Changed receipts rejected |
| --- | ---: | ---: | ---: | ---: |
| fees | 62 | 0 | 62 | 4 |
| settlement | 1 | 0 | 1 | 4 |
| split | 28 | 3 | 29 | 8 |
| echo | 6 | 0 | 6 | 4 |

The [reproduction commands](native-proof-tasks.md#local-results-on-2026-12-12)
use the matching release verifier and observer. Each control recomputes
the evidence address after changing a selector, weight, profile or
preparation flag. These checks cover the pinned statements. General
recognizer soundness and source-to-Core correspondence remain open.

The [wire audit](../formal/lean/audit/NativeProof/evidence_wire.sh) and
[identity audit](../formal/lean/audit/NativeProof/receipt_identity.sh) allow
the exact certificate profiles `makoto-linear/4-contiguous/1`,
`makoto-linear/4-guarded-push/1`, `makoto-linear/4-host-equality/1`,
`makoto-linear/4-crypto-equality/1`,
`makoto-linear/4-closed-constructor/1`, `makoto-linear/4-guarded-data/1`,
`makoto-linear/4-finite-collections/1`, `makoto-linear/4-record-cases/1`,
`makoto-linear/4-constructor-equality/1`, `makoto-linear/4-record-sequences/1`,
`makoto-linear/4-finite-contracts/1`, `makoto-linear/4-contract-models/1`,
`makoto-linear/4-symbolic-models/1`,
`makoto-linear/4-closed-store/1`, `makoto-linear/4-record-paths/1`,
`makoto-linear/4-structural-wf/1`, `makoto-linear/4-fold-step/1`,
`makoto-linear/4-map-cancel/1`, `makoto-linear/4-map-updates/1`,
`makoto-linear/4-record-concat/1`, `makoto-linear/4-joined-reads/1`,
`makoto-linear/4-branch-reads/1`, `makoto-linear/4-vector-slice/1`,
`makoto-linear/4-field-slice/1`, `makoto-linear/4-frame-reads/1`,
`makoto-linear/4-signed-ranges/1`, `makoto-linear/4-offset-frames/1` and
`makoto-linear/4-big-integers/1`
only when the Ofuda uses
`makoto-linear/4` and the certificate has `prepared: true`.
The replay base, obligation ID and original goal digest must still match.
The [vector-slice proof](../formal/lean/audit/NativeProof/VectorSlice.lean)
reduces a positive window length to three inequalities on its original
endpoints and vector length. The [receipt audit](../formal/lean/audit/NativeProof/vector_slice_receipt.sh)
checks those inequalities from the production premises in the vector
fixture and separately checks the constant contradiction witness.
The witness alone cannot supply the bounds.
The [record-field audit](../formal/lean/audit/NativeProof/FIELD-SLICES.md)
recovers the exact length from an unconditional premise about the same
projection. It checks the two serialized witnesses, all four signed
matrices and their ordered premises against the original Copy goals.
The general lemmas require agreement on the projected types, paths and
length facts. Their extraction from arbitrary prepared goals by the
[production matcher](../toolchain/nativeproof/np_record_paths.mkt) remains
trusted.
The [routing proof](../formal/lean/audit/NativeProof/EvidencePreparation.lean)
characterizes the allowed profile and flag pairs. It preserves the original
base, ID and digest while directing the arithmetic check to the selected
goal. It also shows that accepted evidence using `lifted_products`, as its
translation, a component or a step, has the big integer identity. The [rules-2 identity proof](../formal/lean/audit/NativeProof/ServiceReceipt.lean)
ties this route to the statement at the specified inventory position.
The goal preparation functions and the branch generator are inputs to the
model. A proof that the selected goal implies the original claim still
depends on the particular transformation. See the
[audit commands and limits](native-proof-tasks.md#independent-audit-boundary).

For joined reads, [the list proof](../formal/lean/audit/S1/BlendCells.lean)
allows arbitrary elements in a length-preserving reply. The disjunction
must cover both alternatives, and only the write branch needs to establish
the window bounds, width and exclusion of the observed index. The
[production matcher](../toolchain/nativeproof/np_joined.mkt), in `joined`,
remains trusted to select the right equations. The After release used this
profile for `main::fill#s26.bounds.2`. Both readers accepted all 37 receipts.
Removing the prepared flag, changing to either plain version 4 or guarded
data, and zeroing weights each failed replay after rehashing.

For branch reads, [ReadPath.sound](../formal/lean/audit/S1/BlendReadProof.lean)
proves preservation at one index through aliases, length-preserving
splices outside the index and nested joins. Every split needs a covering
disjunction in its own context. Both alternatives must preserve the read.
The [production matcher](../toolchain/nativeproof/np_joined.mkt), in `branches`,
remains trusted to identify these premises. It cannot infer preservation
across a loop cut that supplies a fresh array without a frame condition.

The [Both fixture](../formal/lean/audit/S1/inputs/fixtures/Blend.json) used
`makoto-linear/4-branch-reads/1` for `main::fill#s43.bounds.2`. The two
typed readers, one of them the former Rust reader, agreed on 929 controls
and accepted all 54 certificates, including 11 prepared certificates. The locked rebuild reproduced the
release bytes. Four independent changes selected the joined-read profile,
selected plain version 4, removed the preparation flag or zeroed the
weights. The verifier rejected each rehashed certificate with `K0402`
at the same obligation.

For loop frame reads the claim selects a closed read and a snapshot.
The matcher requires an earlier equality to the same snapshot at the
same index and reconstructs the path using only premises. The
[preservation proof](../formal/lean/audit/S1/FrameLoopRows.lean) checks
both outcomes of the splice. The two readers, one of them the former Rust
reader, agreed on 988 controls and accepted all 33 certificates in the Left release, including five
prepared certificates. Selecting the branch-read profile or plain
version 4, removing the flag and zeroing weights each led to `K0402`
at `main::fill#s1.invariant_preserved.2` after rehashing. The matcher
remains trusted. Entry and preservation are separate obligations.

## Integers of any size

`makoto-linear/4-big-integers/1` enlarges the trusted translation by the
[preparation](../toolchain/nativeproof/np_big_integers.mkt), its
[exact evaluator](../toolchain/nativeproof/np_exact.mkt) and the
[lifted rows](../toolchain/nativeproof/np_lifted.mkt). The
[big integer arithmetic](../toolchain/obligations/ob_big.mkt) of the toolchain
becomes trusted for closed arithmetic, as it already was for literals. It takes
the place of `num-bigint` in the former Rust program. The embedded
checker, its audited Core digest and the matrices of all other evidence are
unchanged. The [simplex search](../toolchain/nativesearch/ns_simplex.mkt)
is untrusted.

[BigIntegers.lean](../formal/lean/audit/NativeProof/BigIntegers.lean) proves the
facts that the preparation adds: both kinds of quotient and remainder, negative
and zero divisors, powers of two, distribution over a conditional, corner bounds,
products and squares. It also proves that every signed width containing both
operands gives a bitwise operation the same value. The statements about the
constants are closed comparisons, which the verifier evaluates before it adds
them. Lean does not check the Makoto code that applies these facts.

The [semantic tests](../toolchain/nativeproof/cases/random.cases)
evaluate random goals and their preparations with a
[separate evaluator](../toolchain/nativeproof/np_random.mkt). Under
the canonical assignment the added premises hold and the truth of the goal is
preserved. A second test does the same for the lifted rows of each branch. These
are tests of the translator. They accept no proposition.

## Signed ranges and loop frames at bounded offsets

The [signed interval lemmas](../formal/lean/audit/S1/SignedTreeIntervals.lean)
prove both enclosures used by `makoto-linear/4-signed-ranges/1`. Given
bounds on both operands and a divisor interval excluding zero, the four
corner quotients enclose every quotient truncated toward zero. The
remainder has the dividend's sign or is zero. Its magnitude is at most
the dividend's magnitude and strictly less than the divisor's.
[SignedTreeDivision](../formal/lean/audit/S1/SignedTreeDivision.lean)
derives signed 64-bit result bounds from the operand types and the
`div_zero` check. Both instructions reject the operand pair `(MIN, −1)`
even though its mathematical remainder is zero. [The execution proof](../formal/lean/audit/S1/SignedTreeDivisionControls.lean)
checks the exact fault site and proves that arithmetic and all six
endpoint casts succeed exactly when their checks pass.

For `makoto-linear/4-offset-frames/1`, the watched cell stays at a fixed
offset from the input index while the splice moves with both loop
counters. [MultiFrameCells](../formal/lean/audit/S1/MultiFrameCells.lean)
derives exclusion from the actual endpoint equations and proves both
reads unchanged for arbitrary length-preserving replies and refused
allocations. The two [snapshot fixtures](../formal/lean/audit/S1/inputs/fixtures/MultiFrame.json)
place the watched cells before and at or beyond the end of the possible
writes, reversing the roles of the destination roots between fixtures.
Both use the new profile for `main::fill#s6.invariant_preserved.2` and
`main::fill#s6.invariant_preserved.3`.

Both profiles trust the [interval pass](../toolchain/nativeproof/np_joined.mkt)
to extract the applicable premises, follow assignments and compute the
bounds with checked arithmetic. The frame proof also trusts the
path matcher `frame` in the same module to keep facts local to the selected branch. Signed assignments get
96 visits per right-hand side and frame checks get 48 per endpoint.
Each context permits at most 288 conjuncts.
The [replay rules](../kotowari/A3-native-linear.md#5-profile-makoto-linear4-02)
specify the remaining limits. The Lean results cover the interval
formulas and decoded programs. General correctness of the goal
preparation in `toolchain/nativeproof` and of the source-to-Core translation
remains open.

Frozen Kamotsu `5a141fb9…8e6530e3` built, independently verified and
reproduced all six releases byte for byte under their locks, with empty
assumption ledgers. The [typed readers](../formal/lean/audit/NativeProof/evidence_read.sh)
agreed on 1,112 controls and accepted all 249 released certificates.
The prepared count includes the two new identities and ordinary prepared
version 4 evidence.

| Input | Certificates | Prepared | Signed ranges | Offset frames |
| --- | ---: | ---: | ---: | ---: |
| Single loop, `−7 ≤ x ≤ −5`, divisor 2 | 27 | 6 | 4 | 0 |
| Quotient, divisors 2 and 3 | 33 | 6 | 4 | 0 |
| NegativeDivisor, divisors −2 and −1 | 32 | 5 | 3 | 0 |
| Twin, independent operand pairs | 25 | 3 | 0 | 0 |
| First, offsets 0 and 11 | 66 | 7 | 0 | 2 |
| Second, offsets 9 and 0 | 66 | 7 | 0 | 2 |
| **Total** | **249** | **34** | **11** | **4** |

The single-loop probe is additional to the [signed endpoint fixtures](../formal/lean/audit/S1/inputs/fixtures/SignedTree.json).
It adds six to each of the quotient and remainder to obtain separate
lower endpoints. The third lower endpoint is the decremented counter.
All three upper endpoints are ten. The two nested quotient fixtures
compute their divisor from the decremented outer counter.

For each of the five releases using a new identity, four independent
changes replaced it with `makoto-linear/4-frame-reads/1` or plain
`makoto-linear/4`, removed the preparation flag or zeroed the weights.
After recomputing the evidence address the verifier rejected all 20
changes with `K0402` at the edited obligation. The signed inputs targeted
`main::fill#s8.overflow.1`, `main::fill#s15.overflow.1` and
`main::fill#s16.overflow.1` respectively. Both snapshot inputs targeted
`main::fill#s6.invariant_preserved.2`. These verification checks are
separate from acceptance of the original bytes by the typed readers.

After integrating the arbitrary-precision profile, the typed readers
agreed on 1,260 controls. The dispatch audit exercised 1,248 inputs
and 114 mutations. Lean matched 188 independent encodings. These three
counts were measured with the former Rust program in December 2026. The
present audits of the [Makoto dispatcher](../toolchain/nativeproof/np_check.mkt)
and [decoder](../toolchain/nativeproof/np_cert.mkt) use 1,393 inputs and 25
changed checkers, and the two readers agree on 1,405 controls. The
[selection theorem](../formal/lean/audit/NativeProof/EvidencePreparation.lean)
checks the new identities alongside the arbitrary-precision identity.
Only the latter permits lifted products.

Source edits exercise the domain and frame checks before release.
Setting both Twin divisors to zero leaves two `div_zero` goals open.
Separate edits exercise each instruction on `(MIN, −1)`. Moving a
snapshot onto the copied byte or the boxed byte breaks one preservation
goal per edit. Tightening the two exit contracts independently breaks
one postcondition each.

## Deterministic service results

For file calls, TLS and ML-DSA-65 verification, the
[trusted clauses](../std/intrinsics.spec.mkt) bound statuses and
write windows. A valid read may be short. The fresh bytes in its window
are unconstrained. An invalid window requires a negative status and keeps
the old buffer. The [release tests](../toolchain/package-tests/service-gate.sh)
check the contract digest and arithmetic evidence independently. The C
runtime and providers remain trusted. Supplying reproducible host inputs
to a checked test suite adds no premise to the source proof.

The [host congruence proof](../formal/lean/audit/NativeProof/HostCongruence.lean)
starts with the original equations for each observation. For a snapshot, it
relates only the return status at equal captured bytes and an equal key.
To prove whole-buffer equality for the eight deterministic writes, the
selector requires successful calls to the same host function with equal
inputs and proof that each write covers its buffer. A longer output can have a
different tail. The original `makoto-linear/4-host-equality/1` selector
covers the snapshot and X25519 public keys. The separate
`makoto-linear/4-crypto-equality/1` selector covers the seven other H4
operations. A witness for one cannot authorize the other.

The [embedded reader](../toolchain/front/fr_intrinsics.mkt)
binds the ordered input tuple. A counted slice contributes its used prefix
and its count. For ChaCha the end of the written range is the used data
count `n` plus 16 for sealing or minus 16 for opening, computed in
mathematical integers. An invalid write window requires
failure and preserves the buffer. A valid window can still fail. These
proofs assume the host equations. They do not establish the behavior of
a particular C implementation or provider. The
[Lean prelude audit](../formal/lean/audit/HostObservations.lean) checks
the names and types of the opaque observations, and the tuple lemma
applies to any function of the complete inputs.

The [snapshot translator](../toolchain/obligations/ob_call.mkt) recognises
the primitive and a checked two-statement wrapper. It is trusted to bind
the right input bytes, the key and the result. The
[source controls](../toolchain/package-tests/service-snapshot.sh) exercise
changed keys, unrelated captures and output buffers. The Lean certificate
reader and the former Rust reader agreed on 208 controls and accepted the 16
snapshot and 19 TCP certificates. Those are decoding checks. The release
verifier separately regenerates and checks the propositions.

## Echo host observations

The [ABI decoder](../formal/lean/audit/NativeProof/EchoHost.lean) builds
an ordered [trace](../formal/lean/audit/NativeProof/EchoTrace.lean) from
accepted receive and send windows. A successful read contributes just its
returned bytes. A send must be a nonempty prefix of the complete pending
lines. A positive-capacity read returning zero can finish the trace only
after those lines drain. `Host.exact` then proves that the received peer
output equals the input through its final line feed.

The [compiled call audit](../formal/lean/audit/NativeProof/echo_calls.sh)
verifies the signed release, compares its generated C and runtime component
digests, and builds a second executable with [call observers](../formal/lean/audit/NativeProof/echo_calls.c).
On two overlapping connections, the instrumented server and the signed
executable returned identical bytes. Lean proved both observed traces and
rejected 18 changes. This uses the observer, host implementation and C
compiler. It does not establish trace correspondence for every execution,
connection interleaving, cancellation or I/O failure.
[Reproduction and scope](native-proof-tasks.md#echo-on-apple-arm64)

## Key-value history

The [store audit](../formal/lean/audit/NativeProof/kvstore_decrease.sh)
reconstructs Ukehi's declarations and checks their pinned digest.
The production definition of `replay` now carries a descent proof. Its
branch equation selects the reached node in the option guard. The
ordinary fields give a lower bound of zero and the invariant gives
strict descent when the tail is present. The empty tail has rank zero.
The audit imports `Makoto.V2` to check the generated 0.2 declarations.
This additional import belongs to the audit. The Saniwa 0.1 header
and the installed native verifier have no new Lean dependency.

The [native check](../toolchain/obligations/ob_linked.mkt) reconstructs
the same conditions from typed Core and Ukehi's declaration tree. It
does not consult Lean, assume the recursive equation to prove descent
or read a proof path from the witness. The implementation of this
recognizer and its correspondence to the printed definition are trusted.
The [changed walks](../toolchain/obligations/cases/steps.cases), twelve of
which are refused, cover
field identity, scoping, extra calls, the rank embedding and traversal
exhaustion. They do not prove that correspondence for arbitrary Core.

The [map and history proofs](../formal/lean/audit/NativeProof/StoreView.lean.inc)
use the four emitted map refinement statements for `view`, `restore`,
`replay` and `origin`. They establish finite support and the byte bounds on
keys and values. For an in-domain history, `validTail` proves the guard
for the next recursive call. By induction, `unwind` relates the result of
the emitted replay function to successive restorations all the way to
the empty history. These theorems use the emitted equations and the
termination argument in the production definition.

The [history helper proofs](../formal/lean/audit/NativeProof/StorePush.lean.inc)
check the exact termination statement of `replay` and all emitted
obligations of `next_depth` and `push_node`. They also check the emitted
`replay_one`, `rollback_insert` and `rollback_delete` propositions. For
these sixteen goals and the four map refinements, the [statement check](../formal/lean/audit/NativeProof/linked_text/README.md)
recomputes each digest from the prelude, emitted definitions, rules number
and original proposition. It checks the pinned digest, inserts the
proposition as the complete Lean theorem type and requires an axiom
check for that theorem.

The depth increment is
safe on the branch that excludes the maximum value. The successful
result agrees with `depth_of`, including the empty case. The proof of
the link invariant uses the old head returned by `mem_replace` and the
depth required of the incoming node. The pushed node keeps its key and
saved value, points to the old history and leaves the table unchanged.

The [origin theorems](../formal/lean/audit/NativeProof/StoreOrigin.lean.inc)
use extensional map equality. Restoration at the recorded key uses the
saved lookup, including absence. At every other key it uses the equality
of the old and new lookups. The recursive equation applies only after
establishing the emitted domain, which includes the history invariant.
This gives conditional origin preservation through a push, insertion,
deletion and undo. A second-key change or incorrect saved lookup makes
exact restoration impossible. The [store qualification](native-proof-tasks.md#owned-values-in-kvstore)
records the separate native replay of implementation obligations.

The [map cancellation audit](../formal/lean/audit/NativeProof/MapCancel.lean)
derives the two-write identities for arbitrary keys and values from the
definitions of mathematical maps. It includes the saved-option case.
The [fold recognizer](../toolchain/obligations/ob_unfold.mkt) compares
the guarded constructor equation with the claim. The [update recognizer](../toolchain/nativeproof/np_maps.mkt)
requires a matching original lookup or absence at the same key.
The [map update audit](../formal/lean/audit/NativeProof/MapUpdates.lean)
checks commutation at distinct keys, last-write precedence at a single
key and removal of an absent key. The [sequence audit](../formal/lean/audit/NativeProof/RecordSequences.lean)
shows that applying one default-preserving observation to the records
commutes with concatenation. This justifies observing both halves with the
same function when checking a read across the splice in a bucket.

The Lean proofs cover the mathematical identities and specific emitted
store statements. The recognizers of the Makoto toolchain, its scoping checks
and the translation to those statements remain trusted. The store now declares table validity
as a struct invariant. Checking that invariant depends on the compiler
generating the right obligations at construction and mutation sites.
Source replay gives no additional
[ARM64 qualification](arm64-qualification-inventory.md).

The [bucket lookup proofs](../formal/lean/audit/NativeProof/StoreLookup.lean.inc)
use the emitted chain predicate and entry fold. A valid chain has a
unique key at each reached index, and each key hashes to the chain's
bucket. Induction proves that no later entry can overwrite a hit, that
a different bucket cannot affect the lookup and that an empty initial
lookup agrees with folding from the empty map. Checking the four bucket
indices then yields the lookup of the full table.

The audit binds these results to the emitted statements for
`table_hit`, `table_miss` and both `try_get_clone` return sites. The
successful return proof uses the search contract and follows the copy
from an empty vector through reservation and extension. It ignores the
two lookup conclusions added by the proof calls. The early allocation
error has a separate proof.

The [chain proofs](../formal/lean/audit/NativeProof/StoreChains.lean.inc)
connect the emitted recursive functions to lists of entries. They prove
the domain guards at each prefix. On a well-formed vector, validity means
that the keys are distinct and each key hashes to this bucket. The
entry fold agrees with successive map insertions when the initial map
has finite support and the required byte bounds.

The [update proofs](../formal/lean/audit/NativeProof/StoreWrites.lean.inc)
use only the incoming premises of `table_equal`, `pushed_table`,
`replaced_table` and `erase_table`. Both conclusions of each lemma are
checked independently of its internal proof calls. At a removal, the
earlier buckets cannot contain the deleted key. Within its own bucket,
uniqueness excludes another copy on either side of the deleted entry.
Writes in later buckets commute with the deletion. These facts let the
proof compare the entire map, including every colliding key. On failed
growth, equal entry sequences suffice even if capacities differ.

The [return proofs](../formal/lean/audit/NativeProof/StoreReturns.lean.inc)
check all six `try_insert` and both `remove` postconditions. They use the
emitted path hypotheses, including callee contracts and lemma results,
and follow the old value through the return and join equations.
The [helper proofs](../formal/lean/audit/NativeProof/StoreLaws.lean.inc)
check 49 map and sequence obligations from 21 helpers. The
[store result proofs](../formal/lean/audit/NativeProof/StoreResults.lean.inc)
check 30 statements from `put`, `delete` and their result lemmas. They
trace the final store through the table write and the history push.
The failed insertion case uses the callee's guarantee that the view
is unchanged and shows that the history was never replaced.
The successful deletion proof discards the final result lemma and follows
the copied key, returned membership flag and map through removal and the
history push.

The early returns of [put](../formal/lean/audit/NativeProof/StorePutEarly.lean.inc)
and [delete](../formal/lean/audit/NativeProof/StoreDeleteEarly.lean.inc)
contribute 62 further statements. The observer selects every return site
from its postconditions and includes that site's validity obligation.
For each early exit, the audit pins the ordered IDs and digests, recomputes
each goal digest, and instantiates the theorem types with the full emitted
statements. Each proof uses the error constructor and the unchanged store.
This covers all 68 postconditions and 13 exit refinements across the two
operations. These proofs still depend on the incoming call contracts.

The [intermediate steps](../formal/lean/audit/NativeProof/StoreWriterSteps.lean.inc)
cover the other 33 obligations of `put` and `delete`. The generated code
copies the key once for the table and again for the history. The
proofs relate each copy to the same input, follow the previous value
through the allocated node, and check the preconditions for pushing it.
The [origin proofs](../formal/lean/audit/NativeProof/StoreOriginWrites.lean.inc)
connect that head to the table before the write.

The [undo proofs](../formal/lean/audit/NativeProof/StoreUndo.lean.inc)
check all 23 obligations, including the common return where the states
and results of three branches meet. Empty history gives `Ok(false)`.
A successful restoration installs the old head's tail. Failure puts
back the entire head and preserves the map contents. The
[restoration proofs](../formal/lean/audit/NativeProof/StoreRestore.lean.inc)
cover failures while copying the key or value and while inserting into
the map. The [lookup proofs](../formal/lean/audit/NativeProof/StorePopped.lean.inc)
derive both conclusions of `undo_restores_lookup` from the incoming
operation contracts, including when the key was originally absent.

The [read and append proofs](../formal/lean/audit/NativeProof/StoreRead.lean.inc)
cover the constructor, owned lookup and byte append. The
[copy loop](../formal/lean/audit/NativeProof/StoreCopy.lean.inc) and
[byte equalities](../formal/lean/audit/NativeProof/StoreBytes.lean.inc)
connect the sequence of successful appends to the original slice.

The [table examples](../formal/lean/audit/NativeProof/StoreExamples.lean.inc)
check the 42 propositions generated for all nine examples of the public
methods in the linked store. They establish the literal byte and UTF-8
conditions, the placement and contents of the singleton table and the
validity of the inputs and outputs. One negative example rules out a
hit on a different key in the same bucket. Another rules out returning
the new value in place of the previous one. These theorems check the
meaning of the contracts on the example inputs. The method bodies have
separate proof obligations.

The store's own 13 examples generate another 71 propositions. The
[constructor and read examples](../formal/lean/audit/NativeProof/StorePublicExamples.lean.inc)
place the one-byte key `k` in bucket 3. The
[undo examples](../formal/lean/audit/NativeProof/StoreUndoExamples.lean.inc)
and [write examples](../formal/lean/audit/NativeProof/StoreWriteExamples.lean.inc)
check the saved history alongside the input and output tables.

The [store audit](../formal/lean/audit/NativeProof/kvstore_decrease.sh)
pins the ordered IDs, classes and digests of both local modules and every
operation on `HashMap<String, Vec<u8>>`. Every ID in those inventories
must occur exactly once among the checked theorem types. The audit
recomputes each goal digest and checks the axioms of each theorem.
With `--coverage FILE --kamotsu PATH` it also compares the ordered
inventory of the entire linked package against the native report. The
[report reader](../formal/lean/audit/NativeProof/linked_coverage/src/main.mkt)
recomputes the source tree and replay base using the supplied compiler
fingerprint. Every row must record a successful replay. It checks the
rule and evidence profile for each ID, translation counts, definitions
and totals. Duplicate JSON keys are rejected. A report by itself cannot establish that a witness replayed.
The release check independently replays the serialized evidence.

The 340 store and 74 caller obligations include the [caller’s four
assertions](../formal/lean/audit/NativeProof/StoreCallerUndo.lean.inc)
after a second write. The caller distinguishes a successful pop from a
failed undo and a failed write. The [demo](../formal/lean/audit/NativeProof/StoreDemo.lean.inc)
checks its literal keys, the branches that inspect the lookup result and
the bounds of its byte comparison. An independent
[caller projection](../formal/lean/audit/NativeProof/demo_projection/README.md)
checks the exact comparison loop and explores the validated entry and
display functions on every store reply, keeping hit bytes symbolic.
The [execution proof](../formal/lean/audit/NativeProof/DemoExecution.lean.inc)
supplies the six original comparison propositions with their concrete
binders, including the saved index before increment. Induction gives
termination and byte equality for arbitrary valid slices. The caller's
status, output and sequence of calls follow for any such replies, assuming
successful output and normal returns. This trusts the Core projection,
the correspondence of the loop model and the primitive semantics.
The [execution tests](../toolchain/package-tests/service-store-demo.sh)
also exercise actual interpreter and generated C executions.

The pure postcondition of `get` describes hits and misses. Its
[allocation guarantee](../kotowari/01-language.md#errors-conditional-on-allocation-failure-02)
is checked separately by the [front end](../toolchain/front/fr_exec_alloc.mkt).
The audit requires that guarantee on the public declaration. An
[independent projection](../formal/lean/audit/NativeProof/table_projection/src/read_trace.mkt)
reads validated Core for `get`, key construction and value lookup. It
retains the outer result tags, key, bucket, selected index, lengths,
copy sources and ordered reservation outcomes. The
[trace proof](../formal/lean/audit/NativeProof/GetAllocation.lean.inc)
allows either search result. On a normal return the first failed
reservation ends the read with an error. A successful miss makes no
value reservation. A hit returns the selected bytes, including an empty
vector. Search and byte copying are modeled by their results.

The [growth proof](../formal/lean/audit/NativeProof/ByteReserve.lean)
uses 64-bit words, valid owned byte blocks and an allocator that may
refuse a request. A successful allocation supplies fresh zeroed storage.
Copying and freeing disjoint storage have their usual effects. The
[comparison](../formal/lean/audit/NativeProof/reserve_audit/check.sh) pins the
reviewed code and model and runs the C helpers and the
[production interpreter](../formal/lean/audit/NativeProof/production/reserve.mkt)
against a common mathematical reference. It runs the extracted
allocation counter with a single failure and with a list of failure
positions. The proof permits either answer at each allocator call.
The ordering of the configured failures is checked by test. The correspondence
between the code and Lean definitions still depends on review.

The [element-size proof](../formal/lean/audit/NativeProof/WideReserve.lean)
assumes a valid length and capacity and a positive stride in bytes.
It relates the 64-bit C calculation to the interpreter's checked sum.
The request and any doubling must fit the byte budget. The old block
survives a refusal. On success the requested byte count fits a word,
the old storage is copied and there is room for the requested elements.
The proof preserves bytes. Interpreting copied headers as uniquely
owned pointers still depends on the representation and the lifetime
of the objects they reference.

The [interpreter](../toolchain/interp/int_types.mkt) derives the
stride from the validated vector parameter. The
[layout proof](../formal/lean/audit/NativeProof/ElementLayout.lean)
uses a finite graph with backward references for by-value dependencies.
It relates the [checked arithmetic](../formal/lean/audit/NativeProof/LayoutArithmetic.lean)
to mathematical sizes and alignments of the modeled C fields. For every
representable layout, the proof supplies the positive stride needed by
the growth theorem. This assumes the leaf ABI, the representation of
nullable pointers and the record and union rules. The
[cache model](../formal/lean/audit/NativeProof/LayoutCache.lean)
proves that a demand-driven traversal on a fixed graph gives the same
layout as the uncached computation after any sequence of queries.
It starts with an empty cache or one whose entries already agree with
that graph. A cached overflow is a hit. A separate counterexample shows
why a type ID alone cannot justify reuse across programs. This model
follows the recursion and the private map of the former Rust interpreter of
revision `48cecfbf`. The Makoto interpreter computes a table of its named
layouts instead. The [table theorem](../formal/lean/audit/NativeProof/LayoutTable.lean)
proves that the answers from such a table are the emitted C layouts. It does
not state that the walk always gets an answer, which the layout checks test. The
[layout observer](../formal/lean/audit/NativeProof/production/layouts.mkt) reads
the actual table in two interleaved orders of requests, and one of its
controls reads the width of a refined atomic payload past the table entry.
The mapping from Core types to graph nodes, the Makoto implementation of
the traversal and table, the C emitter and the C compiler remain trusted.
The [layout checks](../formal/lean/audit/NativeProof/layout_cases/README.md)
compare generated element types and the linked store with the actual
interpreter and C measurements. The comparison with the former Rust
interpreter covered 153 types in December 2026. The present one is written
for 160. The [boundary tests](../toolchain/package-tests/service-reserve.sh)
compare the interpreter with checked and release C on 20 concrete types.
The [store harness](../formal/lean/audit/NativeProof/wide_reserve.c)
also checks the 48-byte entry layout, every allocation size and the
reachable storage after failures and retries. These finite tests add
no assumptions or obligations to the native proof profile.

The [copy proof](../formal/lean/audit/NativeProof/ByteCopy.lean)
uses this capacity bound to prove the C subtraction guard passes,
the interpreter's sum fits a machine word and each offset is in range.
It assumes the source bytes are readable and disjoint from the owned
destination. A nonempty copy overwrites only the appended interval.
For fresh vectors the final visible bytes equal the entire input.
The [generated C checks](../formal/lean/audit/NativeProof/reserve_audit/check.sh)
exercise the actual call sites.

The [search model](../formal/lean/audit/NativeProof/SearchRead.lean.inc)
supplies a four-bucket table for the read proof. Its hash step is at most
264 before reduction for any input byte. The selected index is in range,
no earlier key in that chain matches and the returned value is independent
of the fallback at invalid indices. A miss establishes absence in the
selected chain. Extending this to the whole table requires the placement
invariant. The [observer](../formal/lean/audit/NativeProof/table_projection/README.md)
checks the executable hash, equality, search and accessor bodies before
[projecting the operands](../formal/lean/audit/NativeProof/table_projection/src/search.mkt).
The [loop proofs](../formal/lean/audit/NativeProof/SearchExecution.lean.inc)
relate this execution to the recursive model, including early exits,
saved indices, bounds and checked arithmetic. The projection and
its interpretation of Core instructions remain trusted.

The [table model](../formal/lean/audit/NativeProof/TableUpdates.lean.inc)
assumes correct placement and unique keys within each chain. Under these
conditions the first match agrees with the last-write fold over all
four buckets. The proof covers changes to a single key, a refused append
and a successful write of the previous value. Restoration is equality
of lookup results. Chain order, capacity and ownership may differ.
The [update observer](../formal/lean/audit/NativeProof/table_projection/README.md)
checks executable operands and call signatures. The
[mutation interpreter](../formal/lean/audit/NativeProof/MutationCore.lean.inc)
follows the branches, moves, borrows and returns of the two public
methods. The [execution proof](../formal/lean/audit/NativeProof/MutationExecution.lean.inc)
runs the projected hash and search. A hit supplies an in-range index
for the [selected helper](../formal/lean/audit/NativeProof/SelectedCore.lean.inc).
Only an insertion on a miss reaches the [append path](../formal/lean/audit/NativeProof/AppendCore.lean.inc).
Its reservation uses the native growth model for 48-byte entries.
The proof tracks the displaced value or discarded input and establishes
the ordered chains, capacities, reply and requests. The proof assumes
the interpretation of ownership, bounds checks and vector intrinsics.

For the pinned C translation the [replacement model](../formal/lean/audit/NativeProof/ReplaceC.lean.inc)
reads the displaced descriptor before overwriting it. Agreement requires
a valid position. For a positive length and a larger machine-word index,
the generated guard can select an existing entry by taking the remainder.
The [removal model](../formal/lean/audit/NativeProof/EraseMove.lean.inc)
checks the guard, saves the selected entry and models `memmove` with a
snapshot of the source interval. Both byte intervals fit the occupied
extent, including a one-past source on a zero-length move. The stale
last slot is outside the shortened live range.

The [substitution theorem](../formal/lean/audit/NativeProof/SelectedCalls.lean.inc)
uses these two projections at the calls reached by search. It assumes
64-bit words, 24-byte fields, a 48-byte entry stride, a live aligned
array under an exclusive borrow, and valid, separately owned buffers.
It relies on the C projections, descriptor semantics and the snapshot
contract for overlapping moves. The [direct C run](../formal/lean/audit/NativeProof/table_cases.c)
checks actual allocation identities and contents for 35 calls. Input
buffers are allocated before the per-call refusal index starts. The
[direct replay](../formal/lean/audit/NativeProof/TableReplay.lean.inc)
uses each returned table as the next input and checks the whole sequence.

The [C constructors](../formal/lean/audit/NativeProof/FreshC.lean.inc)
establish four empty headers and a null history link. The
[dispatch proof](../formal/lean/audit/NativeProof/DispatchC.lean.inc)
tracks which local descriptors reach the helper calls, returns and
drops. The [search proof](../formal/lean/audit/NativeProof/SearchC.lean.inc)
supplies the in-range indices. On an insertion miss the
[append proof](../formal/lean/audit/NativeProof/AppendC.lean.inc)
follows the reservation result, the write and length increment or the
discard of the incoming entry. [TableC](../formal/lean/audit/NativeProof/TableC.lean.inc)
composes these projections with replacement and removal. The
[store substitution](../formal/lean/audit/NativeProof/StoreC.lean.inc)
keeps the outer Core put, delete and undo bodies. It proves equivalence
of replies, logical states, ledgers and allocation requests at that level.

The [growth projection](../formal/lean/audit/NativeProof/GrowC.lean.inc)
interprets the allocation, copy and release branches with 64-bit words.
The [heap replay](../formal/lean/audit/NativeProof/GrowHeap.lean.inc)
maps each live name to a whole byte array. It checks a copy against both
extents and rejects aliases and repeated frees. A successful growth
copies the old capacity, including spare bytes, and retires the old
allocation. Refusal preserves the heap. A zero-capacity sentinel conveys
no ownership. This assumes positive stride, valid initial extents and
an allocator that refuses or grants a fresh, zeroed block.

Each live [bucket entry](../formal/lean/audit/NativeProof/BucketLayout.lean.inc)
has two 24-byte descriptors. [Append](../formal/lean/audit/NativeProof/BucketHeap.lean.inc)
installs a new pair at the old length. [Replacement](../formal/lean/audit/NativeProof/ReplaceBytes.lean.inc)
changes only the selected value field. [Removal](../formal/lean/audit/NativeProof/EraseBytes.lean.inc)
copies a snapshot of the suffix and shortens the live prefix. The
[four-bucket invariant](../formal/lean/audit/NativeProof/TableArena.lean.inc)
requires distinct live allocations. The [mutation theorem](../formal/lean/audit/NativeProof/TableHeap.lean.inc)
preserves this invariant and leaves the heap and headers unchanged on
refusal. This first proof uses the logical chain to search and accepts
a relation between payloads and descriptors.

The [byte reader](../formal/lean/audit/NativeProof/TableBytes.lean.inc)
removes that chain input. It obtains the selected allocation by name and
decodes exactly the live prefix. The resulting run has the same bucket
bytes and headers after any finite sequence of valid calls with decodable
incoming descriptors. This reader eagerly reconstructs the entire chain.
The C loop can stop earlier. The theorem establishes agreement on
contents and updates, without specifying the exact read order.

The [ABI specialization](../formal/lean/audit/NativeProof/TableABI.lean.inc)
reads the pointer, length and capacity as little-endian 64-bit words.
A nonzero capacity requires a nonzero pointer and a buffer of the stated
size in a separate read-only map. Only the live bytes form the payload.
A zero capacity requires zero length and permits a sentinel. The recorded
sequence uses a concrete map in which equal strings can share storage.
This is sufficient for readback. It does not establish ownership,
physical address validity or the safety of freeing that storage.

The [descriptor observer](../formal/lean/audit/NativeProof/table_replay/src/main.mkt)
also takes the actual 24-byte fields from each live entry in a C process.
It builds a new map per snapshot from the observed pointers and payload
bytes. It rejects shared nonempty buffers in one snapshot and permits
address reuse across calls. Lean compares the decoded chains against
the ordered Core reports. The observer and the association of pointers
with payload bytes remain trusted. These finite comparisons do not prove
that a given pointer stays live between observations.

For [finite direct histories](../formal/lean/audit/NativeProof/TableHistory.lean.inc)
the model starts above all existing names and offers one new name per
call. Unused offers do not count as allocation requests. From an empty
table, every previously live allocation remains unchanged and separate.
Every other live allocation belongs to a bucket. The
[destructor projection](../formal/lean/audit/NativeProof/DropC.lean.inc)
reads the live descriptor pairs in order and releases buffers according
to capacity. The [cleanup theorem](../formal/lean/audit/NativeProof/TableDrop.lean.inc)
recovers the initial bucket heap for every such history. Its trace
records the key and value callbacks. Effects on their separate payload
storage remain outside this heap. The [35-call instance](../formal/lean/audit/NativeProof/TableExit.lean.inc)
also admits a reversible, padded encoding of the observed inputs. This
witness establishes that the representation premise can be satisfied.
It gives no evidence for a particular C address or pointer layout.

### Allocation identities and address reuse

The [payload proof](../formal/lean/audit/NativeProof/PayloadCleanup.lean.inc)
adds a second mutable heap to the direct table model. Each argument
with positive capacity names a distinct allocation in an initial bank
of supplied bytes. This also applies to empty vectors with spare
capacity and to queries owned by the harness. A zero-capacity vector
owns nothing, even if its pointer matches a live allocation. An
[alias example](../formal/lean/audit/NativeProof/PayloadFixture.lean.inc)
illustrates why bytes alone are insufficient. Reusing the refused
key from call 7 on call 8 passes readback but violates uniqueness.

The [call proof](../formal/lean/audit/NativeProof/PayloadCall.lean.inc)
checks the incoming query and the selected chain against the current
payload heap. It follows the actual descriptor pairs through the byte
edits. A replacement keeps the stored key and consumes the incoming
key. A removal releases the stored key. Both return the old value
without releasing its allocation. The [caller](../formal/lean/audit/NativeProof/PayloadReturn.lean.inc)
reads and releases its borrowed query after removal, then reads and
releases any previous value. A refused append consumes the proposed
entry and preserves the old table. The immutable bank and logical
reports index the proof. Execution reads the mutable heaps.

For any such history, the released descriptors and the final live
entries together account for all input owners. The
[destructor replay](../formal/lean/audit/NativeProof/PayloadInterleave.lean.inc)
steps through the projected trace in order. It checks the key and
value callbacks and each bucket's allocation size and liveness at
release. Destruction restores the starting bucket heap. The final
payload heap agrees with the bank outside the input owners and is
empty at every one of their names.

For [all 36 prefixes](../formal/lean/audit/NativeProof/PayloadObserved.lean.inc)
of the direct schedule, Lean checks the ordered payload release
identities. The [C observer](../formal/lean/audit/NativeProof/payload_observe.c)
uses a new serial for each allocation, including reuse of a numerical
address. The [comparison](../formal/lean/audit/NativeProof/payload_trace/src/main.mkt)
checks the interleaving with the actual bucket serials. A separate
[finite proof](../formal/lean/audit/NativeProof/PayloadLedger.lean.inc)
uses the observed bucket serials and the checked live payload pairs
to reconstruct the combined cleanup sequence. At each prefix the
captured frees, including its cleanup, form a permutation of all
serials issued up to that point, without duplicates.
The generic table proof uses separate name spaces for buckets and
payloads and reserves the input bank in advance.

The [address model](../formal/lean/audit/NativeProof/Arena.lean.inc)
checks recorded allocations and releases in one address space. A
grant supplies a new serial, a nonzero eight-byte-aligned base and a
positive size. The entire half-open interval must fit in 64 bits and
be disjoint from every live interval. A free must match the live serial,
base and size. The [byte model](../formal/lean/audit/NativeProof/ArenaBytes.lean.inc)
assigns an owner to each occupied byte. It proves that an accepted
trace never takes an occupied byte or clears another allocation's
byte. It tracks ownership only. The C snapshots and the comparison
with Core check the payload contents.

For the direct schedule the [grant plan](../formal/lean/audit/NativeProof/ArenaPlan.lean.inc)
uses argument sizes and Core requests. The C observer records both
system allocations and a separate run using a shared slab. Before each
release it compares the generated helper's size and alignment arguments
with the live allocation, including the previous extent on growth.
The [address reconstruction](../formal/lean/audit/NativeProof/ArenaGenerate.lean.inc)
searches the 80 slots in order and assigns the first vacant one. Its
input includes the serial and size of each grant and the order of the
releases. The result matches the entire normalized address trace.
The [slab proof](../formal/lean/audit/NativeProof/ArenaObserved.lean.inc)
checks all 36 stopping points. The ordered releases identify the live
set just before destruction. The payload subsequence agrees with the
projected field callbacks. [Relocation](../formal/lean/audit/NativeProof/ArenaRelocate.lean.inc)
preserves the event and byte ownership checks for any aligned upward
shift from the normalized base of 384 that fits the 30,720-byte slab.

For each full C run the [field check](../formal/lean/audit/NativeProof/ArenaFields.lean.inc)
uses the addresses from that same process. It checks the 24-byte extent
of each observed descriptor against its bucket, then checks all three
little-endian words against the expected live owner. These fixtures use
all-zero empty descriptors and allocate each payload at its exact length.
The raw addresses are process-specific. Only the normalized allocation
events are exported.

The [lifetime theorem](../formal/lean/audit/NativeProof/ArenaLifetime.lean.inc)
rejects an explicitly retired serial even after the address is reused.
The generated C pointer carries no serial. An observer that looks up the
current allocation by address cannot distinguish a stale pointer with
the same bits as a new one.

### Deriving allocations from direct table calls

[The plan](../formal/lean/audit/NativeProof/ProvenancePlan.lean.inc)
uses the supplied argument descriptors and the results of the verified
table decisions. It takes no list of successful allocations, physical
addresses or observed frees. [The growth proof](../formal/lean/audit/NativeProof/ProvenanceGrowth.lean.inc)
recovers the selected buffer, the granted extent and the displaced
owner from the projected byte operation. A refusal or an in-place
edit preserves that buffer. [The call balance](../formal/lean/audit/NativeProof/ProvenanceBalance.lean.inc)
accounts for old entries, arguments and newly granted storage before
any releases. Future arguments have names in the input bank but do
not occupy arena slots yet. The [cleanup sequence](../formal/lean/audit/NativeProof/ProvenanceOwners.lean.inc)
follows each bucket's live entries before releasing its buffer.

[Ordering](../formal/lean/audit/NativeProof/ProvenanceOrder.lean.inc)
requires a live owner at each free. [Freshness](../formal/lean/audit/NativeProof/ProvenanceFresh.lean.inc)
prevents reissuing a logical name after a free. The
[allocator interface](../formal/lean/audit/NativeProof/ProvenanceBook.lean.inc)
supplies a base address for each grant. The model generates a new
serial and saves the entire block under its owner. A free retrieves
that binding. The [pairing proof](../formal/lean/audit/NativeProof/ProvenanceBinding.lean.inc)
checks the association in both directions. Reversing two physical
frees can pass the range checker and still give both owners the wrong
block.

For valid keys, supplied descriptors with distinct nonempty allocation
names, a bounded starting bucket heap and sufficient allocator capacity,
[the history theorem](../formal/lean/audit/NativeProof/ProvenanceHistory.lean.inc)
derives acceptance from an empty arena. Each grant occupies vacant
bytes, each release owns the whole extent and cleanup leaves no live
bytes. No later prefix admits a release or access with a retired
serial. The placement contract requires a valid aligned range apart
from the live blocks for every positive request within its bounds.
[The slab](../formal/lean/audit/NativeProof/ProvenanceSlab.lean.inc)
meets that contract. It can reuse a slot after a release. The
[fixture proof](../formal/lean/audit/NativeProof/ProvenanceObserved.lean.inc)
compares the resulting events with the captured trace only after
generating them. Its 36 runs include the empty prefix.

The [instrumented replay](../formal/lean/audit/NativeProof/provenance_tags/src/main.mkt)
uses a temporary C copy with a 32-bit length and a 32-bit allocation
serial in the original length word. Pointers, capacities and entry
strides keep their offsets. Struct assignments, `memcpy` and `memmove`
carry the serial. The [probe](../formal/lean/audit/NativeProof/provenance_observe.c)
looks up that serial and checks the pointer and extent. For key reads
it also checks the expected operand and byte offset. Lean independently
[reconstructs all 136 reads](../formal/lean/audit/NativeProof/ProvenanceReads.lean.inc)
from the arguments, table decisions and preceding owner inventories.
Each offset is in bounds and its bank byte agrees with the expected
byte. Call 16 distinguishes two live owners with equal contents.

These dynamic checks apply to the bounded fixture. They trust the
instrumentation, grant tagging and capture. A pointer-only error that
preserves both the expected tag and the address bits is invisible.
The proof does not establish equivalence of the tagged and untagged
programs or the provenance of all machine accesses within a call.

These checks trust the extraction of the pinned Core and C bodies,
the modeled primitive operations, descriptor representation and the
target ABI. The [compiled controls](../formal/lean/audit/NativeProof/table_c.sh)
compare individual executions. The dispatch probe prescribes append
outcomes and the destruction probe logs frees. The separate direct
table harness performs actual allocation and cleanup. General pointer
provenance, the allocator implementation, the outer C store callers,
physical history links and compiler correctness still need proofs.

### Untagged table search and descriptor replay

[Translation](../formal/lean/audit/NativeProof/PlainEdit.lean.inc)
changes only the pointer word of a descriptor with positive capacity.
A zero-length buffer with spare capacity still has an owner. A
zero-capacity sentinel stays unchanged. The [layout proof](../formal/lean/audit/NativeProof/PlainLayout.lean.inc)
resolves an owner to its current address and recovers the payload from
the heap at that address. [The call proof](../formal/lean/audit/NativeProof/PlainMove.lean.inc)
relates the projected byte operations, replies and release logs on
the two representations. This includes refused growth and overlapping
moves.

For a finite history from an empty table, [the simulation](../formal/lean/audit/NativeProof/PlainHistory.lean.inc)
assumes valid keys and descriptors, distinct logical payload names,
a bounded initial bucket heap and a successful logical execution.
Its schedule must give every incoming buffer a live block and preserve
the bindings of retained entries until the next call. The [argument
step](../formal/lean/audit/NativeProof/PlainPool.lean.inc) writes only
to vacant payload addresses. The [preservation proof](../formal/lean/audit/NativeProof/PlainPreserve.lean.inc)
lets other addresses change hands. Each call starts with the preceding
call's heaps. Cleanup empties the payload heap, releases live bucket
storage and preserves unrelated bucket allocations.

For the 35 direct calls, the [observer](../formal/lean/audit/NativeProof/plain_search/README.md)
records the input cell, bucket header, comparison operands, actual
byte loads and search return. The [plan](../formal/lean/audit/NativeProof/PlainPlan.lean.inc)
uses the preceding table state, argument identities and allocation
inventory. It includes probes that stop on length alone.
[Search replay](../formal/lean/audit/NativeProof/PlainUses.lean.inc)
checks the complete 48-byte entry range, the address of each key
descriptor and the byte at its offset. The [decision proof](../formal/lean/audit/NativeProof/PlainDecision.lean.inc)
shows for arbitrary chains that scanning the expected comparison
sequence returns the first match. For these calls the recorded
comparison sequences and returned indices agree with the projected
C search. The empty key can match without a single byte load.

[Replay](../formal/lean/audit/NativeProof/PlainReplay.lean.inc) uses
one event stream for the schedule, searches, payload execution and
cleanup. The search observations occur after argument grants and
before any growth or free. The [snapshot proof](../formal/lean/audit/NativeProof/PlainSnapshot.lean.inc)
compares the three 64-bit words of every live entry descriptor with
the byte execution in bucket order. In this fixture payloads occupy
at most eight bytes. Any later grant in the call is larger, so a
payload still live at the end was already bound during search.

[Continuity](../formal/lean/audit/NativeProof/PlainOrigin.lean.inc)
links the 101 stored-key observations to their immediately preceding
snapshots. The first call has no stored keys. For each later probe
or stored-key load, the previous snapshot contains the field at the
same bucket offset with the same owner. Argument grants preserve all
live blocks. Uniqueness of the bucket and payload bindings then gives
the same cell address and all 24 descriptor bytes. This reasoning
also covers empty keys, which have a cell and no payload allocation.

The shared slab gives owners 9 and 11 the same address on calls 7
and 8. The [non-reusing slab](../formal/lean/audit/NativeProof/PlainFresh.lean.inc)
gives each lifetime its own 384-byte slot. Its address identifies
the serial and offset even across distinct calls. The extra run can
expose an old address hidden by reuse in another run. It cannot
distinguish equal pointer bits in the reused run itself.

The checks trust the pinned source projection, inserted observations,
capture and decoding, the allocator events and the target ABI. The
model keeps logical names for bucket storage. The search checks its
actual addresses at the observed uses. The transfer replay below follows
the bucket writes and frees. Equivalence of the instrumented and
original programs remains open.

### Untagged table transfers and release sites

The [plan](../formal/lean/audit/NativeProof/TransferPlan.lean.inc)
predicts edits using the prior inventory, first matching entry, input
arguments, call outcome and allocation ledger. A separate interpreter
executes the plan from an empty table and checks all 35 effects against
the logical history. The order matters. An append after growth follows
the release of the old buffer. A replacement saves the previous value
before installing the incoming one. A removal saves the entire entry
before moving its suffix, even when the suffix is empty.

The [C observer](../formal/lean/audit/NativeProof/transfer_observe.c)
records source bytes before each operation and destination bytes
immediately after it. For `memcpy` and `memmove`, a temporary wrapper
receives the actual operands, including zero lengths. The probes
around struct assignments use the corresponding source and destination
expressions from the pinned program. A counter gives the number of
completed allocation events in this call. The [capture driver](../formal/lean/audit/NativeProof/transfer_events/README.md)
checks the operation order relative to the end of search and both
free sites. Removing the added lines recovers the source exactly.

[Range checking](../formal/lean/audit/NativeProof/TransferRange.lean.inc)
requires each bucket operand to name its expected live block and byte
offset, and each local object to be aligned and disjoint from all
live allocations. Both operand addresses must fit in 64 bits.
The descriptor words refer to the expected live payloads or the
fixture's empty representation. For overlapping moves the source
starts one entry beyond the destination. A zero-length source can
point one past the buffer, with no read there. The [event proof](../formal/lean/audit/NativeProof/TransferTrace.lean.inc)
recovers the allocation state at each operation and its map of
byte owners from the original event stream.

For arbitrary byte arrays, the [snapshot model](../formal/lean/audit/NativeProof/TransferBytes.lean.inc)
copies each destination byte from the original source image and
preserves every byte outside the destination. The [layout lemmas](../formal/lean/audit/NativeProof/TransferBytesLayout.lean.inc)
connect this operation to the projected growth, append, exchange
and removal operations. The [chain proofs](../formal/lean/audit/NativeProof/TransferBytesChain.lean.inc)
preserve the unaffected prefix and suffix. After removal they describe
the shortened live sequence. The old final slot may still hold bytes.

The [descriptor replay](../formal/lean/audit/NativeProof/TransferImage.lean.inc)
starts empty and indexes initialized 24-byte cells by address. Every
bucket source must be present before any destination is installed.
Local arguments supply their observed words. A release removes all
cells in the allocation, including unused slots. The post-call
observations supply addresses for comparing the resulting contents.
They never initialize the next call. The [execution theorem](../formal/lean/audit/NativeProof/TransferExecution.lean.inc)
recovers the heap immediately before each transfer by running the
earlier calls and just the preceding operations in the current call.
It also identifies the owner of every bucket byte at that instant.

The [layout invariant](../formal/lean/audit/NativeProof/TransferFits.lean.inc)
places each initialized cell on a grid of 24-byte steps relative to a
live block. Distinct cells cannot partially overlap. A release removes
whole cells, including any stale tail. The [sequence proof](../formal/lean/audit/NativeProof/TransferSequence.lean.inc)
preserves this invariant through the events and operations within
each call. [Expanding a heap](../formal/lean/audit/NativeProof/TransferExpand.lean.inc)
to individual bytes respects writes, reads and releases, including
multiple writes that shadow older bindings at the same address.

The [byte interpreter](../formal/lean/audit/NativeProof/TransferPhysical.lean.inc)
starts with no initialized bytes. Appends and replacement writes
use the recorded local inputs. Growth and removal use only the old
bucket bytes. Saving a value or entry checks a bucket read and leaves
the bucket unchanged. The theorem proves agreement with the descriptor
interpreter, including every recorded bucket source and every supplied
post-call field. The [snapshot check](../formal/lean/audit/NativeProof/PlainSnapshot.lean.inc)
accounts for all 306 fields in these runs. Cleanup leaves the modeled
map empty. This says nothing about physical zeroization.

[Byte origins](../formal/lean/audit/NativeProof/TransferOrigin.lean.inc)
replace the byte values with positions in the input stream. A local
write records its call, operation and byte offset. Copies and shifts
carry those positions forward. Freeing a range removes them, even if
the next grant reuses the address. Looking up the designated inputs
reproduces the byte map at the end of each prefix. Combined with
[search continuity](../formal/lean/audit/NativeProof/PlainOrigin.lean.inc),
this identifies the earlier assignment behind all 24 bytes of each
stored-key descriptor used in a probe or comparison. It covers the
descriptor containing the pointer, length and capacity. The payload
bytes themselves are checked by the separate search and payload proofs.

[Release replay](../formal/lean/audit/NativeProof/ReleaseSite.lean.inc)
compares every free in both directions with the allocation events.
The original table operations determine the expected allocation
identities and sizes. Each occupied byte belongs to that allocation
before release and becomes vacant at release. The serial cannot be
used again, although another lifetime can receive the same address.

The [negative tests](../formal/lean/audit/NativeProof/transfer_proofs/src/main.mkt)
send the changed records to Lean even after the decoder
rejects them. Lean checks the entire affected transfer or free row
against the same call's events. Each positive control for a modified
C operand uses that process's grants to restore the expected address
or zero length. For a modified recording, the original row supplies
the positive control.

This qualification covers the measured direct histories. It trusts
the C projection, observers, decoding, target layout, allocator events
and library copy semantics. The checks establish separation for
observed local addresses. The next two checks add the inline bucket
stores and the descriptor copies in the direct helpers. General compiler
equivalence, provenance under address reuse, the allocator implementation
and the outer C store and undo routines remain open.

### Inline bucket header writes

The four bucket headers occupy 96 bytes in the table itself. Each contains
a pointer, a length and a capacity, in that order. The
[plan](../formal/lean/audit/NativeProof/HeaderPlan.lean.inc) starts
with four zero headers. It uses the pre-call rows, search results,
allocations for the arguments and the refusal schedule to predict stores. It
compares the resulting headers with the logical history, allocation
serials and transfer order. The [growth argument](../formal/lean/audit/NativeProof/HeaderGrow.lean.inc)
uses the projected unsigned reservation helper. It checks the append
guard, address arithmetic and returned space for a one-entry request.
The concrete history uses capacities up to eight.

The [observer](../formal/lean/audit/NativeProof/header_observe.c)
records the complete table at entry and return, and just the assigned
word at each store. The [reader](../formal/lean/audit/NativeProof/header_records/README.md)
checks the chronology of the shared log before separating observations.
The [store check](../formal/lean/audit/NativeProof/HeaderTrace.lean.inc)
requires the site, address, value, status, allocation tick and number of
completed transfers. The last two counts distinguish an append from
the following length increment even when no allocator call separates
them. A refused reservation still assigns the old pointer and reports
failure. A reservation within spare capacity assigns it and reports
success.

The [order proof](../formal/lean/audit/NativeProof/HeaderOrder.lean.inc)
uses the planned calls, transfer kinds and normalized allocation ledger
to reconstruct the ordered tags, call numbers, ticks and operation sites.
The original log projection and the merged execution for each layout
must both equal this sequence. The 242 records include 35 each for
entry, search completion and return, 45 transfers, 50 releases and
42 stores. Grants advance the clock. A release is logged before its
clock advance. Caller drops follow the return marker.

The [word interpreter](../formal/lean/audit/NativeProof/HeaderWords.lean.inc)
stores eight little-endian bytes at a time. Missing bytes prevent
readback. The [separation check](../formal/lean/audit/NativeProof/HeaderDisjoint.lean.inc)
keeps every allocation and each nonempty source and destination,
including observed locals, outside the table. The
[merge](../formal/lean/audit/NativeProof/HeaderMerge.lean.inc) inserts
the stores into the transfer and allocation sequence, preserving the
order of ties. The [prefix theorem](../formal/lean/audit/NativeProof/HeaderPrefix.lean.inc)
recovers all four headers after every prefix of that sequence.
The [execution theorem](../formal/lean/audit/NativeProof/HeaderExecution.lean.inc)
threads one byte map through the 35 calls and checks the 306 descriptor
observations against it. Cleanup removes the modeled bucket bytes.
The remaining inline words do not authorize access to released storage.

On calls 10, 12 and 15, the [growth handoff](../formal/lean/audit/NativeProof/HeaderHandoff.lean.inc)
proves the exact sequence of grant, copy, release, capacity store,
pointer store, append and length store. Both allocations are live
and disjoint during the copy. Only the capacity store intervenes
between releasing the old allocation and installing its replacement.
The prefix theorem describes bits during this interval. The observer
avoids reading the old pointer there.

At each call boundary, [ownership](../formal/lean/audit/NativeProof/HeaderBinding.lean.inc)
relates every nonzero header to a unique live allocation covering its
full capacity. Across the 140 post-call headers, the live entries
occupy 7,344 bytes out of 13,440 bytes of capacity, counting repeated
observations. Call 28 leaves bucket 1 empty with 384 bytes still
allocated. Call 30 uses that same allocation.
The [search proof](../formal/lean/audit/NativeProof/HeaderSearch.lean.inc)
reads the selected header from the preceding byte map. For all 101
stored-key observations it places the observed cell at the indexed
entry and traces each of its 24 bytes to an earlier local input.
The [erase proof](../formal/lean/audit/NativeProof/HeaderErase.lean.inc)
binds the saved entry and the exact unsigned move window to the
search-time allocation. Even a zero-byte move has checked arguments
and precedes the length decrement.

The [Lean controls](../formal/lean/audit/NativeProof/capture_proofs/templates/HeaderControls.lean.in)
reject reordered markers, redirected operands and changed header rows.
The five C variants restore the intended state before its next use.
For those variants, the positive control corrects the single observed
word using the same process's outgoing image. The measured runs still
trust the C projection, observer placement and completeness, log
decoding, allocator events, copy semantics and 64-bit layout. The
header proof takes the local inputs from the transfers. The next
proof checks them against the caller. The audit cannot detect an
unobserved store or distinguish
every stale pointer from a new pointer with the same bits. It gives
no additional coverage of linked instructions or arbitrary outer
store and undo histories.

### Local table copies and returned values

The [observer](../formal/lean/audit/NativeProof/local_observe.c)
records the address and bytes of an initialized vector or pair of
vectors. For a populated option it reads only the contained vector.
The [instrumentation](../formal/lean/audit/NativeProof/local_probes/src/main.mkt)
adds probes at named statements in disposable copies of the direct C
helpers and caller. It checks that removing the probes recovers both
inputs byte for byte. The [decoder controls](../formal/lean/audit/NativeProof/local_controls.sh)
exercise missing and duplicated statements, record widths, field
order, timestamps and call boundaries.

The [plan](../formal/lean/audit/NativeProof/LocalPlan.lean.inc)
uses the original requests, first matching indices, pre-call owners
and refusals to select one of five [paths](../formal/lean/audit/NativeProof/LocalRoute.lean.inc).
Each sample has two coordinates within a call. The tick counts
completed grants and releases. The ordinal counts all preceding
nonlocal markers in the same log, including zero-byte moves and
the return image. This locates stores and drops that share a tick.
The [trace checker](../formal/lean/audit/NativeProof/LocalTrace.lean.inc)
requires the exact sequence of sites, coordinates and fields.
The 548 observations cover 693 descriptors in each execution.

At every sample the [liveness check](../formal/lean/audit/NativeProof/LocalLive.lean.inc)
places the local object outside the table and live heap. It relates
each nonempty descriptor to its live payload. The [address checks](../formal/lean/audit/NativeProof/LocalPorts.lean.inc)
identify the query, the local sides of all 32 transfers involving
locals, and repeated observations of one object or its fields.
They require separate ranges for the objects with overlapping
scopes in the model. A later helper may reuse an expired slot.

The [scope reader](../formal/lean/audit/NativeProof/descriptor_scopes/src/main.mkt)
walks the caller and seven generated helpers. It follows calls at
their statements and tracks observed objects until the block that
declared them closes. A guarded assignment also links the result
inside the insert arm to the caller's option before its first sample.
The reader excludes repeated samples and dereferences of borrowed
objects. The [separation theorem](../formal/lean/audit/NativeProof/LocalScope.lean.inc)
proves that the 155 pairs in this projection, restricted to sites
on each path, select exactly the address pairs tested by the replay.
Across 35 calls the proof checks that 1,425 pairs of ranges are disjoint.
For example, the saved vector in the erase block must be separate
from its replacement at site 32 and the copy at site 35. Its scope
ends before site 36. This result concerns observed objects from
their first sample and the guarded copy. It does not establish
full stack separation.

The [copy proof](../formal/lean/audit/NativeProof/LocalEdges.lean.inc)
resolves a source to its last preceding observation and follows
the chain back to a caller argument, a saved bucket field or the zero
initializer. It checks payload ownership between observations.

The [key trace](../formal/lean/audit/NativeProof/LocalKeyRoute.lean.inc)
preserves the order of bytes across growth and overlapping moves.
For [each of 101 stored-key observations](../formal/lean/audit/NativeProof/LocalKeys.lean.inc)
all 24 bytes trace to one earlier caller key. For a replacement the
helper saves a value, and for an erase it saves a whole entry. The
[save proof](../formal/lean/audit/NativeProof/LocalSaved.lean.inc)
and [value proof](../formal/lean/audit/NativeProof/LocalValues.lean.inc)
track the selected 24 bytes through the preceding transfers to
offsets 24–47 of an append or 0–23 of a replacement. The
[return proof](../formal/lean/audit/NativeProof/LocalReply.lean.inc)
identifies the caller's result cell at delivery. For each of the ten
nonempty results the [lifetime proof](../formal/lean/audit/NativeProof/LocalIdentity.lean.inc)
identifies the original grant and shows that its block stayed live
at every allocator prefix through delivery. The continuity result
concerns the descriptor and its allocation. It makes no claim about
every intermediate write to the payload bytes.

The six present empty vectors all have owner zero. The
[last-write proof](../formal/lean/audit/NativeProof/LocalLatest.lean.inc)
checks all 16 results against the Core inputs and replies. The
source call supplied the same key and the returned value, succeeded,
and had no later successful operation on that key before the reply.
These conditions single out one call. On call 22, moving the save
back 96 bytes selects a different empty value. The owner check still
passes. The source changes from call 18 to call 16, which fails the
key check. This control changes the recorded operand in Lean.

The [drop proof](../formal/lean/audit/NativeProof/LocalDrop.lean.inc)
matches 15 entry and 35 key wrappers to the actual vector arguments.
Of 66 vector destructor calls, 23 consume empty vectors and 43 release
payloads. The four final bucket frees are separate. Two C controls
pass an equal copy to a destructor. The freed pointer and visible
result are unchanged, but the object address fails the check.

These claims cover 35 direct calls in each of six observations
across three allocator layouts and two C builds. The
[replay](../formal/lean/audit/NativeProof/capture_proofs/templates/LocalCapture.lean.in) uses the
same process for local copies, transfers, searches, releases and
headers within each run. The [portable report](../formal/lean/audit/NativeProof/local_reports.sh)
omits process addresses. The proof still trusts the projected C,
probe placement and completeness, decoding, the restricted reader
of C scopes, allocator observations and target layout. It does not establish
that the uninstrumented code has the same behavior, exclude hidden
intermediate operations, or recover C pointer provenance from equal
bits. General histories, the outer store and undo paths, compiler
equivalence and independent review remain open. This audit adds no
linked instruction coverage.

### Projected C assignments

The [assignment reader](../formal/lean/audit/NativeProof/descriptor_paths/src/main.mkt)
starts with the pinned C and the instrumented direct caller. It
tracks the most recent observation of each descriptor field. Each
invocation has its own bindings. Passing a borrowed key into removal
preserves the caller's binding. Updating the value field of an entry
preserves the source of its key. A repeated observation of the same
variable becomes the source for subsequent copies in that invocation.
The result records site numbers and source fields. It contains no
descriptor bytes, expected owners, timestamps or addresses.

The [Lean evaluator](../formal/lean/audit/NativeProof/LocalCode.lean.inc)
reads each source from the latest earlier occurrence of its site.
It reads all fields before installing the result. Forward references,
missing fields and invalid root indices fail. The
[projection theorem](../formal/lean/audit/NativeProof/LocalAssign.lean.inc)
checks the exact ordered sites and operands against the five modeled
paths. For any row of one of those five kinds and any input words,
executing its projected instructions gives the modeled descriptor
sequence. On a checked run, the initial words are the two caller
descriptors, the selected fields of the first transfer when saving
from a bucket, and the zero initializer. The computed sequence agrees
with every observed field. The original trace separately checks
locations, owners, order and liveness.

For example, changing the return in `mk_fn30` from `v5` to `v4`
leaves the observation of `v5` intact. The next result now comes
from site 13 instead of site 14. The [mutation proof](../formal/lean/audit/NativeProof/LocalBypass.lean.inc)
establishes equality of the entire sequence of sites and words for
this and six other edits for all input words. The original sequence
of operands differs in every case. Eight other altered paths give
different results when the inputs carry distinct labels.
The [live tests](../formal/lean/audit/NativeProof/assignment_cases/src/main.mkt)
execute only the seven variants with unchanged sources at the roots.
They test whether the existing byte and address checks detect these
edits. The exact operand comparison is a separate check of the C
projection after the original file has been pinned.

This theorem concerns descriptor words for a selected path. The
control proof below supplies the path. The reader remains a trusted
interpretation of the covered declarations, expressions, wrapper
calls and returns.

### Direct C branch choices

On a refused append, the growth helper sets `ok` to zero. The generated
code negates that bit, drops the entry and returns a tagged error.
`mk_fn29` tests the tag and returns zero. The outer insert negates
that result and returns early. The caller must skip both the read
of the successful result and the assignment to `old`. The inner option
has no meaning on this arm.

The [reader](../formal/lean/audit/NativeProof/descriptor_paths/src/control.mkt) follows
scalar assignments and returns alongside the descriptor operands.
It explores the five valid input combinations and joins common
prefixes into one tree. A split requires a guard. An unexplored arm
blocks execution. The [Lean interpreter](../formal/lean/audit/NativeProof/LocalControl.lean.inc)
starts with empty registers. It consumes a search result once and a
growth status only if reached. Reading an unavailable register or
inactive result field fails. The short circuit skips the option
field on error.

The [exhaustive check](../formal/lean/audit/NativeProof/LocalBranch.lean.inc)
covers the two operations, two search outcomes and three possible
growth observations (absent, refused or successful). Exactly five
combinations reach a return. Each yields the ordered conditions and
outcomes, reply tags and exact descriptor instructions for the
corresponding route. The other seven combinations fail. The proof
compares the computed route with the table plan after execution.
This result quantifies over those input flags and arbitrary initial
descriptor words.

For the [observed inputs](../formal/lean/audit/NativeProof/LocalFlags.lean.inc),
the operation comes from the original table call. The search proof
recovers the first match from probes and byte comparisons in the
selected bucket. The growth result comes from the status recorded
at the pointer assignment. Even with spare capacity there is one
such assignment. A hit or a removal has none. The
[joint theorem](../formal/lean/audit/NativeProof/LocalSelection.lean.inc)
uses the same call index, search frame, header, transfers and local
observations. It checks both reply tags against the payload ledger,
including present empty values. Running the computed instructions
reproduces all observed sites and descriptor words.

The [C observer](../formal/lean/audit/NativeProof/guard_trace/src/install.mkt)
wraps each covered condition once. Erasing the wrappers recovers
the instrumented source before this addition. The
[decoder](../formal/lean/audit/NativeProof/guard_trace/src/check.mkt) checks
the allocation clock and position among all markers. Lean also
[checks the combined order](../formal/lean/audit/NativeProof/LocalInterleave.lean.inc)
of decisions and local observations. Moving guard 7 past sample 23
on call 16 leaves both separate lists unchanged. The combined order
rejects that trace. The guard records give the truth value of the
whole short-circuit expression. They do not record individual reads
inside the expression.

The [two edits](../formal/lean/audit/NativeProof/LocalBranchControls.lean.inc)
preserve every descriptor assignment. Inverting the test in
`mk_fn29` and exchanging its returns also preserves the reply. Dropping
the negation in the outer insert instead reverses the error bit on
each insert miss. Only the first variant runs in C. The second is
checked on the projected program.

The reader, mapping from C conditions to Lean expressions, probe
placement and decoding remain trusted. The control interpreter takes
the first-match result as an input. The following checks explain how
the caller computes it and which additional conditions the helpers
evaluate.

### Direct caller lookup and generated bounds

The direct caller computes its own bucket and first match before
the generated code takes ownership. The [loop model](../formal/lean/audit/NativeProof/LocalLookup.lean.inc)
tracks the running slot, candidate index, stored key and comparison
outcome. Unequal lengths skip comparison. Two empty keys match
without a read through either payload pointer. On equal nonzero
lengths the model assumes that `memcmp` returns zero exactly for
equal byte sequences. It ignores the sign of a nonzero result.
The first-match theorem also applies to chains with repeated keys.
A miss ends at the chain length, a fact lost by recording only an
optional index.

The [condition interpreter](../formal/lean/audit/NativeProof/LocalPredicate.lean.inc)
checks the expression between `if` and `break` against the printed
tree. It evaluates the right operand of each Boolean operator only
when required. It gets stuck if a requested library comparison has
unequal or zero lengths or no valid result. On every reached
candidate the tree yields the modeled break decision and ordered
tests. The schedule predicts 56 length tests, 40 empty-key tests
and 38 comparisons. The library wrapper measures the last count.
The [subexpression replay](#ordered-direct-evaluations) measures
all three. Two changed trees attempt a comparison on an
empty pair or mismatched lengths and get stuck.

The [caller proof](../formal/lean/audit/NativeProof/LocalCaller.lean.inc)
relates a lookup before each modeled mutation to the initial table
and preceding reports. For sound tables and valid keys it proves
agreement with the generated search model. The table's capacity
budget bounds the 48-byte request arithmetic. The [direct schedule](../formal/lean/audit/NativeProof/LocalLookupPlan.lean.inc)
also checks the harness limit of eight entries. Only a full-bucket
insert miss requests storage. The [joint replay](../formal/lean/audit/NativeProof/LocalCallTrace.lean.inc)
matches each of the 35 computed lookups to the selected inline header,
generated search result, flags, reservation requests, guard sequence
and local assignments for that call.

The [caller observer](../formal/lean/audit/NativeProof/local_lookup_observe.c)
samples 46 hash steps and 56 candidates. Its extra reads identify
stored keys even when length alone rules out a match. The 38 library
calls request a total width of 45 bytes. Neither number measures the
loads inside the library. The [operand proof](../formal/lean/audit/NativeProof/LocalOperands.lean.inc)
checks the ordered stored and query addresses, positive widths,
disjoint ranges and equality results against the generated search
frame and caller plan. A comparison with the two pointers exchanged
cannot appear in that row, including on an equal key. The
[reader](../formal/lean/audit/NativeProof/caller_lookup/src/planned.mkt)
checks the source block, the pre-call phase, allocation clock,
descriptor locations, hash byte addresses and candidate bytes.
Actual pointer values stay in disposable projects.

The [bounds proof](../formal/lean/audit/NativeProof/LocalLimits.lean.inc)
uses capacity *after* reservation on all ten appends. On seven of
them the old capacity would incorrectly predict a fault. The five
refusals skip the test. First-match bounds keep six replacements
on the direct index and ten erases off the fault path. These tests
predict the offsets and widths of 42 entry accesses outside growth.
The [destructor proof](../formal/lean/audit/NativeProof/LocalCapacity.lean.inc)
extracts the third 64-bit word of each observed byte-vector descriptor.
The 43 positive capacities select the actual live releases in order.
The 23 zeros skip release. This covers the 66 vector drops in the
direct calls. Cleanup after the last call is separate.

The [order proof](../formal/lean/audit/NativeProof/LocalLimitOrder.lean.inc)
weaves the 92 conditions into the guard and descriptor schedule.
It checks all 902 markers, including a control that delays the
replacement test on call 4 while preserving both separate streams.
The [condition reader](../formal/lean/audit/NativeProof/condition_capture/src/limits.mkt)
checks raw timestamps and neighboring transfer or release markers.
Lean receives the operands, truth values and combined order, with
the allocation tick also retained on each vector test.

The [live edits](../formal/lean/audit/NativeProof/local_controls.sh)
reverse comparison operands, increment the cursor on a miss or force
the safe remainder expression during replacement. All preserve the
earlier replies and descriptor observations. The decoder checks each
altered event individually against a corrected trace from that same
process. The [Lean replay of the edited executions](../formal/lean/audit/NativeProof/capture_proofs/templates/LookupEdits.lean.in)
rejects the observed argument order and accepts its reversal. It
also matches the observed exit indices and bounds tests to the
two changed computations and distinguishes each from the original.

The production of these observations still relies on the C projections,
observer placement, decoding, ABI and library contract. Textual erasure
of wrappers and the negative controls do not prove preservation by
instrumentation, completeness of observed reads, C pointer provenance
or compiler equivalence. The observed schedule is specific to the 35
direct calls in three layouts under ordinary C and ASan with UBSan.

### Ordered direct evaluations

The [subexpression observer](../formal/lean/audit/NativeProof/local_predicate_observe.c)
wraps each operand of the caller's short-circuit expression. C
still decides whether the next operand executes. Each wrapper
records the candidate index, both lengths and the Boolean result
and returns that result. The extra length reads are diagnostic.
The [evaluation proof](../formal/lean/audit/NativeProof/LocalEvaluation.lean.inc)
relates evaluation with these records to the original expression
model. For any modeled query and chain, walking the instrumented
tree reproduces the original cursor and the predicted operand order.
The 35 calls evaluate 56 length comparisons, 40 empty-key tests
and 38 negated library results. The [live edit](../formal/lean/audit/NativeProof/condition_capture/src/predicates.mkt)
repeats the empty test only after a false result. This preserves
the cursor and all comparison calls. The observed 172-event trace
matches the changed tree and fails the original check.

Each subexpression record includes its position among the other
lookup records. An offset counts preceding query, hash, bucket,
candidate, comparison and exit records across the file. The
[lookup order theorem](../formal/lean/audit/NativeProof/LocalPredicateOrder.lean.inc)
proves uniqueness given the ordered tags and these offsets with
their payloads. Moving the result of `!memcmp` just before its call
on input 16 preserves both lists of values and changes the offset.
The observer also writes the 379 lookup tags into the shared file.
The [phase theorem](../formal/lean/audit/NativeProof/LocalPhase.lean.inc)
checks the ordinary tags used by the lookup theorem, the allocation
ticks and the number of earlier non-lookup marks in each call. All
lookup marks precede the entry image. Delaying the exit past that
image would leave the two streams and the tick unchanged.

The [direct schedule](../formal/lean/audit/NativeProof/LocalTimeline.lean.inc)
uses the first match, operation, capacity, reservation result and
payload owners. Its 1,144 marks project to the earlier header and
transfer log, ordered local events and condition operands. Four
marks are final cleanup. The [window proof](../formal/lean/audit/NativeProof/LocalWindows.lean.inc)
places each bounds test between its branch and the operations it
protects. It includes zero-width shifts. Each payload free follows
a positive capacity test at the same tick. This rule excludes final
bucket cleanup. The [clock proof](../formal/lean/audit/NativeProof/LocalClock.lean.inc)
checks the prefix of allocator actions at every marker. Input grants
precede the entry image. Within a call, seven grants advance the
clock after the append argument and before the first growth copy
or capacity store. A free advances it after the release marker.
The proof checks grant and free kinds. Block identity and liveness
remain the responsibility of the address and release proofs.

The [joined theorem](../formal/lean/audit/NativeProof/LocalSequence.lean.inc)
gives existence and uniqueness of the projected sequence at every
direct input. It binds the predicate run, first index, timed
operation sequence and the adjacent tests for that call.
The [swap theorem](../formal/lean/audit/NativeProof/LocalSwap.lean.inc)
considers every adjacent decision and nonlocal mark in either
order. Exchanging them preserves both projected lists and the
positions of all descriptor samples. The combined check rejects
all 182 alternatives. In 162 cases the two marks even share a tick.
For example, on call 10 the capacity check comes before the entry
write at tick three. Reversing them leaves every separate value
and clock reading intact.

The [replay](../formal/lean/audit/NativeProof/capture_proofs/templates/TimelineCapture.lean.in)
uses the tag, operand and timing projections decoded from live
files. The [portable reconstruction](../formal/lean/audit/NativeProof/evaluation_index/src/main.mkt)
predicts the same 1,523 marks without reading a process address.
This result establishes the order of the recorded C evaluations
for this schedule. The byte check below addresses how the reader
obtains those records.

### Reading the two direct C logs

The first shared marker is `U 1 1 Q` followed by LF. Appending CR
before LF produces a different file, but the former text reader
reported the same marker. The [byte reader](../formal/lean/audit/NativeProof/observer_stream/src/main.mkt)
now checks both snapshots before taking projections. Each file is
read once. In particular, separating the predicate records no longer
rewrites the lookup file.

The [Lean reader](../formal/lean/audit/NativeProof/LocalWireShape.lean.inc)
takes the channel and the byte sequence. A `B` in the lookup file
carries four decimal vector fields. A `B` in the shared file
carries a table address and a hexadecimal image. The channel and
tag select the field types. The [framing theorem](../formal/lean/audit/NativeProof/LocalFrame.lean.inc)
requires printable nonempty fields, one space between fields and an
LF after every record. The [decimal](../formal/lean/audit/NativeProof/LocalDecimal.lean.inc)
and [image](../formal/lean/audit/NativeProof/LocalWireHex.lean.inc)
proofs characterize successful decoding in both directions. Unsigned
integers fit 64 bits. A dash represents zero bytes. Each nonempty
image uses exactly two lowercase hexadecimal digits per byte. The
[typed reader](../formal/lean/audit/NativeProof/LocalWireReader.lean.inc)
consumes all fields and records. Semantic checks such as the number
of bytes in a candidate key still belong to the model and the
comparison with the actual operands.

The [shared trace](../formal/lean/audit/NativeProof/LocalWireTransfer.lean.inc)
consumes the process's observed headers, moves, releases and local
samples in the modeled order. At a local sample it counts earlier
header, transfer and release markers, including entry, search and
return. At a header write it counts completed moves. An empty move
advances both counts. The [lookup trace](../formal/lean/audit/NativeProof/LocalWireLookup.lean.inc)
uses the caller's address for the query object and the generated
search frame for the payload, bucket and probe operands. It retains
both comparison addresses in argument order. The field layouts follow
from the constructors for [shared records](../formal/lean/audit/NativeProof/LocalWireSharedShape.lean.inc)
and [lookup records](../formal/lean/audit/NativeProof/LocalWireLookupShape.lean.inc).

The [joint theorem](../formal/lean/audit/NativeProof/LocalWireJoined.lean.inc)
establishes that each reader returns the matched rows exactly on
the observed byte sequence. The 379 lookup markers in the shared
file agree in order with all 379 lookup records on call number,
tick and tag. The [disposable replay](../formal/lean/audit/NativeProof/transport/src/main.mkt)
includes every byte of both files, including addresses, table images
and final line endings. To keep Lean input compact, the Makoto writer places
a high byte of one above each little-endian line. The [packing proof](../formal/lean/audit/NativeProof/LocalWireBytes.lean.inc)
recovers all original bytes, even trailing zero bytes. The archive
retains no process-specific log or proof input.

### Reading all five direct table outputs

For example, a missing previous value prints as `null`. A present
empty vector prints as `[]`. A JSON reader can also accept a repeated
field or another spelling of the same key. The
[reply reader](../formal/lean/audit/NativeProof/LocalReplyWire.lean.inc)
uses the 35 distinct compact encodings of this history's reports.
Each line identifies one report independently of its position. The
ordered result must agree with both the Core replay and the projected
C model. This is a finite dictionary for the fixture. It covers all
16 present previous values.

On stderr the [owner encoder](../formal/lean/audit/NativeProof/LocalOwnerWire.lean.inc)
derives the compact lines from the argument identities, reports,
payload history and buffer ledger. It checks the lengths before
relying on paired lists. A line starts a call even if the call has
no events or fields. The [allocation reader](../formal/lean/audit/NativeProof/LocalArenaWire.lean.inc)
recovers each grant or free and each descriptor address and
little-endian 192-bit image. The [grouping proof](../formal/lean/audit/NativeProof/LocalArenaGroups.lean.inc)
recovers the original call boundaries, ordered events, fields and
cleanup. It also proves the reverse direction. No different byte
sequence gives the same groups with the same owner lines and slab
header. Only the reused-slot run has a header. Its 30,720-byte
extent starts at the first grant.

The [search reader](../formal/lean/audit/NativeProof/LocalSearchRead.lean.inc)
works back from each exit in `plain.search`. The comparison supplies
the key descriptor for the preceding probe. The bucket separates
query hashing from candidate checks. Replaying the reconstructed
[search](../formal/lean/audit/NativeProof/LocalSearchWire.lean.inc)
checks repeated addresses, clocks, requested and reached offsets,
and the exact sequence of probes and byte loads. The
[correspondence proof](../formal/lean/audit/NativeProof/LocalStreams.lean.inc)
identifies the only bytes for those frames and answers. Every use of
a stored key has a matching descriptor in the preceding snapshot.

The [process theorem](../formal/lean/audit/NativeProof/LocalProcess.lean.inc)
ties these three results to the shared and lookup logs using the
same search frames. The caller's first match and request plan agree
with the generated search and the reports. For this run the five
readers return the checked results together exactly on the five
observed byte strings. This property does not order writes to
different files.

The [capture](../formal/lean/audit/NativeProof/transport/src/main.mkt)
keeps the original bytes in a disposable project. The
[binary reader](../formal/lean/audit/NativeProof/LocalTransport.lean.inc)
packs each snapshot independently of the Makoto numeral writer.
For arbitrary bytes the fold followed by unpacking is the identity,
including a trailing zero, blank line or missing final LF. The
kernel compares the two lists of numerals for each output.

The link to actual C writes still assumes complete capture, correct
file selection and copying, binary I/O and the elaborator's delivery
of the bytes. The proofs check concrete inputs. They leave open the
placement and erasure of probes, preservation of expression evaluation,
C layout and library contracts, hidden operations, completeness of
machine loads, compiler preservation and arbitrary C histories.

### Order of completed C output lines

Two operations can exchange their writes to different files without
changing either file. In the table harness the owner record starts
before lookup and ends after the reply. Tracking the start of the
record would give the wrong order for these two lines.

The [stdio observer](../formal/lean/audit/NativeProof/local_output_observe.c)
keeps an unfinished line for each destination. On each LF it records
the destination byte followed by the original line, including the LF.
It checks file names, open modes, write results and closure. Exceeding
the fixed buffers, leaving a fragment or failing a write invalidates
the run. The [schedule](../formal/lean/audit/NativeProof/LocalOutputPlan.lean.inc)
uses the lookup phases, shared timeline, search plan, allocation
events and field plan. It checks that the six input lists have 35
entries and locates the search boundaries relative to the argument
samples. It includes cleanup and the reused allocator's extra header.

At each step the [reader](../formal/lean/audit/NativeProof/LocalOutputTrace.lean.inc)
takes the next line from the destination specified by the schedule
and checks its tag and entire payload. The schedule, journal and
five files must end together. The [joint theorem](../formal/lean/audit/NativeProof/LocalOutput.lean.inc)
identifies the five projections with the inputs of the process
theorem. For those inputs there is exactly one accepted journal.
Injectivity of the binary encoding extends this result to byte
strings. In particular, [exchanging adjacent lines](../formal/lean/audit/NativeProof/LocalOutputSwap.lean.inc)
with distinct tags leaves all five projections intact and fails
the check even if the payloads coincide.

The [buffer proof](../formal/lean/audit/NativeProof/LocalOutputBuffer.lean.inc)
models the loop that receives one destination and one byte at a
time. For every prefix, the journal's tags are the destinations of
the LF bytes in submission order. For each destination, its journal
lines followed by its unfinished fragment reconstruct every submitted
byte in order. This includes zero bytes and interleaved fragments.
When all fragments are empty and the journal passes the joint check,
the submitted bytes agree with the five decoded files and the order
of the LFs agrees with the model. This argument assumes the sequence
of successful submissions. It does not derive it from the C code.

The [live proof](../formal/lean/audit/NativeProof/transport/src/main.mkt)
reads the journal and the same five disposable snapshots used in
the binary transport checks. The [C controls](../formal/lean/audit/NativeProof/local_output_controls.sh)
move the shared search marker before the search exit and finish the
owner line before the reply. The per-file checks still succeed on
the altered execution. The order check rejects it.

Line order alone leaves the timing of unfinished fragments open.
The next audit checks the submissions that produced these lines.

### Faithful C observer submissions

A delayed owner prefix can leave all five files and their entire
journal unchanged. In the [altered C caller](../formal/lean/audit/NativeProof/local_submission_controls.sh),
`record_inputs` runs after the lookup. Its first bytes should have
appeared before lookup began. The extra check detects the delay
even when the observer reports the changed execution accurately.

**From C sites to probes.** The [stdio audit](../formal/lean/audit/NativeProof/stdio_inventory/README.md)
compares Clang trees for the same instrumented table harness with
and without redirection. It checks the argument expressions and
destinations of the calls in local function bodies, including
unreached branches and diagnostics. It checks forwarding operands
and the order of direct helper calls in the syntax. Write totals
in this inventory include failure paths. Only successful executions
supply receipts.

The [memory audit](../formal/lean/audit/NativeProof/local_memory_sites.sh)
starts earlier, with the original generated C and table driver. It
checks the projected bodies of the caller, release helpers and
reachable generated functions. It retains the type and position of
each lvalue conversion and checks the operand of each update. At
three caller sites a helper takes the address of the original
expression. The comparison reinstates the load there and separately
checks the read and return in the helper. The key hash must use
the single byte read through the pointer. The bucket and candidate
must come from the addressed descriptors. The candidate loop
also reads bytes for diagnostics. The generated load must log its
requested index, actual index and original result before returning
that result.

The audit checks the expressions and printed arguments for the
direct moves, releases, comparison and selected tests. The
[clock audit](../formal/lean/audit/NativeProof/table_syntax/README.md)
checks modification sites, bindings and direct address uses of
the event array, counters, transfer state and stream variables.
A [pre-build pass](../formal/lean/audit/NativeProof/probe_placement/README.md)
matches the local addresses and widths to the source site table,
checks the order within each body and the five local conditions,
and checks header and search probes against neighboring statements. It compares the
disposable C files before and after inspection. The source
comparison is structural. It uses named operands,
normalizes parentheses and other implicit conversions, and removes
known probes. It counts syntactic alternatives even when only one
can execute. In particular, a matching read site does not supply
a dynamic receipt for every evaluation of that expression.

**From library calls to bytes.** In the [disposable build](../formal/lean/audit/NativeProof/local_submission_observe.c),
stdout and stderr have separate seekable temporary files. Each
successful write to one of the five files is flushed. The probe
checks the file type, device, inode, cumulative extent and stream
position. It reads just the new range with `pread`. A separate
record at the start of `output_record` takes the handle, destination
and bytes supplied by the line observer. The two records must be
adjacent. The readback covers the bytes actually written by the
library, including integer formatting. The standalone fixture
exercises a counted write containing a zero byte. The table runs
use formatted, string and single-character writes. A zero-length
`fwrite` produces no submission.

The [binary reader](../formal/lean/audit/NativeProof/LocalSubmissionRead.lean.inc)
reads the disposable input separately for the two lists of operations.
They share the open and close events. A write has one normalized
opcode in Lean. The [route proof](../formal/lean/audit/NativeProof/LocalOutputRoute.lean.inc)
checks the live destination before each operation. It distinguishes
first truncation from append, permits a handle to be reused after
close and requires all three temporary streams to close. The two
standard streams retain their bindings. The
[packed representation](../formal/lean/audit/NativeProof/LocalSubmissionWord.lean.inc)
uses a high sentinel so trailing zeros are significant. A
[separate reduction](../formal/lean/audit/NativeProof/LocalSubmissionCanonical.lean.inc)
checks every length and terminal LF flag against the payload,
including the width of the last write of each line.

For the [joint theorem](../formal/lean/audit/NativeProof/LocalSubmission.lean.inc)
each write agrees with the observer at the same ordinal, including
the handle, tag, length and bytes. No different observer list can
pass against those calls. The [line assembly](../formal/lean/audit/NativeProof/LocalSubmissionLines.lean.inc)
has a unique accepted journal. Its completed tags are exactly the
modeled LF schedule. The [byte theorem](../formal/lean/audit/NativeProof/LocalSubmissionBytes.lean.inc)
carries a pending fragment through the assembly proof for an
arbitrary destination. At completion the concatenated observer
payloads equal that file in the same decoded execution.

**Checks outside Lean.** The [print recipes](../formal/lean/audit/NativeProof/submission_plan/src/main.mkt)
reconstruct the function and nonempty payload for each write from
the validated files. The [byte schedule](../formal/lean/audit/NativeProof/submission_trace/src/main.mkt)
uses the owner plan, calls and completed journal. It inserts each
unfinished prefix before the corresponding lookup, release test,
hit test or value drop. It subtracts the bytes already sent when
the line resumes. The per-file recipes and the destination of
every byte together determine the interleaving of those writes.
The check covers present empty values as well as nonempty values
and misses. It does not order arbitrary opens or flushes against
unrelated writes.

The proof starts with the two elaborated lists. The Clang frontend,
site projection, descriptor and path observations, successful I/O,
binary transport and delivery of the inputs to Lean remain trusted.
The reader rejects an interior LF in a submission. The proof checks
the final LF flag and the reconstructed bytes. The extra flushing
and files can affect an execution.

### Preserving direct C evaluations

**What Lean proves.** The [evaluation relation](../formal/lean/audit/NativeProof/LocalCEvaluation.lean.inc)
uses finite trees. Each memory action supplies its actual effect
to a continuation. A caller can choose its next address or branch
using that effect. An insertion preserves the original continuation
for every possible result of an extra read, allowing the observer
to stop. The relation also covers a private output and a wrapped
program output. A successful instrumented execution implies an
original execution with the same return value and ordered program
trace, agreement on visible memory and the same flushed contents
of each public file. This induction compares the two executions
as they proceed. It does not require a premise saying that they
took the same path.

For an original execution, the [extension criterion](../formal/lean/audit/NativeProof/LocalCExtension.lean.inc)
characterizes when a matching observed execution exists. At a
retained memory operation, `Ready` checks only the continuation of
a successful operation. At a probe, it requires the operation to
succeed. A stopped observation fails the condition. Sequencing
composes the insertion rules through the value returned by the
first operand. Extra samples can precede an operand or follow it
at an address chosen using its result. Their values need not agree
if the operand writes through an alias.

The [memory model](../formal/lean/audit/NativeProof/LocalCFrame.lean.inc)
keeps freed, uninitialized and initialized cells in one byte map.
The visible set covers original storage throughout a run, including
addresses reused across lifetimes. A probe may read either side.
Any target byte in the visible set disqualifies a probe write, even
a store of the previous value. Original operations stay on visible
storage. The rules distinguish prefix from postfix results and read
move sources before modifying any destination. The
[library correspondence](../formal/lean/audit/NativeProof/LocalCLibrary.lean.inc)
derives the inputs of the [wrapper contracts](../formal/lean/audit/NativeProof/LocalMemoryEffects.lean.inc)
from these same memory actions. The copy result agrees on the entire
readable image. Comparison uses the two evaluated ranges, which can
alias. It allows any coupled mismatch function with the required
sign. Zero-length comparisons bypass the caller wrapper. A late
logging failure leaves an already executed library effect in place.

The [stdio model](../formal/lean/audit/NativeProof/LocalStdioEffects.lean.inc)
allows arbitrary draining of a buffered prefix. The checked side
flushes and reads the new bytes without changing position. The
[forwarding proof](../formal/lean/audit/NativeProof/LocalStdioForward.lean.inc)
covers copying formatted output, the length and return checks,
the successful return class of `fputs` and the zero-width block
case. The [journal proof](../formal/lean/audit/NativeProof/LocalStdioJournal.lean.inc)
accounts for every prefix of a verified submission sequence, including
bytes still waiting for the line terminator. These are logical library
contracts. Physical load order inside libc, environment effects and
reads by a concurrent file user are outside them.

**What the C replay checks.** The [tree reader](../formal/lean/audit/NativeProof/object_layout/src/main.mkt)
preprocesses the original System fixture and a separately instrumented
copy. It checks bindings for six constants and compiles
[layout assertions](../formal/lean/audit/NativeProof/object_layout/README.md)
in each translation unit. The [evaluator](../formal/lean/audit/NativeProof/table_machine/src/main.mkt)
takes 52 original and 83 observed function bodies as input. Eighteen
more reachable observed definitions implement the stdio boundary.
Their contracts are checked against a separate live process. Operand
evaluation distinguishes address formation, array decay, implicit
loads and updates. The three helpers that take addresses retain
the actual dereference. A diagnostic read of a candidate byte does
not count as the displaced load. Parentheses and address-preserving
casts add no event. The evaluator uses Clang's underlying integer
type to compare conversions across typedef spellings.

The [object store](../formal/lean/audit/NativeProof/table_machine/src/main.mkt)
uses distinct virtual slots for original and added objects. Both
executions start with separate storage, inputs and stream state.
The interpreter checks live extents, alignment and initialized bytes.
A simulated heap pointer carries an allocation identity. Complete
pointer slots retain that identity through aggregate assignments,
copies and overlapping moves. A shorter overwrite drops it. The
evaluator checks the identity at typed pointer loads, heap accesses
and release, including when the numeric address has been reused.
These checks cover the fixture's pointer representations. They
do not define general C provenance. The [comparison](../formal/lean/audit/NativeProof/local_c_preservation.sh)
tests complete ordered event lists, final visible objects including
their initialization masks, and both standard streams. The
[live cross-check](../formal/lean/audit/NativeProof/simulated_streams/README.md)
compares the order and destinations of output calls to the readback
journal. It checks the exact reply bytes and independently decodes
address-bearing files from each process. See the [measured coverage](native-proof-tasks.md#preserving-direct-c-evaluations-on-december-17).

**Remaining assumptions for this replay.** The whole-run comparison
trusts the Makoto evaluator. No Lean derivation yet covers every
Clang body. The replay fixes the other
operand orders, uses little-endian storage with chosen zero padding,
models aggregate values by bytes and couples allocation outcomes
and address assignments. It assumes defined provenance, valid
subobjects and `restrict` usage, nonobservable pointer
representations outside the logs, ordinary nonvolatile memory,
the known fortified calls and successful single-threaded library
behavior. Separate files, a stable locale, adequate resources and
callers insensitive to `errno`, buffering and physical descriptors
are required. Compiler preservation, arbitrary histories and the
outer store still need proofs.

### Direct C insertion and safety

**Claim.** The [source-bound proofs](../formal/lean/audit/NativeProof/LocalCDirectProof.lean.inc)
start from live C operands and environment conditions. They derive
`Inserts` and `Ready` for the modeled expressions. A successful
measured execution is no longer an input for these conclusions.
The [runner](../formal/lean/audit/NativeProof/local_c_direct.sh) stages
the files and invokes the checker. It does not execute the C evaluator,
read its events or use its verdict. The preceding whole-run measurements
are separate evidence.

**What is connected to source.** The [Lean reader](../formal/lean/audit/NativeProof/LocalCSource.lean.inc)
retains every ASCII line with a final LF. The kernel checks the
[equations for both files](../formal/lean/audit/NativeProof/LocalCDirectSplice.lean.inc).
An unchanged run consumes the same lines on each side. A changed run
has two explicit sides. The [edit list](../formal/lean/audit/NativeProof/LocalCSplice.lean.inc)
renders both memory macros and all 42 local samples from typed operands.
Other edits have literal text. A second [condition grammar](../formal/lean/audit/NativeProof/LocalCDirectTests.lean.inc)
checks the branch expressions and surrounding statements.
These are fixture-specific productions with handwritten semantics.
The reader, the correspondence between these productions and C,
the supplied scope intervals, name resolution, preprocessing and
the implementation's ABI still require trust. In particular an
unchanged run may change in both files. Source equality alone
does not give those lines an operational interpretation.

**Memory and calls.** The [operand proof](../formal/lean/audit/NativeProof/LocalCInterleave.lean.inc)
assigns a label to each lvalue conversion, including repeated reads.
Each tree forms its own field addresses. A schedule must visit every
label once and respect pointer and conditional dependencies. For growth,
the selected size is read again, with `new_size` chosen on equality.
For a shift, `sizeof(mk_s6)` needs no read. The [allocation lemma](../formal/lean/audit/NativeProof/LocalCCalloc.lean.inc)
derives a disjoint zero-filled region from an unused grant. The
[move proof](../formal/lean/audit/NativeProof/LocalCMoveSites.lean.inc)
uses the pre-move source image even on overlap. In either wrapper
there is one retained memory primitive, with the same pointer result
and writes. The [plan](../formal/lean/audit/NativeProof/LocalCTransferPlan.lean.inc)
supplies the 13 expected operations, sizes, indices and clock bounds.
It does not establish that a control path reaches them.

The [hex loop](../formal/lean/audit/NativeProof/LocalCHex.lean.inc)
performs two distinct source loads per byte. It proves the index,
digit, private buffer, terminating zero and output bounds through
384 bytes, including the empty case. Non-null and address bounds
are domain conditions. The model uses private nonescaping scratch
space. [Header observations](../formal/lean/audit/NativeProof/LocalCStored.lean.inc)
obtain the field's eight bytes from the preceding write, including
for a postfix update. An overlapping flag uses the new image. The
[four statements](../formal/lean/audit/NativeProof/LocalCDirectHeader.lean.inc)
load the pointer twice, once to form the address argument and once
to read the new field. The proof establishes that the pointer slot
survives the preceding write by disjointness and permits interleaving
with the flag read. The caller supplies the original write, its field
address, a separate pointer slot and any outside flag byte.
[Sample arguments](../formal/lean/audit/NativeProof/LocalCSample.lean.inc)
read the pointer for `&(*x)` once and do not load a non-VLA
`sizeof` operand. The [declarations](../formal/lean/audit/NativeProof/LocalCDirectTypes.lean.inc)
bind each spelling to the base type within a specified interval.
Clang separately checks each expression's type and size and the
layout offsets. Only the selected subobject needs initialized bytes.

**Tests and output.** The [retained decisions](../formal/lean/audit/NativeProof/LocalCTestRetained.lean.inc)
include the helper calls and cleanup bypass. For [guards 7 and 9](../formal/lean/audit/NativeProof/LocalCTestSample.lean.inc)
the test result determines whether the sample runs. Guard 7 does not
read the option tag on error. The [lookup projection](../formal/lean/audit/NativeProof/LocalCTestLookup.lean.inc)
admits all permutations of the four whole reading arguments per
predicate. The [proof with both private logs](../formal/lean/audit/NativeProof/LocalCDirectLookup.lean.inc)
takes the truth operand first, then the three diagnostic reads in any
order. It covers both length-operand orders and all six comparison
argument orders. Within this condition only equal positive lengths
require readable payloads. The ranges may alias. The [comparison helper](../formal/lean/audit/NativeProof/LocalCGuardLog.lean.inc)
retains the same signed result given a common library difference
function that distinguishes unequal bytes. The caller tests only zero.
The modeled output rules use successful stdio conventions, bounded
renders, distinct logical files and a stable clock.

**Lookup from entry memory.** The [combined theorem](../formal/lean/audit/NativeProof/LocalCDirectBlock.lean.inc)
covers the successful path from just before `lookup_begin` through
`lookup_end`. It takes the initial memory, a clock, a schedule, matching
public streams, a library difference function and object and capacity
conditions. It derives both executions with the same retained events,
the same final byte map and matching public streams. The original
public streams are unchanged. It proves `Inserts` and `Ready` for the
composed trees, and identifies the first equal key or the end of the
chain. It does not take an intermediate memory, a list of visited
indices, a log, or a successful evaluation as a premise.

The [two-way preservation proof](../formal/lean/audit/NativeProof/LocalCDirectExact.lean.inc)
shows that the original program tree is independent of the initial
memory, clock and observer difference function. For a fixed schedule
and library policy each tree is deterministic. Every completed original
evaluation has an observed evaluation with identical final bytes and
retained events. Every completed observed evaluation projects back to
the original, with matching public streams. This statement ranges over
the schedules admitted by the fragment.

The [source check](../formal/lean/audit/NativeProof/LocalCDirectSearchText.lean.inc)
fixes the caller text on both sides, the owner declarations and all
79 helper lines. The [hash](../formal/lean/audit/NativeProof/LocalCHashProjection.lean.inc)
projects a measured order to the original read order and gives a lift
for each original order in the model. It reads the query from memory.
The last slot determines the owner and the bucket. The
[initialization](../formal/lean/audit/NativeProof/LocalCHashBucket.lean.inc)
retains the bucket load and copies all 24 bytes into `before`.
The prefix through the successful metadata check has
`15 + 8 * key.f0.len` retained events, including the last false
hash guard. The original query and selected bucket must be live.
The chosen owner's length and capacity must agree with the bucket.

Each [search iteration](../formal/lean/audit/NativeProof/LocalCDirectScan.lean.inc)
loads the guard operands again. A true guard selects the entry at the
current index with a 48-byte stride. The [candidate caller](../formal/lean/audit/NativeProof/LocalCCandidateCaller.lean.inc)
permits all six orders of the two index reads and `before.ptr`.
The observer samples every candidate byte, including on a length
mismatch. Under the stated clock, address and I/O conditions,
[candidate readiness](../formal/lean/audit/NativeProof/LocalCCandidateControls.lean.inc)
is equivalent to accepted metadata and readable payload storage. The [record proof](../formal/lean/audit/NativeProof/LocalCCandidateUnique.lean.inc)
shows that equality of rendered candidate lines forces equality of
the row, tick, index, descriptor address, fields and payload bytes.
Query lines identify the metadata without encoding the query bytes.

The retained aggregate load and [store into k](../formal/lean/audit/NativeProof/LocalCAggregate.lean.inc)
supply the pointer and length to the [logged test](../formal/lean/audit/NativeProof/LocalCDirectDecision.lean.inc).
The two payloads may coincide. The comparison itself needs both
payloads only on the equal positive length path. The full block
requires the query bytes for hashing and valid descriptors and
payloads throughout the selected chain, including entries that a
break may skip. The [loop invariant](../formal/lean/audit/NativeProof/LocalCScanState.lean.inc)
reserves the two locals and derives all reached keys from the same
input objects. Only a miss performs the increment. The bound of eight
discharges the loop fuel. The [exit proof](../formal/lean/audit/NativeProof/LocalCBucketFinish.lean.inc)
accounts for the hit, growth and next-capacity assignments and the
final capacity read. Growth on an absent key in a full chain requires
capacity at most four. The instrumented path reads all six call
arguments and both owner fields again.

The proof models grouped operands of the owner comparisons and loop
guards. A schedule that reads `c`, then a local operand, then the
owner field is still open. Logged predicates use the truth-first order
above. The block assumes separate suitably placed locals, an initially
closed lookup stream, empty lookup contents on the first row, and
successful private opens, writes and close. File effects are logical.
Descriptor lifecycle, library error behavior and a general C parser
remain open.

The [closed example](../formal/lean/audit/NativeProof/LocalCDirectExample.lean.inc)
checks that these premises hold together on a two-entry chain.
Its second key aliases the query. Making only the first candidate
byte uninitialized rules out readiness for that candidate call.

**Constructing the first lookup.** The
[first-command theorem](../formal/lean/audit/NativeProof/LocalCDirectEnterFirst.lean.inc)
starts before `mk_fn21` on the System path with payload and arena
capture enabled. The [source equations](../formal/lean/audit/NativeProof/LocalCDirectInputText.lean.inc)
read the corresponding slices of both harnesses, both generated programs
and their payload and arena helpers. These equations pin the text.
The interpretation of each production as an evaluation tree is still
handwritten. The proof takes successful numeric conversions as values,
including byte lists of length at most eight. It assumes an entered row
of a batch of at most 35, a binary insert flag, a refusal index at most
two and no scanned value for a removal.

The [initial memory](../formal/lean/audit/NativeProof/LocalCPrepareInitial.lean.inc)
gives the static owners, registry and counters their initial zeros,
provides writable automatic storage and reserves two free eight-byte
ranges at logical addresses 8192 and 8200. The table can be uninitialized.
The [constructor](../formal/lean/audit/NativeProof/LocalCTableInit.lean.inc)
derives its 96 zero bytes in 13 retained operations for every permutation
of the four vector reads. The [input path](../formal/lean/audit/NativeProof/LocalCPrepareRead.lean.inc)
checks `inside`, takes the empty branch or executes a successful
`calloc` grant, registers the block, records an arena event, fills
`original`, copies the bytes and stores the ID and vector. The block and
event stores cover named fields. This projection chooses one order for
the event initializer and models nonescaping scalar temporaries by value.

The [two inputs](../formal/lean/audit/NativeProof/LocalCPreparePair.lean.inc)
leave the key intact across allocation of the value. Even on removal,
[record_inputs](../formal/lean/audit/NativeProof/LocalCRecord.lean.inc)
reads the value argument. The modeled registry search reloads `live`
and both size tests read the block. The two stderr submissions preserve
the public file relation and leave the private lookup file untouched.
[Admission](../formal/lean/audit/NativeProof/LocalCPrepareEntry.lean.inc)
derives the row, allocation tick and `inside` value from memory.
The transfer stream's closed state and the lookup stream protocol
are supplied separately. For each supported schedule and policy,
[composition](../formal/lean/audit/NativeProof/LocalCDirectEnter.lean.inc)
constructs both completed runs. Determinism gives both directions of
preservation for every completed evaluation, including all retained
events, equal final byte maps and matching public files after flushing.

**Populated buckets.** The [table invariant](../formal/lean/audit/NativeProof/LocalCEntryTable.lean.inc)
relates lengths and capacities in all four buckets to their owners.
It requires readable descriptors and bytes only for live keys.
The [preservation proof](../formal/lean/audit/NativeProof/LocalCEntryFrame.lean.inc)
places those residents beyond the input grants. A full bucket above
capacity four permits insertion only on a hit. The
[result](../formal/lean/audit/NativeProof/LocalCDirectEnterTable.lean.inc)
identifies the unique first match or end position in the table before
input construction. The [first append](../formal/lean/audit/NativeProof/LocalCEntryFirst.lean.inc)
establishes the invariant from zero headers by executing selected
table and owner writes. It assumes a successful branch, an allocated
destination, a resident payload and evaluated operands including the
value and owner bytes. The following query uses a fresh input registry
and first-row clock. This isolates the effects of those writes. A real
second row must carry forward the live allocation identities, events,
drops, streams and generated call effects.

**First System insertion.** The [handoff](../formal/lean/audit/NativeProof/LocalCDirectAppendHandoff.lean.inc)
identifies the memory after the same input operations by determinism,
then uses a [frame proof](../formal/lean/audit/NativeProof/LocalCExit.lean.inc)
for the lookup suffix. This preserves both descriptors, payloads and
IDs, the refusal index, the allocation counters and the empty table.
An extra visible, free 48-byte range at logical address 8208 is an
environmental premise on both branches. It fixes the address the System
allocator can return. The earlier [projected append](../formal/lean/audit/NativeProof/LocalCEntryFirst.lean.inc)
supplied a live destination and the operands.

The [first insert](../formal/lean/audit/NativeProof/LocalCDirectAppend.lean.inc)
derives the operands from both 24-byte argument reads in either order.
The [dispatch](../formal/lean/audit/NativeProof/LocalCDispatch.lean.inc)
hashes the key again, reaches the empty bucket and constructs the pair.
[Growth](../formal/lean/audit/NativeProof/LocalCAppendGrow.lean.inc)
reads the pointer and length and reads capacity five times. It derives
a null source, zero old extent and a single 48-byte request. The
[grant](../formal/lean/audit/NativeProof/LocalCGrant.lean.inc) checks
the request and refusal index, zeroes the new range and registers
the block and event. There is no old allocation to copy or release.
The [caller observers](../formal/lean/audit/NativeProof/LocalCAppendObserve.lean.inc)
include both table images, input samples 1 and 2, and guards 1 and 7
through 11. The clocks follow from the corresponding program states.
The final image reads the new descriptor and the three unchanged descriptors
after clearing `inside`, before the consistency checks.

For refusal indices zero and two, the checked projection reaches the
[reply](../formal/lean/audit/NativeProof/LocalCReply.lean.inc) and
[owner update](../formal/lean/audit/NativeProof/LocalCAppendOutcome.lean.inc).
The postcondition includes both payloads, all four header pairs, the
stored IDs and the new registry entry. The [registry proof](../formal/lean/audit/NativeProof/LocalCAppendRegistry.lean.inc)
relates the ID words to actual searches, enumerates the live IDs exactly
once after removing null sentinels and establishes lookup admission for
the retained query, which can alias the resident key. This is the state
before snapshot processing. For refusal index one, the
[refusal proof](../formal/lean/audit/NativeProof/LocalCDirectAppendRefused.lean.inc)
stops before the generated drop with `inside` still set. Only the
request word differs from the state after caller setup. The input blocks
are still live and the successful status check cannot complete.

The [source equations](../formal/lean/audit/NativeProof/LocalCDirectAppendText.lean.inc)
pin both C variants. The operational projection is handwritten. Its
success path specializes nonescaping temporaries and the error and
old-value tags by value. It fixes orders for growth, the integrated
reply and owner stores. It omits probes inside the generated functions.
The correspondence with arbitrary compiled C executions and the
transition from a successful first insertion to a second row remain open.

**Refusal cleanup.** The [extended proof](../formal/lean/audit/NativeProof/LocalCDirectCleanup.lean.inc)
uses the same initial conditions, including the spare range, with
the refusal index set to one. It constructs both completed runs
through the reply. The [registry proof](../formal/lean/audit/NativeProof/LocalCReadyBlock.lean.inc)
derives initialization of all 36 named bytes of each live `Block`.
The [parameter binding](../formal/lean/audit/NativeProof/LocalCCleanupBind.lean.inc)
materializes the by-value pair in the constructor's retired scratch
space at drop entry. Its contents agree with the original two
descriptors. This models a local binding and makes no assertion
about a physical stack address or a compiler-emitted copy.

The [drop observers](../formal/lean/audit/NativeProof/LocalCCleanupGates.lean.inc)
cover the reassigned pointer word with `ok` specialized to zero, sample
8, guards 4 through 6 and the [destructor calls](../formal/lean/audit/NativeProof/LocalCCleanupVector.lean.inc).
The measured path samples the pair, key and both vector descriptors,
reloads capacity for the limit log and records the address, extent and
alignment before freeing storage. The projection chooses the original
capacity read before the probe, and the pointer before the byte extent.
Both zero and nonzero capacities are covered.

Each [release](../formal/lean/audit/NativeProof/LocalCRelease.lean.inc)
executes two searches, extent and alignment checks, and both journal
updates before the [registry assignment and free](../formal/lean/audit/NativeProof/LocalCFree.lean.inc).
The first live slot is proved to match. A miss falls outside this
specialization. The prefix decrement returns the source index for
an overlap-safe copy of the named fields. Four tail padding bytes
are excluded. The [second slot proof](../formal/lean/audit/NativeProof/LocalCCleanupMove.lean.inc)
uses the copied bytes and preserves the distinct value allocation.
The [return](../formal/lean/audit/NativeProof/LocalCCleanupReturn.lean.inc)
short-circuits the inactive success payload. Guards 7 through 11,
the end image, three caller checks, [six public submissions](../formal/lean/audit/NativeProof/LocalCErrorReply.lean.inc)
and the final insert test leave all owners unchanged.

This is the first failed System insertion, before `snapshot`. The
[postcondition](../formal/lean/audit/NativeProof/LocalCCleanupOutcome.lean.inc)
does not require a readable pointer after release. It preserves the
earlier events and excludes further byte reads and releases of the
freed allocations in this state.

**First refusal through the next loop test.** The
[extended theorem](../formal/lean/audit/NativeProof/LocalCDirectSnapshot.lean.inc)
adds the zero initial representations of the two static counters
`field_count` and `descriptors`. The [concrete initial state](../formal/lean/audit/NativeProof/LocalCSnapshotInitial.lean.inc)
places them between the constructor scratch and event array at logical
offsets 4384 and 4392. Their [declarations](../formal/lean/audit/NativeProof/LocalCDirectSnapshotText.lean.inc)
are checked in both C trees. Those addresses belong to the model.
The [frame proof](../formal/lean/audit/NativeProof/LocalCReady.lean.inc)
carries their bytes through construction, input and lookup. Neither
drop writes them. The empty table makes every descriptor visit
unreachable, so `print_fields` tests zero once and stores zero.

The [stdout walk](../formal/lean/audit/NativeProof/LocalCSnapshot.lean.inc)
retains the four descriptor bindings, owner comparisons, capacity
reloads and final live test. The [drop report](../formal/lean/audit/NativeProof/LocalCReleaseIds.lean.inc)
checks the short circuit on `during_call` and binds each 16-byte
`Drop` before filtering in each of three passes. Only after all three
does the caller clear `ndrops`. Two further
[descriptor passes](../formal/lean/audit/NativeProof/LocalCRecordTail.lean.inc)
emit the empty buckets and storage IDs. The [event printer](../formal/lean/audit/NativeProof/LocalCArenaPrint.lean.inc)
models a by-value `ArenaEvent` binding as a one-byte tag read and a
24-byte read of the named words. The seven padding bytes are excluded.
The [journal](../formal/lean/audit/NativeProof/LocalCArenaJournal.lean.inc)
uses the allocation writes and the matching release records. These
are integer addresses in the logical layout. Actual process addresses
are compared separately in the live replay.

For both executions, the [logical streams](../formal/lean/audit/NativeProof/LocalCSnapshotStream.lean.inc)
append exactly the [derived public bytes](../formal/lean/audit/NativeProof/LocalCSnapshotRow.lean.inc)
to their initial contents. This includes the input and reply prefixes.
The [accounting proof](../formal/lean/audit/NativeProof/LocalCSnapshotCounts.lean.inc)
classifies every retained snapshot operation and excludes loads from
payload storage. The interpretation specializes to the empty first
refusal and stops on unsupported branches or exhausted loop bounds.

The [row transition](../formal/lean/audit/NativeProof/LocalCDirectRow.lean.inc)
recovers the saved count and evaluates both orders of the comparison
after `++row`. When a second command exists, successful scanner
conversions supply its two size words as on the first row. The caller
checks their bounds and clears the incoming IDs. The [carried state](../formal/lean/audit/NativeProof/LocalCRowState.lean.inc)
retains serial independently of the empty registry and cleared log
counts. For a one-command history the proof stops before testing EOF.

**Second registration after a refusal.** The
[extended result](../formal/lean/audit/NativeProof/LocalCDirectReuse.lean.inc)
uses the same initial state and first insertion refusal, with at least
two declared commands. The [vacancy argument](../formal/lean/audit/NativeProof/LocalCVacant.lean.inc)
separates the bytes occupied by the first two inputs from the rest of
the available storage. Cleanup frees the occupied bytes. The remaining
bytes stay free through registration, lookup and cleanup on the first
row. The report and guard preserve all 16 bytes. This permits a new
allocation to extend beyond the old payload, to start inside its former
extent or to reuse an address previously held by the other argument.

The model takes the successful conversions and each allocator choice
as inputs. An empty argument has null address and no grant. Each
nonempty range must fit in the logical interval `[8192,8208)`. The
[necessity proof](../formal/lean/audit/NativeProof/LocalCReuseOverlap.lean.inc)
extracts the actual key and value evaluations. A single occupied byte
blocks the second allocation. Conversely, with individually valid
placements, disjointness suffices to [construct both executions](../formal/lean/audit/NativeProof/LocalCDirectReuseIff.lean.inc)
through the second lookup. These conclusions concern completion in the
given operation semantics. They do not model the behavior of an invalid
C allocator that returns a pointer into a live allocation.

The [allocation trace](../formal/lean/audit/NativeProof/LocalCRegrantTrace.lean.inc)
keeps the load of `live`, allocation and clearing, the two counter
updates, block initialization and seven capture actions. The
[full input trace](../formal/lean/audit/NativeProof/LocalCDirectReuseTrace.lean.inc)
fixes the order of retained effects in both complete runs. For fixed
addresses, serial, insertion flag and inputs, the registration events
are [independent of prior storage contents](../formal/lean/audit/NativeProof/LocalCReuseCounts.lean.inc).
The [active slots](../formal/lean/audit/NativeProof/LocalCReuseSlots.lean.inc)
contain the actual pointer, size, fresh ID and comparison bytes, with
the remaining original bytes and claimed flag zero. The new allocation
events may overwrite old event entries. The earlier public report is
already in the streams. The [identity theorem](../formal/lean/audit/NativeProof/LocalCReuseIdentity.lean.inc)
excludes old IDs throughout the live prefix. Retired slots beyond
`live` need not be cleared. An address match compares integer values
across lifetimes and never requires reading the old object.

The [owner search](../formal/lean/audit/NativeProof/LocalCReuseRecordFind.lean.inc)
resolves both operands against current blocks. Removal bypasses the
value input and owner lookup, keeping the zero incoming value ID from
the row header. The [second lookup](../formal/lean/audit/NativeProof/LocalCDirectReuseLookup.lean.inc)
uses row two and the new grant count. It preserves the registry, table,
owners and the exact complement of the live input ranges. Both public
streams contain the first report, followed on stderr by the second
ownership prefix. This registration proof ends before the next call.

The [slab experiments](../formal/lean/audit/NativeProof/local_c_rows.sh)
use 384-byte slots. Disposable builds capture fields and payloads before
`record_inputs`. Separate builds run without this extra probe. System
runs count actual address matches without requiring any. Neither replay
identifies those concrete addresses with the logical layout. The
allocator implementations, earlier generated probes, other schedules
and the handwritten interpretation of C remain outside this proof.

**Second call after a refusal.** The
[combined proof](../formal/lean/audit/NativeProof/LocalCDirectSecond.lean.inc)
starts with the same constructor, first refusal and successful input
conversions. It derives [the caller state](../formal/lean/audit/NativeProof/LocalCSecondSetup.lean.inc)
from the reached second lookup. Resetting the request and grant and
setting `inside` preserve the registered objects, lookup result and
spare range. The [path](../formal/lean/audit/NativeProof/LocalCSecondChoice.lean.inc)
is specialized to the command. Execution justifies the flag and
request reads on that path. Both orders of the by-value insert
arguments or the removal check arguments are supported. Either order
of the two status loads can be chosen independently. The theorem
constructs paired executions and fixes the appended stdout and stderr
bytes through the endpoint of each path, including the earlier row.

On success, [the new bucket](../formal/lean/audit/NativeProof/LocalCSecondGrantPush.lean.inc)
occupies the separate spare interval `[8208,8256)`. With `s` first-row
grants and `n` nonempty second inputs, its live slot is `n` and its ID
is `s+n+1`. The [owner proof](../formal/lean/audit/NativeProof/LocalCSecondCommitOwnership.lean.inc)
matches the two stored descriptors to the actual input bytes and the
owner IDs to the current registry. The [populated state](../formal/lean/audit/NativeProof/LocalCSecondPostTable.lean.inc)
admits the original key for lookup at the selected bucket. Execution
ends after commit with the public reply prefix through `previous`.
The next lookup and the populated snapshot remain open.

On a repeated refusal the [pair destructor](../formal/lean/audit/NativeProof/LocalCSecondPair.lean.inc)
uses the current IDs, including the value moved into slot zero by the
first release. A [missed removal](../formal/lean/audit/NativeProof/LocalCSecondRemove.lean.inc)
borrows the query, hashes its bytes, finds an empty bucket and returns
an absent result. The [caller check](../formal/lean/audit/NativeProof/LocalCSecondRemoveQuery.lean.inc)
precedes disposal of the query. Both paths finish the empty stdout
snapshot. The stderr record ends at the reply status before the
post-snapshot owner and arena reports.

For [every evaluation](../formal/lean/audit/NativeProof/LocalCDirectSecondEvery.lean.inc)
of either program, the [journal proof](../formal/lean/audit/NativeProof/LocalCSecondInventory.lean.inc)
accounts for each current grant. With `g` new grants and `d` releases,
the serial is `s+g`, live count is `g-d` and event count is `g+d`.
Live IDs are exactly those above `s` through `s+g-d`. Here either all
grants survive or all are released. In the latter case each release
matches its grant in address, length and ID, with the correct inside
flag. Every payload byte is freed and attempting to release the same
range again fails. The argument uses the counted prefixes of the
journals. Retired slots and stale records beyond those prefixes may
remain in memory.

The [C source checks](../formal/lean/audit/NativeProof/LocalCSecondRemoveText.lean.inc)
include the generated removal body and the query validation helpers.
The handwritten semantics still omit some generated probes, including
the internal search log. The [live check](../formal/lean/audit/NativeProof/local_c_second_live.sh)
compares the concrete streams, stdio order and destruction records.
It takes addresses from the run and checks their ranges and selected
separations. A bucket reused a retired input address in 16 cases per
ordinary System build and per slab build, and in no System sanitizer
case. That address choice, the complete populated snapshot, EOF and
final destruction lie outside the combined proof.

**Open conditions.** The proofs assume defined subobject lifetimes,
valid pointer representations and provenance, alignment, active union
members, valid `restrict` use, initialized demanded bytes and stable
ordinary storage. Remaining clock and allocator choices, private scratch and
stream isolation, descriptor identity, space for the journal and
successful underlying I/O are environmental inputs. The fixtures
assume callers cannot observe changes to resource availability,
buffering or `errno`. General C interleavings, composition across all
statements, allocation and release implementations, the remaining
literal edits, compiler preservation and arbitrary histories remain open.
See the [reproduction and coverage](native-proof-tasks.md#executing-the-second-call-after-refusal-on-december-20).

### Store reads and allocation failures

The [composition](../formal/lean/audit/NativeProof/ReadReserve.lean.inc)
consumes allocator answers only on actual requests, including when
length zero needs no storage or an excessive length fails immediately.
The [middle read](../formal/lean/audit/NativeProof/ReadDisplay.lean.inc)
connects a refused key allocation to the caller's exact stopping point.
The [stateful run](../formal/lean/audit/NativeProof/DemoTable.lean.inc)
uses this demo's fixed byte strings, bounded history and one-based
failure schedule. It plans the requests of a successful write and stops
at the first refusal. The caller exits on failure, so the check observes
no later use of the failed state. It assumes the modeled copy, box and
history operations and the store's 48-byte entries and 72-byte nodes.
The allocation sequence is compared separately on the linked executable.

The [history model](../formal/lean/audit/NativeProof/HistoryRun.lean.inc)
uses the [table invariant](../formal/lean/audit/NativeProof/HistoryTable.lean.inc)
and strictly decreasing unsigned depth labels. A pre-existing stack may
have gaps. Keys consist of bytes with length below 2⁶⁴. The model takes
slice contents as given. Valid storage and UTF-8 for string arguments
remain caller obligations. A write attempt may deny any one-based
allocation request. A zero index grants all requests. Length checks can
still fail, as can a push past the maximum depth. The
[exact failure theorem](../formal/lean/audit/NativeProof/HistoryFailure.lean.inc)
uses a 2⁶² byte limit per vector and a 48-byte entry stride. Pure table
lookups may occur earlier or more often in the model. They are total
under the invariant. The result concerns returned states, replies and
allocator requests. It does not establish the order of all instructions.

The [sequence theorem](../formal/lean/audit/NativeProof/HistorySequences.lean.inc)
allows arbitrary continuations after errors. The stronger
[undo result](../formal/lean/audit/NativeProof/HistoryCapacity.lean.inc)
uses an additional invariant established from the empty store. Every
saved view fits the current capacities and its copied data fits the
vector limit. This rules out bucket growth on undo. The
[read composition](../formal/lean/audit/NativeProof/HistoryReads.lean.inc)
uses the same invariant to derive the length bounds on every stored
value. Reads use independent allocator answers for each invocation
and take the store by shared reference.

The [undo interpreter](../formal/lean/audit/NativeProof/UndoCore.lean.inc)
consumes a [projection](../formal/lean/audit/NativeProof/table_projection/src/operations.mkt)
of the checked Core body. A nonempty history yields one restore call.
The continuation reinstalls the returned map for any reply. An error
relinks the original head. Success takes the tail before releasing
the head. The proof distinguishes the caller's map from the temporary
empty map even when the two have equal contents.

The [restore interpreter](../formal/lean/audit/NativeProof/RestoreCore.lean.inc)
exposes each actual call to clone, copy, insert or remove. The
[execution proof](../formal/lean/audit/NativeProof/RestoreExecution.lean.inc)
supplies the answers from the byte and table models. For every failure
index it derives the result previously specified by `prepare`, including
the ordered requests and the table on error. The previous table value
in this result is auxiliary. Only the success or error status returns
to the caller along with the updated map.

For byte strings of representable length, the
[clone theorem](../formal/lean/audit/NativeProof/RestoreClone.lean.inc)
uses the modeled reserve and native byte extension. The
[saved-value loop](../formal/lean/audit/NativeProof/RestoreCopy.lean.inc)
issues each request from the current capacity, appends each successful
byte and returns no vector on failure. Disposal here means absence from
the returned state. The proof relies on the projections of validated
Core, borrowing and move semantics, and the modeled reserve and copy
operations. The [constructor proof](../formal/lean/audit/NativeProof/FreshCore.lean.inc)
checks how the four new vectors become buckets and how the table and
empty history become a store. A symbolic input for each vector makes a
permutation observable. The empty-vector primitive itself is modeled.

The [write interpreter](../formal/lean/audit/NativeProof/EditCore.lean.inc)
checks a [typed projection](../formal/lean/audit/NativeProof/table_projection/src/operations.mkt)
of put and delete. Its local slots track moves, copies, drops, map
replacement and pending boxes. The control theorem quantifies over all
callee replies. The [composition](../formal/lean/audit/NativeProof/EditExecution.lean.inc)
uses the projected depth test, key conversion, byte copies, saved-value
lookup, a 72-byte box request and the table model. The
[library proof](../formal/lean/audit/NativeProof/EditLibrary.lean.inc)
shows that substituting the projected key and lookup calls preserves
each continuation under the stated table and key conditions. The
arbitrary fallback for a missing bucket entry cannot affect the answer.
Lengths that cannot fit in a machine word are rejected in the clone model.

A successful write records a link event. The interpreter discharges
that event by [executing the projected link helper](../formal/lean/audit/NativeProof/EditHelpers.lean.inc)
with an empty pending tail. This checks the final chain and ledger.
It does not establish the timing of local drops relative to the helper.
Failure after a box grant but before insertion commits restores the
input state and releases the temporary box. Its identity remains in
the release log. Earlier failures consume no box identity.

The [callee composition](../formal/lean/audit/NativeProof/StoreCalls.lean.inc)
instantiates the same continuations with the projected table methods
and three byte procedures.
The [String projection](../formal/lean/audit/NativeProof/CloneCore.lean.inc)
borrows the input slice or the storage field of an existing key.
It models the reserve, extension, denial branch and cleanup. The
[indexed loop](../formal/lean/audit/NativeProof/ByteLoop.lean.inc)
checks the old index used to load each byte, the word-sized increment
and the push that may stop the loop. It copies the put input and the
previous value during restore. The lookup of the previous value during
put still uses the projected lookup expression with a bulk reservation.

In [the combined theorem](../formal/lean/audit/NativeProof/StoreReplay.lean.inc),
the key condition bounds each element between 0 and 255 and the
length below 2⁶⁴. Payloads are lists of integers with representable
input lengths. The copy proof preserves those elements. It does not
establish UTF-8 validity, physical slice provenance or memory safety.
A stored value's stronger length bound follows from the capacity
invariant. The empty store establishes this invariant and every
operation preserves it. Starting the combined proof at an arbitrary
store requires the invariant as an additional premise. The
translation of validated Core into these instructions remains trusted,
including nominal type identities and the erasure of ghost statements.

The [node ledger](../formal/lean/audit/NativeProof/HistoryOwnership.lean.inc)
assigns a fresh identity to each granted history box. It models linking,
discarding and popping explicitly. It accounts for those identities
without proving physical freshness, pointer validity or the absence of
leaks in every generated program.

For [arbitrary legal histories](../formal/lean/audit/NativeProof/ProjectedHistory.lean.inc)
from a good state with a balanced ledger, removing errors preserves
the final state, successful replies and successful request sequences.
A successful call could have a positive failure index beyond its final
request. [Resetting such indices to zero](../formal/lean/audit/NativeProof/HistoryGranted.lean.inc)
leaves even the retained ledger unchanged. The
[renaming proof](../formal/lean/audit/NativeProof/HistoryRenaming.lean.inc)
compares that ledger with the original. A single strictly increasing
map fixes the initial identities, preserves the tagged live stack
and recovers the order of releases after filtering discarded boxes.
The discard list is computed from the operations and their results.

The [83-call replay](../formal/lean/audit/NativeProof/HistoryReplay.lean.inc)
uses all three projected public bodies. A [second process](../formal/lean/audit/NativeProof/CleanReplay.lean.inc)
performs the same 23 operations with no injected failures. Lean checks
the interpreter snapshots and allocation events from instrumented C,
including the ordered request sizes for every call. The
[comparison](../formal/lean/audit/NativeProof/HistoryAgreement.lean.inc)
checks the six discarded identities and derives the mapping for the
other eleven from both executions. For this input all key and value
lengths are at most 32, entry requests are multiples of 48 and only a
box can request 72 bytes. The C harness requires every live allocation
to be reachable exactly once after each call. The observer, instrumentation
and projection of Core operations remain trusted.

For the particular linked store image, the
[destructor theorem](../formal/native/kvstore/DropImage.lean.inc)
connects decoded instructions to a [live allocation model](../formal/native/kvstore/DropMemory.lean.inc).
For any finite disjoint chain with the specified field layout and
sufficient private stack space, it proves the exact loads and releases
of the node and box helpers. The node helper can borrow a root
on the caller's stack. The box helper releases a heap root. The
[successful undo path](../formal/native/kvstore/DropDetach.lean.inc)
separates the old head from its live tail and saves the tail address
in the caller's frame. These proofs assume the supplied allocations are
live, the released blocks are suitable arguments to `free` and the
destination slot is writable. They rely on normally returning external
calls and the calling convention described in the
[machine inventory](arm64-qualification-inventory.md#releasing-undo-histories).
They do not derive a physical heap from the abstract ledger or establish
that an arbitrary caller has enough stack for the recursive descent.

These results add no assumptions to the emitted propositions. The
[linked execution check](arm64-qualification-inventory.md#store-demo)
has a separate, finite scope.

The 196 collection obligations in this run include all 95 for the map
view, constructor, lookup, insertion and removal. In particular, the
[insertion proof](../formal/lean/audit/NativeProof/StoreMapInsert.lean.inc)
uses the failed reservation summary to recover equality for **all four**
buckets. The guarantee for buckets other than the selected one would
leave one equality unproved.

The [collection audit](../formal/lean/audit/NativeProof/linked_library_coverage.sh)
with `--prove-helpers` checks a further 218 obligations under both
`makoto_collections` and `kvstore`. They cover six logical definitions
and eight private functions. For example, the [append proofs](../formal/lean/audit/NativeProof/CollectionAppend.lean.inc)
check the capacity before a push and the elements of each bucket on the
failed path. Capacity itself may change. The [search proofs](../formal/lean/audit/NativeProof/CollectionSearch.lean.inc)
follow the loop invariants to the matching index or the end of the chain.

With `--prove-lemmas` the same driver checks [997 more obligations](../formal/lean/audit/NativeProof/collection_audit/src/main.mkt)
under both sets of declarations. The per-package pins cover the ordered
IDs, classes and goal digests. The two packages must agree on each class
and raw proposition. The 997 include 45 lemma conclusions and every
intermediate check of the six table lemmas. Their ten previously proved
conclusions stay in the store audit. The [access proof](../formal/lean/audit/NativeProof/CollectionTableRange.lean.inc)
is instantiated at 272 separate theorem types, each with the original
branch premises and an individual check of its axioms.

The [counterexamples](../formal/lean/audit/NativeProof/CollectionCounterexamples.lean.inc)
show why the table invariant matters. The key `A` hashes to bucket 1.
Placing it in bucket 3 leaves bucket 1 empty while the full map still
contains the key. Two entries for `C` in its correct bucket give the
first matching entry and the final map different values. Removing that
entry leaves the key present. These examples use the emitted definitions
and contribute no obligation IDs.

With `--prove-all`, Lean and `leanchecker` check all **2,031 linked
obligations**. They also check **1,617** obligations under the standalone
collection declarations, including the 196 map operations, laws and
examples and 206 imported strings, and **206** in standalone text.
The driver rejects overlaps between proof families and an incomplete
union. Identical propositions at different use sites still require
separate IDs. The [task list](native-proof-tasks.md#lookup-and-undo-in-the-linked-store)
records the breakdown and reproduction commands.

Each theorem is an implication from Ukehi's emitted premises. The audit
still relies on the translation from source to these premises and the
meaning of primitive operations. It does not prove the native checker
sound in general or establish that [generated ARM64 code](arm64-qualification-inventory.md)
implements the vector operations.

## Owned strings

The [string audit](../formal/lean/audit/NativeProof/text_contracts.sh)
extracts all 206 obligations from validated Core. It pins the standalone
declarations and the complete ordered inventory of IDs, classes and
goal digests. It recomputes each rules-2 identity and uses the emitted
statement as the Lean theorem type. With `--kvstore` it checks the store
declaration digest, compares classes and raw statements by ID and
repeats the proofs under the linked definitions. The two packages have
different declaration digests, so each goal identity is checked in its
own package.

The [definition proofs](../formal/lean/audit/NativeProof/TextDefinitions.lean.inc)
check each guarded scalar read and all four recursive scanner steps.
The [width proofs](../formal/lean/audit/NativeProof/TextWidths.lean.inc)
use only the bytes of the scalar being copied. Four counterexamples
show why equality of the final byte matters at every width. The
[transfer proof](../formal/lean/audit/NativeProof/TextTransfer.lean.inc)
checks the recursive call conditions and decreases. Its final conclusion
follows directly by induction on the remaining valid suffix, without
using the branch conclusions provided to the emitted lemma.

[The proofs](../formal/lean/audit/NativeProof/TextContracts.lean.inc)
reconstruct the copied bytes from the vector summaries even when the
new assertions are available. For append, copying a complete scalar
preserves its width because all continuation bytes lie inside the
original range. Induction over the left input then joins two valid
scans. On allocation failure the reservation preserves the old bytes.
The controls cover truncated and overlong encodings, surrogate code
points, the Unicode upper limit and a dropped or duplicated embedded
zero. These results assume the emitted vector summaries and
UTF-8 premises. The independent success proofs discard the new append
lemma hypothesis before proving concatenation. The [native release
check](native-proof-tasks.md#owned-strings) separately replays the
source lemmas and the call that uses them.

### Store result, lookup and path rules

The [structural proof](../formal/lean/audit/NativeProof/StructuralWf.lean)
uses the range predicates of the logical carriers. It proves preservation
of finite support and well-formed entries, default-sensitive sequence
reads, and the two cases of a guarded recursive result. At a recursive
call outside its domain, the result is the empty map. Inside the domain,
the parameter predicates and a smaller rank justify induction. Checking
the raw return expression is a separate step. The results include lookup
after insertion and removal at equal and unequal keys and the relation
between membership and lookup. The two list literal results prove that
evaluating symbolic elements preserves the list length and commutes with
selection at an in-bounds index. They justify reading the four separately
constructed bucket vectors. The map results explain why a failed comparison in
`find` lets the loop extend its prefix by one entry.

These proofs assume faithful translation of arguments, fields and guards.
The [range traversal](../toolchain/obligations/ob_range.mkt)
and its scoped comparison of the regenerated predicates with the
obligation remain trusted. A well-formed map may place a key in the
wrong bucket or represent the wrong view. Those properties still
require their own proofs.

The [path checker](../toolchain/nativeproof/np_record_paths.mkt)
must extract only simultaneous facts, preserve binding under substitution,
justify the equality or inequality of the exact keys in a lookup and
cover every alternative of a split. The
[closed evaluator](../toolchain/nativeproof/np_store.mkt)
must use the emitted declaration, including the off-domain return and
the actual recursive child predicate. Its finite quantifiers depend on
recognizing the exact guard and enumerating all matching values. Both
interpretations, their resource checks and their connection to original
goals remain in the trusted translation of `toolchain/nativeproof`. The embedded arithmetic
checker checks the prepared proposition. The independent evidence readers
check certificate syntax and profile selection, without validating these
source implications.

## Service receipt and carrier checks on 2026-12-12

On this date the former Rust reader and the
[Lean reader](../formal/lean/audit/NativeProof/evidence_read.sh)
agreed on 134 wire controls and accepted 628 certificates from four local
releases. The script now compares the
[Makoto decoder](../toolchain/nativeproof/np_cert.mkt) with the Lean reader.
They agreed on 1,405 controls. These four releases have not been read again. The table counts obligations. The last two columns distinguish
ordinary preparation from adjacent slice preparation. Both require the
`prepared` flag. Build identifiers are prefixes of the toolchain digest.

| Package | Profile | Build | Original | Prepared | Contiguous |
| --- | --- | --- | ---: | ---: | ---: |
| ledger | /3 | `1c00b529d330` | 77 | 0 | 0 |
| settlement | /4 | `1c00b529d330` | 2 | 4 | 0 |
| fees | /4 | `c47c8ceba21a` | 146 | 5 | 0 |
| split | /4 | `c47c8ceba21a` | 374 | 17 | 3 |

The reader checks each evidence address and binds the certificate to the
profile, base, obligation ID and goal digest recorded in the Ofuda. It
rejects duplicate obligations and passes a snapshot of the same bytes to
both decoders. Twenty changed bindings failed. The independent Lean writer
matched 61 encodings that the former Rust reader had checked. The identity audit checked both versions
of the UTF-8 goal frame and the ordered base, rejecting seven original and
28 rules-2 mutations.

The [rules-2 receipt theorem](../formal/lean/audit/NativeProof/ServiceReceipt.lean)
starts with the ordered source statements, a hash function and verifier
operations. It binds successful replay to the original statement at the
selected position, including when the verifier prepares a different goal.
The reader alone cannot establish that the supplied Ofuda came from the
claimed source or that any witness proves its goal. Rebuild the source
inventory and run the matching `kamotsu verify` to test those claims.

The [service declaration fixture](../formal/lean/audit/NativeProof/CarrierServiceFixture.lean.inc)
adds six out-of-range reads to the nine rules-1 cases. It checks vector
elements and capacity, erased Box and Shared fields, unit-valued
synchronization fields, tuple positions, enum payload projections and
the finite default of a record with an optional boxed link.
The fixture imports `Makoto.V2` for the service declarations. The ground
evaluator can stop at equality of two vector literals. In that case the
observer compares the entire reduced expression to the expected equality,
and Lean checks the original read against the emitted default. These
examples exercise concrete generated declarations. The general connection
between the type table of the [obligation generator](../toolchain/obligations/ob_datatypes.mkt)
and the Lean model remains open.

The [recursive field theorem](../formal/lean/audit/NativeProof/RecursiveField.lean)
assumes a well-founded child relation and the equation for the generated
predicate. Under these hypotheses the predicate checks every reachable
node's ordinary fields and every present child's refinement. The root
refinement is a separate condition. The proof includes counterexamples
to checking only the head or dropping the child's refinement. Lean checks
both equations for the emitted service fixture directly. The general
argument still assumes that Ukehi selects the right field and supplies
these equations and predicates for the original Core type.

The standalone [rules-2 helpers](../formal/lean/Makoto/V2.lean) leave the
profile-3 prelude and its imports unchanged. The [helper proofs](../formal/lean/audit/NativeProof/ServicePrelude.lean)
show that updates outside a list leave it unchanged, finite sets admit
duplicate-free listings and every such listing gives the same length.
They also establish lookup, domain and length after map insertion or
removal. Cardinality uses classical choice and the length laws assume a
finite domain. Ukehi now renders maps as functions returning an option and sets as
Boolean-valued functions. Their implicit domain requires finite support
and well-formed keys, values or members. The [domain model](../formal/lean/audit/NativeProof/WellFormedDomain.lean)
compares these conditions with the source rules. The native
[collection preparation](../toolchain/nativeproof/np_collections.mkt)
only computes bounded literal supports. The [support proof](../formal/lean/audit/NativeProof/FiniteCollections.lean)
shows that removing a key before appending its new value preserves
unique keys and exact lookup. It proves the cardinality, domain,
extensional equality and guarded universal checks for those listings.
It also rules out keeping an overwritten value and ignoring the only
element of a singleton. The module's recognition of literal equality, the
construction of each listing and capture-free substitution into a
guarded body still need to agree with the model.

The [guarded-data lemmas](../formal/lean/audit/NativeProof/GuardedData.lean)
establish exhaustive Boolean splitting and substitution under a proved
guard. They require correct recognition of that guard and the matching
equation. The alias walk and the constructor observations of the
[production selector](../toolchain/nativeproof/np_guarded_data.mkt) and the correspondence
of the regenerated claim to the source program remain trusted.

The [constructor equality lemmas](../formal/lean/audit/NativeProof/ConstructorEquality.lean)
prove reconstruction given a matching tag and all active field equalities.
They include a two-field constructor, a nullary variant and the successful
case of a result. Counterexamples cover missing observations. The
[translator](../toolchain/nativeproof/np_constructor.mkt)
still identifies the source equality and matches the checked carrier,
constructor, arity, scope and ordered projectors. The witnesses contain no
projector choices. The checker replays the resulting conjunction.

The [sequence transport theorem](../formal/lean/audit/NativeProof/RecordSequences.lean)
connects the integer and record versions of a typed structural fragment.
It covers length, subrange, update and read under every observation that
takes the default record to zero. Equality under all such observations
implies equality of the records or lists. A single observation is
insufficient. The [production recognizer](../toolchain/nativeproof/np_sequences.mkt)
still matches the generated operators, keeps element and index sorts
separate, preserves outer variable identities and retains only scalar
premises. The producer can propose a matching instance of a universally
quantified record equality. The existing `Specialize` rule retains its
entire guard when replaying that step.

The [record case lemmas](../formal/lean/audit/NativeProof/RecordCases.lean)
justify introducing a separate integer witness for each universal guard,
substitution under the current facts, covering a bounded range or a
successor interval and observing a field of an appended record. The
[production traversal](../toolchain/nativeproof/np_record_cases.mkt)
still supplies those facts, types and case lists. In particular, it must
keep witnesses fresh, isolate sibling contexts and recognize precisely
the declared field, tag and sequence operation. The residual arithmetic
check on `True` cannot detect a mistake in that traversal. The
[router regressions](../toolchain/nativeproof/cases/prepared.cases) state
the accepted and the refused goals of each preparation.

To repeat the focused checks, use the pinned Lean 4.30.0 with the audit
modules built. `KAMOTSU` names the package compiler and `MAKOTO_SEED` the
compiler of the production observers. Set each shell variable to its Ofuda file,
keeping the matching evidence directory beside it. Run from the repository
root.

```sh
audit=formal/lean/audit/NativeProof
bash "$audit/evidence_decoder.sh"
bash "$audit/evidence_decoder.sh" --wire
bash "$audit/evidence_wire.sh" --controls
bash "$audit/evidence_read.sh" --ofuda "$LEDGER" --ofuda "$SETTLEMENT" \
    --ofuda "$FEES" --ofuda "$SPLIT"
(cd formal/lean && lake env bash audit/NativeProof/receipt_identity.sh --controls)
bash "$audit/lowering.sh" carrier_defaults --mutations --declarations
bash "$audit/lowering.sh" well_formed_types --mutations
```

## Machine-checked results

- `limb_implication_sound` proves that a proposition built from affine integer inequalities, constants, negation, conjunction, disjunction and equivalence holds under its premises if every reference counterexample branch has an accepted witness. The proof quantifies over all integer assignments of the supplied width and arbitrary nonnegative weights. Separate lemmas check floor division of the constant by a positive common factor and the opposite-row contradiction used for early branch termination. The theorem includes constant-only formulas, both signs of each inequality, exact sign/word transport and the omission of zero-weight rows. [Source formula semantics](../formal/lean/audit/NativeProof/Logic.lean) · [Weighted arithmetic](../formal/lean/audit/NativeProof/Weights.lean) · [Limb-level implication theorem](../formal/lean/audit/NativeProof/Kernel.lean)
- `limbCheck_sound` proves that acceptance by the executable seven-limb reference checker excludes every satisfying integer assignment. The proof follows the short- and wide-product branches, unsigned word decomposition, addition at an offset with rejected carry out, digit-product place values, signed accumulation, most-significant-first comparison and equality of variable columns. Separate bounds cover every short accumulator and the full seven-digit register for 65,536 maximum-magnitude products. Additional lemmas connect the 32-bit mask and shift to unsigned 64-bit operations. [Limb operations](../formal/lean/audit/NativeProof/Limbs.lean) · [Column and matrix checker](../formal/lean/audit/NativeProof/Kernel.lean)
- `propagation_preserves` checks every combination of known and unknown port values for the four local Boolean operations used by the worklist. A valuation consistent with a gate survives at least one proposed continuation, including an unresolved binary split. [Gate rules](../formal/lean/audit/NativeProof/Gates.lean)
- The gate audit appends [observers](../formal/lean/audit/NativeProof/production/gates.mkt.in) to a copy of the production module [`np_expand`](../toolchain/nativeproof/np_expand.mkt) and runs the gate visit in each of its 810 local states. They are the combinations of six gate kinds, five identifier alias patterns and 27 optional Boolean assignments. The Lean theorem `Worklist.run_sound` lifts the resulting transfer table to any identifier type with decidable equality, every initial assignment and every finite schedule. A model of the visited gates survives each step. The same audit splits a case on each of the six gate kinds and records the copy and both signed assignments of the branch fork. `Worklist.leaves_cover` proves that every model reaches an agreeing leaf of any finite tree of such visits and forks, including a tree stopped at an arbitrary prefix. Three changed copies of the module lose explicit satisfying models. The module runs with its own store and queue, so nothing has to relate those of a separate harness to production. The proof relies on the appended observers, the compiler seed, the C compiler and the reviewed text of the scheduling loop. The production scheduler’s construction of this tree, gate creation, arithmetic row recording and terminal traversal have further correspondence obligations. [Universal worklist theorem](../formal/lean/audit/NativeProof/Worklist.lean) · [Branch coverage](../formal/lean/audit/NativeProof/WorklistFork.lean) · [Source reader](../formal/lean/audit/NativeProof/runner/src/worklist.mkt) · [Observed module](../formal/lean/audit/NativeProof/runner/worklist.sh)
- The polynomial theorems prove the value of multiplying two sparse polynomials, sorting variable identifiers in monomials, merging like terms, and adjoining products of nonnegative premises or observed squares. A checked limb contradiction over independent monomial columns applies to every source assignment when each column takes its monomial's value. The interval theorem covers multiplication of an integer stride by an upper bound, including the zero-stride case. [Polynomial lemmas](../formal/lean/audit/NativeProof/Polynomial.lean)
- The sequence lemmas use the actual pinned `Makoto.Seq` definitions. They prove drop-last length including the empty case, lookup including the zero default, commutation with an update at any index, and the condition under which an update leaves a sequence unchanged. The slice-fold theorem proves that a position-independent recurrence produces the same result on two byte-for-byte equal slices at arbitrary valid offsets. It assumes the checked base and step equations on both input domains. The rank lemmas prove strict decrease on the actual integer-to-natural rank for a shrinking interval, division of a positive integer by at least two and the prefix of a nonempty sequence. [Prelude and rank proofs](../formal/lean/audit/NativeProof/Prelude.lean)

The modules produce ordinary Lean proof terms. An axiom check rejects `sorryAx`, native-evaluation assertions and custom axioms. The permitted foundations are Lean's standard `propext`, `Classical.choice` and `Quot.sound`. Each compiled module also passes a separate `leanchecker` invocation. [Axiom audit](../formal/lean/audit/NativeProof/Axioms.lean)

The derivation-tree theorem covers right introductions, positive existential and disjunctive premises, both truth values of a condition and exhaustive option and finite-datatype cases. Its arithmetic leaves use the proved limb checker. Separate theorems cover rounded integer cuts and uniqueness of both the terminal offset and the value of a canonical radix prefix. The production radix selector matches canonical recursive equations for powers, marked digits, digit counts and shortest encodings, including the guarded final store or aligned bitwise OR. The correspondence of these [recognizers](../toolchain/nativeproof/np_radix.mkt), their domain guards and the selected traversal with the mathematical rules remains open. [Derivation proofs](../formal/lean/audit/NativeProof/Derivation.lean)

The recursive guard audit extracts every signed comparison from [Ukehi’s matcher](../toolchain/obligations/ob_schemas.mkt), checks its negation, conjunction and scope rules, and derives its lower-bound action table from the scan in the same module. For arbitrary integer valuations, `assume_sound` proves every accumulated guard fact, `scan_sound` proves the lower bound after any number of facts, and `strict_move` proves strict endpoint movement after a successful bounded walk. The measure proof covers scalar subtraction, positive division, either moving interval endpoint and a nonempty prefix shortened by any positive sum, including truncation at zero. The call checker theorem composes the lower-bound scan and both endpoint traversals with the rank proof for arbitrary interpreted tables. The interning theorem establishes that equal operators with the same ordered child keys reuse a valid value and that separate opaque results receive distinct keys. The branch-walk theorem transfers strict decrease to every reachable call, including calls in the guard itself and the right-hand side of a let. Four altered decisions of the module each fail their corresponding Lean proof. They reverse a strict inequality, overstate a lower bound, permit division at zero and apply the positive guard to the false arm. Its application to a full declaration still needs a general interpretation of the interned symbol keys. The original-Core traversal is qualified separately below. [Source extraction](../formal/lean/audit/NativeProof/lowering/recursive_descent.json) · [Guard and rank proofs](../formal/lean/audit/NativeProof/Descent.lean) · [Bounds](../formal/lean/audit/NativeProof/DescentBounds.lean) · [Endpoint traversal](../formal/lean/audit/NativeProof/DescentMove.lean) · [Complete call decision](../formal/lean/audit/NativeProof/DescentCall.lean) · [Symbol interning](../formal/lean/audit/NativeProof/DescentSymbols.lean) · [Scoped walk](../formal/lean/audit/NativeProof/DescentWalk.lean)

The countdown source-projection proof compares the emitted observation tree with an independent visitation of the original Core body and every precondition. It preserves each occurrence’s qualified callee, ordered arguments, conditional scope, strict let right-hand side and body, and scoped variable references. Quantifiers project their range expressions in order before the body. Each binder enters scope after its own bounds. A successful projected requirements check excludes self calls in the original requirement observations. The rank corollary transfers the existing decrease result to these original paths under the guard and argument interpretations supplied per occurrence. The proof abstracts arithmetic operand payloads and global resource checks that can only reject inputs. Relating arbitrary interned keys to the types and values of the original and canonically emitted terms still requires further work. [Whole original-input proof](../formal/lean/audit/NativeProof/CountdownProjection.lean) · [Source extraction](../formal/lean/audit/NativeProof/lowering/countdown_projection.json)

The compiled observer exercises all 51 Core specification constructors on the actual Ukehi projection with same-named functions from different modules. Under rules 2, the countdown traversal retains every operand of all ten map and set operations, including calls nested inside a key or value. The collection operation supplies no arithmetic facts. Tags, capacity queries, pattern matches and variant payloads remain outside this source projection. The rules-1 frontend still rejects 0.2 terms. Ten changed copies of [`ob_schemas`](../toolchain/obligations/ob_schemas.mkt) independently discard a strict let’s value, a quantifier upper bound or body, call arguments or one of the six collection operand positions. Each gives a different result in the same program. Twenty-four extraction controls also check constructor coverage, wrapper children, binder scope, module identity, the precondition scan and dispatch to the source walk. [Production walk observer](../formal/lean/audit/NativeProof/production/countdown_rules.mkt.in)

For scalar, interval and sequence-length measures the selector checks the formal position and carrier. The emitted single rank agrees with the source value plus one converted to a natural number for any assignment, including negative integers. The source must have exactly one integer measure, and an interval must use distinct positions. Nine source controls exercise both requirements, the integer type guard, position lookup, endpoint order, carrier conjunction, rank offset and rank comparison. [Measure theorem](../formal/lean/audit/NativeProof/CountdownMeasure.lean) · [Source extraction](../formal/lean/audit/NativeProof/lowering/countdown_measure.json)

The emitted-term walker preserves the exact tree of recursively checked occurrences, their guard placement, and the count accepted by the final nonempty agreement check. The proof covers calls in let values, conditional tests, application heads and arguments, match arms and aggregate fields. For any interpretation of its symbol table satisfying the operator equations, each reachable checked call decreases. Seven changed copies of the walker in `ob_schemas` each give a different result, and the extractor refuses 17 further changes of its text. Relating the computed symbols and guards to the raw declaration’s values remains open. [Traversal and combined theorem](../formal/lean/audit/NativeProof/CountdownEmitted.lean) · [Source controls](../formal/lean/audit/NativeProof/lowering/countdown_emitted.json) · [Compiled walker](../formal/lean/audit/NativeProof/production/countdown_rules.mkt.in)

The ordered substitution proof quantifies over every valuation and every sequence of premises. It proves that copying a previously established outer-variable equality into later formulas preserves meaning under a fresh quantifier. It also covers the rewrite of the retained premises and final claim, pointwise equality of literal lists, literal push and indexed reads with the source default. The production module [`np_context`](../toolchain/nativeproof/np_context.mkt) supplies the actual quantifier polarity, comparison learned and connective split. Changing any of these three to its opposite makes the proof fail. Additional passes used by the contextual selector still need separate correspondence proofs. [Substitution and sequent transfer](../formal/lean/audit/NativeProof/ContextSubstitution.lean) · [Rule extraction](../formal/lean/audit/NativeProof/lowering/context_rules.json)

The universal-introduction proof tracks the carrier and identity of each newly opened binder, including the scope of earlier hypotheses. The simultaneous-instantiation theorem copies terms evaluated in the outer environment and rejects nested binders in a template. The arithmetic interval proofs cover optional endpoints, loss of bounds on signed overflow, all four product corners, comparison orientation, positive-divisor remainder, and nonnegative division. The source audit extracts the checked product operands, scalar arithmetic dispatch, sign guards, comparison directions, and ordering of learned endpoints from [`np_ranges`](../toolchain/nativeproof/np_ranges.mkt). The recursive expression and interval-store theorems compose those steps for arbitrary scalar trees, environments and traversal bounds. Five source mutations fail, including a subtraction changed to addition and a zero divisor admitted as a lower bound. The higher-level term recognizers selecting these operations remain an independent obligation. [Quantified context](../formal/lean/audit/NativeProof/QuantifiedContext.lean) · [Integer intervals](../formal/lean/audit/NativeProof/IntervalArithmetic.lean) · [Expression bounds](../formal/lean/audit/NativeProof/IntervalExpression.lean) · [Stored facts](../formal/lean/audit/NativeProof/IntervalFacts.lean) · [Range extraction](../formal/lean/audit/NativeProof/lowering/range_rules.json)

The Ukehi printer now tests every fallback name against the active scope. The regression covers two preoccupied fallback names. The checked scope model proves that identifier lookup followed by printed-name resolution selects the same binding, including across nested binders and after closing a scope. Its expression theorem preserves meaning for arbitrary binder values and interpretations when a rendering uses those operations. Changing the printer to check just the preferred name fails the freshness proof. [Printer](../toolchain/obligations/ob_term.mkt) · [Scope and rendering](../formal/lean/audit/NativeProof/BinderTranslation.lean) · [Source extraction](../formal/lean/audit/NativeProof/lowering/binder_scope.json)

## Correspondence with actual source

For structural interning, an executable cache lookup and insertion now supply the graph proof’s `Store` and `Add` witnesses. A hit points to the same node. A miss appends the exact constructor at the previous graph length and records that ID. For any sequence of well-formed requests starting with the empty arena, cache lookups and graph slots agree in both directions, and earlier IDs retain their nodes. This includes early returns from Boolean simplification. The production module [`np_lower`](../toolchain/nativeproof/np_lower.mkt) compares the complete finite coefficient vector of two inequalities in `same_formula`. Mapping that vector to a mathematical row preserves the graph witness even if distinct vectors denote equal functions. This correspondence assumes that the chains of the module’s hash table hold every node that it has stored, the vector append/index operations and the operand IDs supplied by recursive term lowering. The compiled observer checked 334 insertions against an independent linear scan, including 104 new nodes, 170 cache hits and 60 IDs retained by simplification. Four changes to the source-derived model and four changed copies of the module fail their respective checks. [Cache and graph invariants](../formal/lean/audit/NativeProof/StructuralIntern.lean) · [Mapping finite rows](../formal/lean/audit/NativeProof/StructuralProjection.lean) · [Compiled comparison](../formal/lean/audit/NativeProof/production/lower/probes.mkt.in)

The affine row allocator gives each newly referenced binder the next storage column. Repeated lookup keeps the layout. For rows constructed from the emitted constants, basis vectors, checked arithmetic, normalizations and branch signs, the coefficients in all unused slots stay zero. Reading the stored columns in binder order preserves the value of each row on every integer assignment. Applying this theorem to every arbitrary production trace still requires connecting each emitted row and its lifetime to those constructors. [Column allocation and projection](../formal/lean/audit/NativeProof/StorageColumns.lean) · [Source operations](../formal/lean/audit/NativeProof/lowering/storage_columns.json)

The scheduler’s initial case assigns the graph’s constants and the signed roots before propagating changes. For every valuation satisfying the original roots and gates, this initialization succeeds and preserves that valuation. In a well-formed graph each child’s list of parents contains exactly the gates that reference it, with a single insertion when a binary gate repeats an operand. Six source controls exercise both operand links, alias handling, constant polarity, the initial unknown values and the root-conflict check. The later scheduling of parent visits remains a separate obligation. [Initialization and parent links](../formal/lean/audit/NativeProof/InitialCase.lean) · [Production source checks](../formal/lean/audit/NativeProof/lowering/initial_case.json)

The serialized-evidence audit covers every byte string accepted by the source-linked replay model, even if its parser proposes an arbitrary typed certificate. Before acceptance the certificate must re-encode to the original bytes, match the expected profile, base, obligation ID and goal digest, and supply one weight vector for each regenerated branch. The checked composite traversal preserves the complete ordered list of subgoals and component choices. Every branch reaches its own successful arithmetic check. Given the separately audited Core invocation, `EvidenceWire.core_branches` rules out every satisfying assignment of each such matrix. The canonical wire theorem also proves that every serialized multiplier fits the nonnegative signed-64 range. [Replay theorem](../formal/lean/audit/NativeProof/EvidenceReplay.lean) · [Byte encoding and arithmetic composition](../formal/lean/audit/NativeProof/EvidenceWire.lean)

The audit reads the schema and canonical writer in [`np_cert`](../toolchain/nativeproof/np_cert.mkt) and the dispatch and final verdict in [`np_check`](../toolchain/nativeproof/np_check.mkt). It compiles `np_check` with its own decoder, profiles and goal selection. The [observation modules](../formal/lean/audit/NativeProof/production/decoder/boundaries.mkt.in) supply the verifier's subgoals and matrix results, record the complete call order and check the evidence bytes and digest returned on acceptance. It exercises 1,393 inputs and all 51 selectors, including malformed bytes, changed identity fields, implicit and explicit empty fields, wrong argument sizes, and an inconclusive arithmetic call. Twenty-five changes to the production checks each admit a rejected input, 123 inputs in all, including substituting one preparation for another. The observer gives each preparation a distinct result and checks which goal reaches direct, tree, pruned and component dispatch. This establishes the route on the fixtures. It assumes the semantics of the preparation functions. The earlier profile-3 Lean serializer comparison covered 52 byte strings that the former Rust reader had also checked. One complete accepted certificate containing a non-ASCII obligation ID also reduces to its exact bytes in the Lean kernel. The Makoto front end, the C emitter, the C compiler, the compiler seed, UTF-8 and the correspondence of the canonical writer's byte operations with the Lean string model remain implementation dependencies. The module reads and writes each field itself, so derived library code is no longer one of them. [Source extraction and cases](../formal/lean/audit/NativeProof/evidence_decoder.sh) · [Changed checkers](../formal/lean/audit/NativeProof/evidence_decoder/changes.json)

The signed-call audit extracts the argument construction and interpreter dispatch from `check` in [`np_kernel`](../toolchain/nativeproof/np_kernel.mkt). For every list of i128 rows and u64 weights that reaches the call, `HostMatrix.dispatch` proves that the rows are rectangular, the original dimensions fit 65,536 cells, and the emitted weights and words match the audited matrix in row order. `HostMatrix.encoded_coefficient` covers the sign, truncation and unsigned right shift for every 128-bit pattern, including the signed minimum. The cast lemmas prove that every u64 argument and the 64-bit column count survive widening into the interpreter's i128 storage. `HostMatrix.signed` applies the extracted Core theorem to those arguments, including the empty selection, and rules out every source assignment satisfying all original rows. [Source lift and replay](../formal/lean/audit/NativeProof/host_matrix.sh) · [Extracted call construction](../formal/lean/audit/NativeProof/HostMatrixSource.lean) · [Correspondence proofs](../formal/lean/audit/NativeProof/HostMatrix.lean)

The replay compiles `np_kernel` with a recorder in place of the interpreter call. It compares argument order, tags, words and dimensions with an independent integer oracle on seven inputs. Six changed copies differ in the zero-weight test, the sign, the low limb, the column count, the capacity comparison or the capacity itself. The recorder shows the resulting mismatch for each. An eighth input has rows of unequal length. A branch of the production driver has one width and cannot hold them, and the script checks that they are refused. The proof relies on the extractor, the fixed-width arithmetic of compiled Makoto and the list model of slice traversal and vector append. The interpreter and compiler have separate audit boundaries below. [Call observer](../formal/lean/audit/NativeProof/production/host/recorder.mkt)

The source audit creates two Makoto library packages, checks their full native releases and independently verifies their Ofudas. It extracts the weights, selects the regenerated Ukehi proposition by its certificate goal digest, and uses Lean to prove that *exact proposition* from the weights and signed counterexample rows. Each proposition has three proofs. The first reduces the extracted Core and checks its verdict against the limb checker. The second applies the universal matrix-entry theorem to the actual arguments. The third starts from signed 128-bit rows and released weights, runs the checked host and typed interpreter at the production limits, and derives every required row from the original proposition. The coefficients 2 and 2⁴⁰ produce witnesses `[3,1,1]` and `[1099511627777,1,1]` respectively. The latter exercises the packaged wide checker. Both source mutations change `x >= 0` to `x > 0`. Makoto rejects them, and Lean proves the counterexample `x = y = 0`. A separate check rejects zeroed weights. [Source audit](../formal/lean/audit/NativeProof/source_witness.sh)

The release verifier checks the entire canonical Core program’s domain-separated SHA-256 before constructing the interpreter. The maintainer audit hashes the separate runner’s canonical JSON bytes with the same domain, reads the production pin, and checks the captured verifier program against it. The audited 57,656-byte program has digest `sha256:db6860d9d492a2278cf94b849b62ee0dbff425b088c700edca29baa2206c5001`. This binds the executable input for this profile under the assumptions of canonical serialization and SHA-256 collision resistance. General frontend correctness remains a separate obligation. [Production Core binding](../toolchain/nativeproof/np_audited.mkt) · [Independent pin check](../formal/lean/audit/NativeProof/core_witness.sh)

Lean independently parses the pinned bytes and projects the four executable functions from their original slots in the ten-function table. The input uses printable unescaped ASCII strings and unsigned JSON numbers. Makoto proposes contiguous byte fragments to keep each reduction small. Lean checks the tokens, field keys, separators, unique object keys and nesting. It then decodes the original parameter modes, type tags, locals and every executable instruction. The qualification driver writes the fragments back out through the same Lean value it decoded and compares the result byte for byte with the frontend capture. Kernel reduction proves the resulting typed functions equal the four functions used by the matrix proof. Starting with these decoded bytes, `canonicalInvocation` proves that acceptance refutes every satisfying assignment of the input width. Changing an addition to subtraction or changing a `u64` equality operand to `usize` gives two complete decoded programs that provably differ from the audited table. Each changed input also passes the byte-for-byte transport comparison. [Typed Core decoder](../formal/lean/audit/NativeProof/CoreDecode.lean) · [Checked byte fragments](../formal/lean/audit/NativeProof/CoreChunks.lean) · [Qualification and controls](../formal/lean/audit/NativeProof/core_decoder/replay.sh)

The kernel-path audit obtains the canonical Core of the guarded embedded `kernel.mkt` and executes its four functions in the [production interpreter](../toolchain/interp/int_exec.mkt). The Core is the output of the production front end. It lifts every executable statement in those four bodies, including loop heads, bounds checks, mutable arguments and returns. Unknown operations or argument modes fail the lift. For each concrete call, Lean kernel reduction checks the observed verdict, the returned limbs of each mutable argument, and the exact statement/loop count of the interpreter against the typed evaluator. A separate reduction checks the verdict and mutable argument against the independent Core evaluator. A second reduction checks the carry, product, comparison or matrix verdict against the arithmetic reference model. Twelve symbolic theorems reduce the actual Core with arbitrary input components, including rejection of invalid dimensions, oversized column counts and an oversized limb, omission of a zero-weight row on both acceptance and rejection paths, zero carry, carry past the final digit, zero products and high-digit comparisons with arbitrary lower digits. For arbitrary legal digits and carries, `digit_step_exact` proves that the independent Core mask, shift and checked additions implement the mathematical carry step. A separate theorem proves exact checked multiplication of any two 32-bit digits. The evaluator uses checked 64-bit unsigned arithmetic and copies back mutated variable arguments. The interpreter comparisons allow 4,096 steps along each path. The separate Lean matrix observer allows 8,192 steps to accommodate wide rows after the guard checks. The extra executions at 62 and 64 projected variables check the evaluator on a direct closure. Only the independently checked theorems establish the general result. The universal matrix theorem covers acceptance at any path budget. Each generated theorem undergoes the same axiom audit and `leanchecker` replay. The Makoto interpreter gives the same verdicts, mutable arguments and step counts on 47 calls that the former Rust interpreter had answered in December 2026. A complete run of the whole script with the Makoto interpreter is not recorded yet. [Core evaluator](../formal/lean/audit/NativeProof/CoreExec.lean) · [Core lift and reductions](../formal/lean/audit/NativeProof/core_witness.sh) · [Production interpreter adapter](../formal/lean/audit/NativeProof/production/kernel_runner.mkt)

A second observer reads the program that [`np_audited`](../toolchain/nativeproof/np_audited.mkt) holds for the production interpreter. It is built with a copy of the module that has one more function, which returns the stored ID of the contradiction function. Starting there, it follows every called function and matches the Core constructors and fields for all four reachable functions. It records ordered frame slots and parameters, type tags, array lengths, operands, projected places, calls and control flow in the same typed Core language. Lean proves by definitional equality that this independent capture has precisely the entry and bodies used in the matrix theorem, and that decoding the pinned bytes yields the same function table. Four changes accepted by the Core validator and the Lean type checker produce provably different tables. They alter an opcode, swap comparison operands, swap call arguments or replace a branch condition. A fifth valid change redirects a call to another function and fails the reachability check. This establishes correspondence for the observed checker build. Source spans and fault diagnostics, erased contracts with checking disabled, and unreachable functions lie outside the executable projection. [Direct traversal](../formal/lean/audit/NativeProof/production/core_memory.mkt) · [Generated equality and matrix theorem](../formal/lean/audit/NativeProof/core_memory.sh) · [Mutation observation](../formal/lean/audit/NativeProof/CoreMemory.lean)

The Core audit retains the original word tags, frame declarations, parameter modes, constant types and fixed-array lengths in a typed tree. Lean checks the complete bodies of all four kernel functions, including arithmetic and comparison operands, indexed places, mutable reference calls and return types. For each function, erasing the checked tree gives the exact Core used by the matrix proof by definitional equality. A changed equality constant from `u64` to `usize` produces the very same erased function and the type check rejects it. For every pair of related typed and erased frames, copies and constants agree, well-typed operands retain their declared type, and evaluating equality or inequality commutes with erasure. These theorems assume the frame initially fits the declarations and represents its corresponding runtime values. The straight-line and call-frame theorems below preserve that relation on their modeled operations. The typed interpreter below constructs a trace while executing each admitted call. [Typed Core and erasure](../formal/lean/audit/NativeProof/TypeErasure.lean) · [Actual type declarations and negative control](../formal/lean/audit/NativeProof/kernel_model/src/model.mkt)

The interpreter arithmetic audit reads addition, subtraction, multiplication and the comparisons of words in [`int_heap`](../toolchain/interp/int_heap.mkt) and [`int_exec`](../toolchain/interp/int_exec.mkt) and writes them as Lean definitions. [HostWord](../formal/lean/audit/NativeProof/HostWord.lean) proves that they have the results of the word model below for every pair of `u64` or `usize` values. This word model was first extracted from the former Rust interpreter of revision `48cecfbf`, whose arms were run with symbolic operands. For all unsigned 64-bit inputs to either `u64` or `usize`, `RuntimeWord.agrees` proves that every unchecked intermediate fits signed 128 bits and that the result or rejection matches the independent evaluator. This includes products outside the host range. The checked dispatch compares both whole operands for equality and sends ordered operands to the integer comparison helper. Its results agree for typed Boolean flags, words, and arrays of words of any length, including the matrix checker’s comparison of its seven-limb outputs. Replacing addition with subtraction or reversing value equality loses a concrete result. The correspondence assumes the meaning that the extractor gives to the fixed-width operations of Makoto, the extractor itself and the compilation of the interpreter. Further lifted definitions and theorems for division, signed right shift, conversion through unsigned 128-bit masks and the final modular reduction cover the other numeric operators in the kernel. The proofs specify divide-by-zero and out-of-range shifts for all unsigned word inputs. Reversing the source shift changes the result on 8 and 1. [Arithmetic correspondence](../formal/lean/audit/NativeProof/RuntimeWord.lean) · [Typed comparisons](../formal/lean/audit/NativeProof/RuntimeComparison.lean) · [Division, shifts and masks](../formal/lean/audit/NativeProof/RuntimeBits.lean) · [Source lift](../formal/lean/audit/NativeProof/runtime_arithmetic.sh)

The frame audit compares the slot lookup, copy/constant dispatch, length and projection functions of the production interpreter, and its handling of `Let`, `Assign` and `BoundsCheck`, with [reviewed texts](../formal/lean/audit/NativeProof/host_call/reviewed.txt), token by token. It lifts the choices that the model uses and proves that the typed and erased frames agree at every slot. Whole-local and single-index loads and stores commute with erasure for arbitrarily sized frames and word arrays. Assignments and successful bounds checks preserve the declared types, including every other initialized or uninitialized slot. The statement theorems resume the original continuation at the same fuel. The typed evaluator computes every right-hand side, including array literals, repeats, length and Boolean negation. A proof attached to each computed value shows that the independent Core expression produces its erasure. Changing the guard of the interpreter to accept the index equal to the length admits an invalid index for every possible length. For calls, the copy-in theorem covers value, shared and mutable parameters. Extending the callee frame and later truncating it to its parameter prefix preserve the recorded arguments. Given the callee’s accepted execution, restoring each mutable referent in original argument order and then storing the return value resumes the same caller continuation, including aliased destinations. The matching assumes the stated semantics of the interpreter’s heap blocks, their copies and its integer conversions. The model concerns the well-typed kernel fragment; it identifies unsuccessful operations without preserving their individual diagnostics. [Frame relation and statements](../formal/lean/audit/NativeProof/RuntimeFrame.lean) · [Call frame and mutable return](../formal/lean/audit/NativeProof/RuntimeCall.lean) · [Production source matching](../formal/lean/audit/NativeProof/runtime_frames.sh)

The [host audit](../formal/lean/audit/NativeProof/runtime_refinement.sh)
lifts the final outcome of a call from the driver of the arithmetic
checker. A [reader](../formal/lean/audit/NativeProof/host_call/src/reach.mkt)
follows every module that the driver uses and finds each write to a setting
of an interpreter. It allows only the reset of the watched frame before a
call and the choice to check no contracts. The
[recorded calls](../formal/lean/audit/NativeProof/runtime_refinement/cases.sh)
run the driver with the audited checker. Their verdicts and step counts come
from the former Rust interpreter of revision `48cecfbf`. Each call succeeds
with exactly that number of steps as its limit and stays open with one step
less. Twenty calls agreed, and seven changes of the driver and both changed
limit tests were distinguished.
The [verdict theorem](../formal/lean/audit/NativeProof/RuntimeRefinement.lean)
requires a returned Boolean for acceptance or rejection. A fault,
resource limit, inconclusive run or non-Boolean result is an error.
The sufficiency theorem assumes each real accepting call has a
corresponding typed execution. Source checks and mutation tests help
detect drift in that assumption. General correspondence of all real
executions of the compiled interpreter to the model remains open.

The executable typed interpreter follows the calls, branches, returns, argument binding and both resource counters of the production interpreter with contract checking disabled. It counts each statement and loop head, checks the call depth, restores mutable arguments in order, and constructs a proof for every value it returns. Mutual induction on blocks, statements and loop iterations establishes the corresponding execution of the independent Core evaluator. A bound on the height of a finite execution accounts for early returns, nested calls and empty loop heads. The lifted outcome conversion accepts a returned Boolean. Source checks reject converting a fault to true, negating the verdict, weakening entry type checks or returning before a nested call. The step-counter mutation stops one statement early for every positive limit. [Typed right-hand sides](../formal/lean/audit/NativeProof/RuntimeRvalue.lean) · [Executable statements and calls](../formal/lean/audit/NativeProof/RuntimeMachine.lean) · [Height bound](../formal/lean/audit/NativeProof/RuntimeHeight.lean) · [Invocation source matching](../formal/lean/audit/NativeProof/runtime_entry.sh)

`fromRustArguments` starts with native signed 128-bit rows and unsigned 64-bit weights. It applies the source-derived host encoder, executes the generated typed program with its arguments, and proves that a true result refutes every integer assignment of the declared width. The call includes all four original Core bodies. `defaultInvocation` specializes the theorem to the interpreter’s production step and depth limits. Both theorems compute transitions and arithmetic operands internally. They apply to the executable model obtained by extraction and source matching. The theorem keeps its name from the former implementation. Treating an arbitrary run of the compiled Makoto driver as a run of this model still relies on the extractor, the semantics of the matched Makoto fragment and its heap operations, and on the Makoto front end, the C emitter, the C compiler and the compiler seed. [Host and typed execution theorem](../formal/lean/audit/NativeProof/RuntimeVerdict.lean) · [Live program specialization](../formal/lean/audit/NativeProof/core_witness.sh)

The full `greater` helper has a universal correspondence proof. The audit requires definitional equality between its compiled Core and the machine-checked function body, including every loop, local, bounds check and return. `comparatorAll` proves the exact lexicographic result for any fourteen input digits and any path budget of at least 107. For normalized 32-bit limbs, `comparatorOrder` identifies that result with strict inequality between the little-endian integer values of the two seven-limb registers. Both directions include equality and every possible first differing digit. [Core comparator proof](../formal/lean/audit/NativeProof/Comparison.lean) · [Exact comparison of digit values](../formal/lean/audit/NativeProof/Limbs.lean)

The full `add_at` helper has a separate exact-Core proof. For every normalized seven-digit register, any unsigned 64-bit incoming value and any limb offset from zero through seven, the returned Boolean is true exactly when the mathematical sum fits 224 bits. The updated register contains its residue modulo 2²²⁴ on both success and overflow. A control-flow theorem also covers offsets beyond the register. It checks every bounds check, read, write and carry transition. The budget is at least `10 + 24 × max(7 − offset, 0)` steps along a Core execution path. [Core addition and exact outgoing carry](../formal/lean/audit/NativeProof/Addition.lean)

The complete `add_product` control-flow proof covers both multiplier paths, all four coefficient digits, both halves of the multiplier, every early exit and the mutable argument returned by each nested `add_at` call. For arbitrary unsigned 64-bit inputs and a normalized register, a successful call adds the exact 128-bit unsigned magnitude times the 64-bit weight. The returned Boolean and every output digit, including partial writes on a rejected call, agree with the executable product model. The path budget is at least 298 steps. [Nested call and weight-one proof](../formal/lean/audit/NativeProof/Product.lean) · [Four-digit loop and full product](../formal/lean/audit/NativeProof/ProductLoop.lean)

The full `contradiction` proof matches the compiled entry point and its three callees by definitional equality. `MatrixDriver.sound` proves that a true return excludes every assignment satisfying the decoded signed rows. It quantifies over every unsigned 64-bit word and weight in a nonempty rectangular input of at most 65,536 cells, and every execution budget. Both loops preserve the actual continuation frame. The proof covers zero weights, invalid signs on selected cells, checked row and column addresses, scalar and wide products, carry, strict negativity of the constant and cancellation of every variable coefficient. Extending the path budget preserves the entire returned frame. [Input and row reads](../formal/lean/audit/NativeProof/MatrixRead.lean) · [Row-loop invariant](../formal/lean/audit/NativeProof/MatrixRows.lean) · [Column finalization](../formal/lean/audit/NativeProof/MatrixColumn.lean) · [Matrix driver](../formal/lean/audit/NativeProof/MatrixDriver.lean)

`MatrixDriver.signed` takes the signed inequality rows before transport. Filtering zero-weight rows and flattening sign, low and high words in row-major order preserve each selected coefficient. `MatrixDriver.formula` applies the result to every reference branch of an affine propositional implication. When the extracted checker accepts the corresponding calls, the implication holds for every assignment of its declared width. [Signed transport](../formal/lean/audit/NativeProof/MatrixTransport.lean) · [Reference branches](../formal/lean/audit/NativeProof/Logic.lean)

All four compiled Makoto functions now have universal proofs in the independent Core semantics. The host argument construction and typed source execution compose universally in the audited model. The frontend-to-Core lift and faithful extraction of the Makoto implementation remain trusted. Construction and traversal of the optimized formula DAG, the polynomial recognizer and sparse-map emitter, their resource exits, the remaining contextual rewrites, recursive-definition admission and their composition with Ukehi's source semantics also require correspondence proofs. The resource bounds and type checks in the production driver remain part of its trusted implementation. The audited Makoto kernel source SHA-256 is `063479f6ed21a4b1d1bc26abc75fd5c479bb9b1904d32aedf7c46a5ab95d937a`. [Production checker](../crates/kamotsu/src/native_proof/kernel.mkt) · [Host transport](../toolchain/nativeproof/np_kernel.mkt) · [Goal lowering](../toolchain/nativeproof/np_lower.mkt)

For each signed Norito revision the SHA audit proves four output-byte assertions from their full original statements, including both conjuncts of the shift bounds. The payload audit proves the nonnegative quotient in two original goals. It reads the nonnegativity of the dividend from hypothesis 1 of 2 in `payload::groups` and hypothesis 2 of 5 in `payload::var_bytes`. A bound of two fails at the admitted input 128. Each of the twelve certificates was tied to its release and independently kernel-checked. Arbitrary interval fact collection and selector dispatch still require source correspondence. [SHA proof and controls](../formal/lean/audit/NativeProof/signed_bounds.sh) · [Quotient theorem](../formal/lean/audit/NativeProof/RawBoundFacts.lean) · [Released quotient controls](../formal/lean/audit/NativeProof/raw_bound_facts.sh)

The complete `payload::groups` declaration has a unique interpretation over all integers. It returns zero outside its domain, one below 128 inside the domain, and otherwise one plus the result at the quotient by 128. The proof connects the original branch terms to the callee domain and the strict decrease of the emitted measure. Both signed declarations passed. The altered divisor, increment, and default failed their corresponding checks. [Domain and uniqueness proof](../formal/lean/audit/NativeProof/CountdownDomain.lean) · [Release checks](../formal/lean/audit/NativeProof/countdown_domain.sh)

The [typed certificate reader](../formal/lean/audit/NativeProof/EvidenceRead.lean) starts from UTF-8 bytes, reads the selector and each argument with its declared width, and checks the canonical reconstruction. A kernel theorem establishes the exact canonical bytes of every successful read. A second theorem checks the wire-name inverse for every selector. The generic round-trip theorem now recovers every field of every encodable certificate with 32-byte digests. Any decoder that passes the canonical replay gate returns the same candidate, and the concrete reader accepts the same bytes and goal. The schema now includes ten fields and all 18 step variants, including signed existential witnesses, optional empty arrays, UTF-8 strings and all permitted weights. The [writer theorem](../formal/lean/audit/NativeProof/CertificateWriter.lean) covers the canonical encoder of [`np_cert`](../toolchain/nativeproof/np_cert.mkt). The outstanding implementation correspondence includes its JSON parser, the statement printer and dispatch. [Universal inverse and acceptance transfer](../formal/lean/audit/NativeProof/EvidenceRoundtrip.lean) [Comparison with the production decoder and release checks](../formal/lean/audit/NativeProof/evidence_read.sh)

For the earlier decoder with four specialized preparation profiles, the former Rust
reader and the Lean typed reader agreed on 187 controls. The independent Lean writer
matched 73 encodings that the Rust reader had checked. The wire audit ran 415 controls and
the identity audit rejected seven rules-1 and 58 rules-2 changes. These counts and the
release counts that follow were measured with the former Rust reader in December 2026.
For the present [Makoto decoder](../toolchain/nativeproof/np_cert.mkt) the readers agreed
on 1,405 controls, the Lean writer matched 198 encodings and the wire audit ran 635
controls across 51 selectors and 18 step tags. The releases have not been read again.
The readers accepted all 8,361 certificates in three profile-3 releases,
including 5,551 across the two signed Norito revisions
(2,747 and 2,804) and all 2,810 certificates in the separate
[catalogue export](../libraries/sources.toml). That export uses profile 3
and toolchain build `318c38686811…`. The SHA-256 of its Ofuda file starts
with `27940a4071fd…`. These checks validate the byte representation and
identity of each receipt. The source proof requires the matching verifier.
Run `bash formal/lean/audit/NativeProof/evidence_read.sh --ofuda FILE`
for a verified release. The earlier profile-3 comparison agreed on 110
controls and accepted all 5,868 archived certificates.

The corpus-wide recursive theorem covers all emitted declarations on both signed revisions. The earlier revision contains 17 scalar subtraction, two scalar division, six interval and one list-length declaration. The later revision adds an interval declaration. The proof checks every call against the callee’s full domain and the original rank, each total return equation and its default, and the released termination statement at every site. One declaration, `simdutf8::walk`, has two calls. The eight controls changed a countdown operand, a callee’s block, a recursive result or the out-of-domain default. The emitted-body proof covers all 53 declaration occurrences and 55 call sites across the two revisions. General correspondence between arbitrary input programs and the emitted definitions remains open. [Generic theorem](../formal/lean/audit/NativeProof/RecursiveDomains.lean) · [Signed corpus and per-site inventory](../formal/lean/audit/NativeProof/recursive_domains.sh)

Each signed revision has 80 fixed-length index assertions and 16 more based on a lower bound for the array length. The proof projects the selected conjunct from the original hypotheses and identifies the exact array and index. A family with six obligation IDs moved from `frame::metadata` to `frame::bounded_metadata` between revisions. The SHA, quotient and list-index proofs together connect 102 of 365 bounds receipts on the earlier revision and 102 of 368 on the later one to the modeled replay steps. Further connections for variable indices, reads and call-derived bounds remain open. [Exact lengths](../formal/lean/audit/NativeProof/LengthBoundReceipt.lean) · [Minimum lengths](../formal/lean/audit/NativeProof/LengthMinimumReceipt.lean) · [Signed coverage and negative controls](../formal/lean/audit/NativeProof/length_bounds.sh)

## Independent proofs of the signed bounds statements

The [bounds selector](../toolchain/nativeproof/np_ranges.mkt) first checks the
claim itself. The arithmetic kernel then checks the constant contradiction
`−1 ≥ 0`. To check the original claim independently, the
[bounds audit](../formal/lean/audit/NativeProof/bounds_sources.sh) runs the matching
native verifier, recomputes the ordered goal and evidence identities and checks
the exact canonical bytes of every bounds receipt. Each source revision pins
the ordered pairs of obligation ID and goal digest. Removing a site or replacing
it with another cannot preserve the inventory by keeping the same count.

The independent printer reconstructs each selected statement from its raw
binders, premises and conclusion. Lean proves it under the published definitions
without the interval facts of the checker or package proof scripts. The audit checks each
proof's axiom dependencies and replays the modules with `leanchecker`. These are
proofs of the emitted Ukehi statements on the pinned trees. General correctness of
the range inference and the translation from source to those statements
remain open. This maintainer check leaves ordinary compilation at S0.

These counts come from compiler builds of the former Rust program in December 2026.
The frozen `makoto-linear/3` compiler build `1c00b529…69c0eaa` produced both
releases with empty assumption ledgers. Lean proved **365 of 365** selected
statements on Norito `5d44e692` with SHA-2 `c73c4b95` (Ofuda `db0a13ab…f5172be`)
and **368 of 368** on Norito `00df9543` with SHA-2 `cd075577`
(Ofuda `8f6b55f2…d55d6b4`). Both used SIMD UTF-8 `09845600`. All 342 shared
obligation IDs had byte-identical statements.

The [catalog release export](../libraries/README.md) pins Norito `00df9543`
and SHA-2 `234a3df9` with the local compression examples. Build
`318c3868…a656ce` produced Ofuda `866978a9…8c35ee`. Lean independently
proved **370 of 370** bounds statements on this third tree. The ordered
inventory differs at six example sites compared with the unpatched catalog.

All three runs with `--mutations` rejected seven changes. Two removed or reordered
sites. Five substituted zero or Boolean weights, the selector, the goal digest
or the ID, each with a recomputed evidence digest. A further control strengthens
the quotient bound in `payload::groups` from `value / 128 ≥ 0` to
`value / 128 ≥ 2`. Lean proves the altered statement false at `value = 128`
with both original premises satisfied.

The [release test](../toolchain/package-tests/proof-norito.sh) pins the first
signed release pair. The script takes the statements from
[`proof-observe`](../toolchain/nativeproof/observe/main.mkt), which it builds with the
compiler in `MAKOTO_SEED`. The verifier must match the release. From `formal/lean`,
with Lean 4.30.0, run

```sh
lake build --wfail Makoto
mkdir -p .lake/build/lib/lean/audit/NativeProof
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/audit/NativeProof/StatementPrinter.olean audit/NativeProof/StatementPrinter.lean
bash audit/NativeProof/bounds_sources.sh --package "$PACKAGE" --ofuda "$OFUDA" \
  --verifier "$KAMOTSU" --mutations
```

## Whole-program assumption ledger

For arbitrary Core statement trees, `compiler_admission` proves that acceptance by the projected intrinsic-record checks and compiler ledger gate excludes every declared source axiom and every `assume` in every lemma and function body. The walk visits both executable and ghost branches, every switch and match arm, loop headers and bodies, and nested assertion and quantified-assertion proofs. The property is syntactic, so it includes uncalled items and statements following an unreachable statement. Ukehi skips functions carrying intrinsic tags. Validation requires the fixed and optional intrinsic records to match their canonical bodyless declarations, which covers those skipped slots. [Whole-program theorem](../formal/lean/audit/NativeProof/AssumptionLedger.lean) · [Source correspondence](../formal/lean/audit/NativeProof/lowering/assumption_ledger.json)

The qualification checks the Core declaration shapes, the traversal in [`ob_ledger`](../toolchain/obligations/ob_ledger.mkt), the gate of the [proof stage](../toolchain/prove/main.mkt), and unchanged propagation of the ledger through goal generation. A [compiled observer](../formal/lean/audit/NativeProof/production/ledger_walk.mkt.in) finds one unused axiom and twelve assumptions in distinct nested positions. It checks the kind, ID, full span, statement and order of the entries. An uncalled function in a carried 0.2 standard module contributes no capability use to its caller but still contributes an assumption to the ledger. A changed register-clearing flag invalidates a required intrinsic record. Each of 18 flag changes breaks the Lean proof. The extractor rejects 24 unexpected source edits, three of which add a place that can hold statements. The observer is written to distinguish 27 changed copies of the ledger, the host records and the gate. No complete run of these 27 is recorded yet. The former Rust observer distinguished 14 changes to traversal or admission and nine changes to fields or order in December 2026. These results depend on the source extractor, the compiler seed, the C compiler and iteration over the original item tables.

### From projected 0.1 syntax to the ordered ledger

[SourceSites](../formal/lean/audit/NativeProof/SourceSites.lean) counts every occurrence in the [modeled source items](../formal/lean/audit/NativeProof/SourceAssumptions.lean). The lemma table, including declared axioms, comes first. Functions follow in declaration order. The proof preserves this sequence through lowering, including nested proof steps, both sides of branches, every arm and loop headers. It permits repeated site numbers, which occur when numbering restarts in another declaration.

[ParsedAssumptions](../formal/lean/audit/NativeProof/ParsedAssumptions.lean) projects operands, blocks, conditions, short circuits, loops and proof bodies onto those items. For any list of projected declarations, `ledger_exact` equates the modeled Core scan to the direct source inventory with the supplied numbering. For any prefix of required records satisfying `recordOK`, `gate_exact` equates the modeled admission decision to emptiness of that inventory. A clean ledger only establishes this part of admission. An unproved assertion can still prevent a release.

The [observer](../formal/lean/audit/NativeProof/production/assumptions.mkt) exports records of the production lexer, parser, checked Core and assumption ledger, and traverses every statement of the Core bodies to check local numbering. This traversal is not the one of the ledger. The [fixture comparison](../formal/lean/audit/NativeProof/parsed_assumptions.sh) checks keyword byte ranges independently for this corpus. It compares parsed and Core spans, owners, local sites, Ukehi entries, compiler audit output and K0203 diagnostics. Lean checks ordered origins, numbered entries and the gate decision for each package. An origin encodes a file and byte offset. The range ends, owner names, diagnostic positions and rendered statements are checked outside Lean.

The general theorem starts at the projected syntax. The observer selects the children of each syntax node, pairs declarations with bodies and supplies source origins and Core site numbers. Parsing, type checking, the rejection of restricted or unreachable operands and the shared proposition printer still require trust. The [source bindings](../formal/lean/audit/NativeProof/lowering/source_assumptions.json) pin 212 items of the front end and the driver. Each of 29 changed rules breaks a Lean proof, and 47 other changes are refused. The [compiler cases](../formal/lean/audit/NativeProof/source_assumption_cases.sh) exercise both accepted and refused inputs. Neither establishes a correspondence for every execution of the front end.

## Typed scalar expressions and indexed gates

For every integer assignment, successful scalar lowering preserves typed integer, Boolean and proposition values. The proof covers checked affine arithmetic, constant multiplication on either side, signed comparisons, Boolean equality, propositional connectives, scoped scalar lets and the Boolean-to-integer encoding of binders. The bounded first-use allocator preserves earlier coordinates, reuses a cached binder even at capacity and assigns the source value to each referenced binder in sparse allocation order. It follows each constructed gate through constant folding, double negation, complementary operands, structural cache hits and fresh node insertion. Each previously constructed gate retains its meaning as later roots are added. [Scalar operator theorem](../formal/lean/audit/NativeProof/ScalarDag.lean) · [Typed terms and binders](../formal/lean/audit/NativeProof/ScalarTerms.lean) · [Gate simplification](../formal/lean/audit/NativeProof/ScalarNodes.lean)

`optimized_implication` connects a shared DAG built for a claim and hypothesis, its signed root assignments, a graph-matched prefix traversal and a successful limb certificate for every resulting matrix. The resulting implication holds for the original scalar expressions. Constant rows and rows reduced by their variable-coefficient gcd have checked leaf constructors. The structural interning and worklist proofs supply the cache and schedule invariants for modeled executions. Connecting every visit in the compiled term traversal to those node requests remains open. [Construction and composed theorem](../formal/lean/audit/NativeProof/ScalarConstruction.lean)

The audit runs all 540 symbolic combinations of operator, sort and slope through the binary operators of the production module [`np_lower`](../toolchain/nativeproof/np_lower.mkt). The compiled scalar path agrees on 100 valuations. A typed sequence binder contributes its actual list length to its allocated column, including when the containing premise is later dropped. The proof starts from a successful column allocation and the length atom at its recorded node. It shows that later appends preserve both references and derives the scheduler’s nonnegativity premise for every recorded list. The compiled test visits two different list carriers in reverse declaration order, revisits one through the cache and checks the exact surviving rows. It rejects a claim ID substituted for a length ID, an omitted fact and a negated row, alongside the six scalar mutations. [Sequence-length roots](../formal/lean/audit/NativeProof/SequenceRoots.lean) · [Extraction and source checks](../formal/lean/audit/NativeProof/observer/README.md) · [Compiled observations](../formal/lean/audit/NativeProof/production/lower)

### Direct logical goals with affine leaves

For a logical formula over a supplied table of finite signed affine tests, the audit starts with an empty graph. It reifies the raw Boolean and proposition constructors, visits the claim before its premises, interns the emitted nodes and schedules their signed roots. If the four fixed Makoto Core functions accept the weights for each emitted branch, then every integer assignment satisfying the original premises satisfies the original claim. The replay is independent of the assignment. This theorem covers a permutation of all dense input columns and premises whose visits succeed. The existing scheduler theorem handles sparse projection given the binder encounters and row constructions. [Raw formula theorem](../formal/lean/audit/NativeProof/RawAffineGoal.lean) · [Traversal and kernel acceptance](../formal/lean/audit/NativeProof/DirectAffineGoal.lean) · [Raw logical constructors](../formal/lean/audit/NativeProof/DirectFormulaRaw.lean)

For each signed arithmetic leaf, the Euclidean scan, signed division, minimum-integer fallback and constant folding preserve its truth value. Insertion also preserves the stored-row invariant required by the scheduler. The compiled observer of `np_lower` matched Lean on 70 input rows, including the ends of the signed 128-bit range. Five changed copies disagreed. The separate logical visitor comparison checked 42 complete graphs of the production visitor including result sort and root ID, refused six malformed terms and distinguished four changes. [Arithmetic leaf](../formal/lean/audit/NativeProof/AffineAtom.lean) · [Stored rows](../formal/lean/audit/NativeProof/AffineStorage.lean) · [Row comparison](../formal/lean/audit/NativeProof/observer/README.md) · [Logical visitor comparison](../formal/lean/audit/NativeProof/direct_formula.sh)

For a trace starting at an empty binder cache, one graph valuation realizes all retained scalar values and list-length facts, including a cached read at capacity. The sequence visitor handles list literals, update, push, concatenation and length. Its whole-positive-premise rule checks both element carriers, subtracts the two emitted length rows, checks their arithmetic negation and interns both inequalities and their conjunction in that same graph. The model derives the positive equality implication for the original lists and preserves earlier length facts. Connecting the modeled requests, lexical local values and every arithmetic leaf to the full recursive term traversal of `np_lower` remains open. [Binder resolution](../formal/lean/audit/NativeProof/BinderRead.lean) · [Cache invariant](../formal/lean/audit/NativeProof/BinderTrace.lean) · [Sequence operations](../formal/lean/audit/NativeProof/DirectSequence.lean) · [Traced sequence equality](../formal/lean/audit/NativeProof/TracedSequenceEquality.lean)

### Scoped bindings and unused columns

For integer variables, literals and nested lets, ordinary Ukehi rendering substitutes the initializer. Recursive rendering emits a fresh binder. Under the checked ID scoping and freshness conditions, both have the source value, including when two active bindings have the same printed name. The lowering model for scoped variables and lets restores the caller's bindings on success, invalid input and unsupported input. Reads already performed still contribute their columns and list-length facts. The compiled comparison observes these effects after each call. It also checks that integer equality visits both operands before reporting a carrier mismatch. [Renderer](../formal/lean/audit/NativeProof/ScopedRender.lean) · [Scoped reads](../formal/lean/audit/NativeProof/DirectLet.lean) · [Mutable integer comparison](../formal/lean/audit/NativeProof/MutableScopedEquality.lean)

The arithmetic interpretation assigns the encountered columns their source values and sets unused coordinates to zero. Column one is the first declaration read. Serialization orders the retained columns by declaration position and keeps the row constant first. Checked replay of the resulting branches establishes equality of the original scoped integer operands. In the negative control, the two distinct inputs can differ in either direction. Each direction supplies a satisfying assignment to one branch, ruling out every choice of certificate weights. For scoped propositions the proof also follows accepted and omitted premises in order. The compiled whole-goal controls compare the exact matrices and the refusal of a wrong-carrier premise. [Projection theorem](../formal/lean/audit/NativeProof/ScopedColumns.lean) · [Kernel replay controls](../formal/lean/audit/NativeProof/ScopedEqualityCases.lean) · [Scoped premises](../formal/lean/audit/NativeProof/ScopedPremises.lean)

For a mixed scalar prefix followed by a scoped suffix, the visitor now preserves the partial state when a hypothesis is omitted. An invalid suffix stops the scan. The complete mixed traversal counts one visit per supported term node and shares its 4,096-visit limit across the claim and premises. Depth 128 is the last admitted level. A failing child can stop visiting before the modeled full traversal ends. [Mixed scalar goals](../formal/lean/audit/NativeProof/MixedGoal.lean) · [Reproduction commands and remaining work](native-proof-tasks.md#remaining-source-soundness-work)

### Mixed integer and Boolean source goals

When a comparison starts by multiplying two expressions with nonconstant coefficient rows, the direct checker visits both factors and omits that premise. The proof derives which columns were allocated, which facts survive, and why the comparison's other operand was never read. An expression such as `a - a` yields a constant row and follows the supported multiplication path. Signed coefficient overflow stops translation. The whole-goal theorem connects successful replay to the original source claim, with the decoder and regenerated identity supplied. A scoped traversal theorem also tracks the exact state at the first visit that crosses the shared term or depth limit. Failure inside an arbitrary nested mixed expression remains open. [Product premise traversal](../formal/lean/audit/NativeProof/MixedProductPremises.lean) · [Witness replay and source claim](../formal/lean/audit/NativeProof/MixedProductSource.lean) · [Scoped traversal limits](../formal/lean/audit/NativeProof/ScopedVisits.lean)

For the supported fragment of the direct rule, the independent checker starts with a declaration list and the original raw Ukehi claim and premises. Duplicate IDs and excess declarations or premises stop initialization. Each successful parse carries an equality back to the exact raw term. The arithmetic visitor interprets signed literals, free integer binders, scoped integer lets, negation, addition, subtraction and multiplication by a constant row. All six integer comparisons feed the logical visitor. It also handles logical literals, declared and locally bound Boolean and proposition variables, negation, connectives and both unary coercions (`decide` and `Makoto.toBool`). [Declaration and raw-goal theorem](../formal/lean/audit/NativeProof/MixedSourceGoal.lean) · [Parser](../formal/lean/audit/NativeProof/MixedParser.lean) · [Lexical interpretation](../formal/lean/audit/NativeProof/MixedScalarRaw.lean)

The theorem quantifies over every source assignment consistent with the declared carriers. Binder reads allocate columns in encounter order. Serialization selects them in declaration order, and the proof chooses zero for the unused coordinates. The assignment realizes a single shared valuation for the claim and every premise. If the four fixed Makoto Core functions accept the selected weights for each regenerated matrix, the lexical interpreter yields true for the original claim whenever its original premises are true. This path requires successful translation of each premise. A separate theorem covers omitted and invalid outcomes with observed visit prefixes, including length roots retained after omission. Complete mixed terms share the production count and depth limits. The remaining traversal work covers failures inside arbitrary nested operands and the state that survives them. [Sparse replay](../formal/lean/audit/NativeProof/MixedGoal.lean) · [Unused coordinates](../formal/lean/audit/NativeProof/ZeroPadding.lean) · [Observed premise effects](../formal/lean/audit/NativeProof/SparseGoal.lean)

Two mixed goals used four declarations and encountered only positions 3 and 0. The production lowerer and the independently replayed model agreed on both emitted matrices. The positive case yielded the contradiction row `[-1, 0, 0]`. Changing the signed constant produced two rows that both hold when the input values are equal. The production Makoto checker accepted the first witness and rejected the second. [Exact matrices and counterexample](../formal/lean/audit/NativeProof/MixedGoalCases.lean) · [Raw syntax fixtures](../formal/lean/audit/NativeProof/MixedParserCases.lean) · [Production comparison](../formal/lean/audit/NativeProof/observer/README.md)

The exact witness theorem checks the canonical evidence bytes against the supplied regenerated identity and the direct selector. It pairs every branch and every row with its recorded weights, packs the signed 128-bit coefficients through the host checks and requires a true interpreter result on every call. The concrete certificate with weights `[[1]]` proves the positive sparse goal for arbitrary integers satisfying `x >= y`. For the false edit, evaluating its raw claim and premise at `x = y = 7` rules out every accepting weight vector. The byte decoder, generation of the identity digests and correspondence to all production executions are separate obligations. [Byte-to-source theorem](../formal/lean/audit/NativeProof/MixedReceipt.lean) · [Concrete source and receipt](../formal/lean/audit/NativeProof/MixedSourceCases.lean) · [Shape controls](../formal/lean/audit/NativeProof/MixedReceiptCases.lean)

For any selector, the identity theorem binds the accepted certificate to the statement at the requested position and the base computed from the entire ordered inventory. It explicitly encodes UTF-8, the domain prefixes and NUL delimiters, JSON quoting, the rule version, prelude, definitions and native kernel build. The theorem takes the byte hash as a function. The release audit evaluates that function with SHA-256, starting from Ukehi’s regenerated statement strings and the shipped prelude. It matched all 5,868 evidence objects across nine verified releases. This check used the statement printer of the former Rust program, in December 2026. It has not been repeated on these releases with the [Makoto printer](../toolchain/obligations/ob_term.mkt). A separate Lean printer now starts with the original syntax of every goal at both pins and all seven fixtures. It matched each source statement and every emitted binder name, then reproduced all 5,868 released identities. The check includes nested binders and declaration-wide renaming. [Independent statement printer](../formal/lean/audit/NativeProof/StatementPrinter.lean) · [Source and release comparison](../formal/lean/audit/NativeProof/statement_syntax.sh) [Positional identity](../formal/lean/audit/NativeProof/ReceiptIdentity.lean) · [Release and mutation checks](../formal/lean/audit/NativeProof/receipt_identity.sh)

Pruned replay consumes every supplied cut ordinal. A zero, duplicate, out-of-order or unreachable ordinal refuses the receipt. For the observed three-variable goal, the production abstraction renamed the source IDs `1, 2, 3` to `5, 6, 7`. The correspondence check compares both declaration tables and both raw goals. It derives a typed prepared assignment for every original assignment, checks every operand and locates each retained hypothesis in the original list. The same theorem permits reordered declarations and dropped hypotheses. Other preprocessing steps, including newly introduced facts and rewriting opaque subterms, need their own correspondence proofs. [Strict cut replay](../formal/lean/audit/NativeProof/PrunedReceipt.lean) · [Source transfer](../formal/lean/audit/NativeProof/PreparedRenaming.lean) · [Production source and prepared goals](../formal/lean/audit/NativeProof/PreparedRenamingObserved.lean)

The recursive-call audit reads the emitted guard, the ordered keys at the call, the formal binder ID and the raw argument in the measure position. When the original branch reaches a checked subtraction or division, the raw argument evaluates to its arithmetic value and the embedded natural measure strictly decreases. Real emitted examples use `n - 2`, `n - 1` and `n / 2`. Swapping keys, substituting the other call’s operand, removing the guarding bound or changing the divisor to one fails. [Reachable argument theorem](../formal/lean/audit/NativeProof/CountdownArguments.lean) · [Compiled observations](../formal/lean/audit/NativeProof/CountdownOccurrenceObserved.lean)

For the guarded `i32` fixture, the execution proof reads the comparison, branch and assertion in the released Core. It constructs the SSA environment, establishes the argument ranges and the chosen branch facts, then applies the release certificate. For every pair of signed 32-bit inputs the reached assertion evaluates to true, and the other branch executes no assertion. Seven input pairs, including the extrema, exercise the reference interpreter for four Core variants. The remaining compiler proof must cover other programs, statements, effects, loops and calls. [Execution proof](../formal/lean/audit/NativeProof/BranchExecution.lean) · [Release-level theorem](../formal/lean/audit/NativeProof/BranchRelease.lean.in) · [Compiler and interpreter comparison](../formal/lean/audit/NativeProof/branch_execution.sh)

The countdown audit extracts the loop guard, assignment and assertion from the released Core and matches the five original Ukehi statements. Starting at any unsigned 32-bit input, the loop preserves its invariant, can safely subtract one on each back edge and exits with zero. Normal native verification accepted all five obligations. Changing the guard from `> 0` to `> 1`, or the final assertion from `== 0` to `== 1`, reopened the assertion. The reference interpreter covered 15 executions. General preservation for nested loops, early returns and memory effects remains open. [Reusable rule](../formal/lean/audit/NativeProof/LoopExecution.lean) · [Release and execution checks](../formal/lean/audit/NativeProof/loop_execution.sh)

The independent kernel replayed all 217 and 220 closed contextual examples from the signed revisions. Each theorem contains the original proposition under the regenerated definitions and successful replay through the real typed byte decoder. The separate failed-writer family brings this selector-specific coverage to 233/433 and 236/444. The remaining 200 and 208 involve other source hypotheses. [Closed examples and controls](../formal/lean/audit/NativeProof/contextual_closed.sh) · [Concrete decoder theorem](../formal/lean/audit/NativeProof/ContextualClosed.lean)

The contextual proof uses the failed-writer branch at 16 postconditions per signed revision. It follows the equality that binds the Boolean temporary to the writer’s failure field, the branch test and the original writer and buffer supplied to the postcondition. It checks the regenerated `write_state` definition and each selected receipt. All 32 original statements and their altered controls passed independent kernel checking. These cases account for 16 of the 433 and 16 of the 444 contextual certificates respectively. [Guard and receipt theorem](../formal/lean/audit/NativeProof/ContextualReceipt.lean) · [Signed checks](../formal/lean/audit/NativeProof/contextual_receipt.sh)

## Ground evaluation and concrete encoding facts

The `computed`, `grounded` and `concrete_encodings` selectors share Ukehi’s closed evaluator. For the audited typed expression fragment, each successful result agrees with the pinned source meaning. This includes checked integer arithmetic, Euclidean and truncating division with their zero defaults, powers of two, signed and unsigned AND/OR/XOR at widths zero through 64, selected conditionals, scoped scalar lets and integer list operations. The word proof starts from both full signed 128-bit operand representations, applies the actual low mask and signed threshold, and proves the pinned result and range for every input. Separate lemmas cover clipped slices, sequence defaults, canonical long repetitions, finite integer quantifiers, option guards and element bounds. [Closed-term theorem](../formal/lean/audit/NativeProof/GroundTerms.lean) · [Word and range proofs](../formal/lean/audit/NativeProof/GroundWord.lean) · [Sequence and quantifier proofs](../formal/lean/audit/NativeProof/GroundValues.lean)

[Sparse integer buffers](../formal/lean/audit/NativeProof/SparseValues.lean)
model a long replicate as its length, fill and finite lookup function.
The proofs establish ordinary reads and writes, restoration of the fill,
clipped and rebased slices, preservation of the support bound, and
reconstruction by folding updates in any order covering the changed indices.
A fresh index outside the union of two supports witnesses equality of their
fills. The range test checks the fill and every changed cell when the
quantified length matches. The argument uses a length of at least 4,096
and at most 64 non-fill entries. The map operations of the
[ground evaluator](../toolchain/obligations/ob_ground.mkt), its projection path
selection, cache accounting and conversion to and from Ukehi terms remain
trusted. These results concern the abstract sequence model.

The raw-term audit starts from Ukehi binder IDs, constructor tags and explicit carriers. For every well-sorted tree in the fragment and every compatible outer data valuation, a successful reified evaluation has the independently inferred result sort and the same value under lexical source interpretation. The proof covers all 15 infix operators, integer, natural, proposition, Boolean and unit literals, fresh typed lets, all four conditional forms, fixed-width calls and ordinary integer lists of up to 4,095 elements. It checks both arms statically and proves that a dependent conditional’s proof binder cannot capture an outer data value. The closed `computed` rule therefore returns the source proposition’s truth value on this fragment. The audit regenerates the infix and short-circuit tables from [`ob_ground`](../toolchain/obligations/ob_ground.mkt), and its model matches the tracked Lean definitions. The Makoto evaluator gives the same 109 tagged results as the former Rust evaluator, in a table that is identical byte for byte, and the pinned kernel checks them together with 12 original printed expressions. Seven compiled mutations involving scopes, tags, branches, elements or operand order were distinguished with the former Rust evaluator in December 2026. The audit lists eight [changes](../formal/lean/audit/NativeProof/production/ground/changes.tsv) of the Makoto evaluator. No run of them is recorded yet. [Raw constructor transfer](../formal/lean/audit/NativeProof/RawGround.lean) · [Typed reifier](../formal/lean/audit/NativeProof/RawGroundReify.lean) · [Lexical scope and sorts](../formal/lean/audit/NativeProof/RawGroundSort.lean) · [Result-sort preservation](../formal/lean/audit/NativeProof/RawGroundTypes.lean) · [Source extraction and mutation controls](../formal/lean/audit/NativeProof/raw_ground.sh)

The compact-code forward scan records the correct digit for every observed position. Its reverse scan cannot report a length, sign or continuation conflict on a valid encoding with correct observations. Both properties follow from the checked recursive radix declaration. For a proposed value and endpoint, the full original predicate must succeed on the proposed arguments before the evaluator can use uniqueness. This condition handles fixed-width mode as well as compact mode. The audit matches the entire body of `codec_fact` in [`ob_context`](../toolchain/obligations/ob_context.mkt), including the checked accumulator, candidate argument positions and recheck. [Encoding facts](../formal/lean/audit/NativeProof/GroundEncoding.lean) · [Matched source shapes](../formal/lean/audit/NativeProof/runner/reviewed.tsv)

The counts in this paragraph were measured with the former Rust evaluator in December 2026. A complete run with the [Makoto evaluator](../toolchain/obligations/ob_ground.mkt) is not recorded yet. The ordinary audit runs the compiled evaluator, checks 97 original closed terms against their printed source expressions, exercises 9,360 word inputs, compares 1,740 buffer observations with materialized vectors and distinguishes seven independent mutations affecting signs, bitwise operations, division, slices, a quantifier endpoint, a write index and a slice offset. Five further controls change exact examples, for 12 mutations in all. The package audit additionally checks nine original SHA-2, SHA-512, CRC, payload and SIMD propositions against each package’s regenerated declarations, rejects each negated claim in Ukehi, and tests six compact or fixed-width inferences with true and false claims. The original signed package, catalogue revision `cf2f34d` and signed revision `00df9543` all passed. Changing the standard CRC fixture’s result from 10673 to 10672 failed independent checking on each revision. The open implementation boundaries include reification of every typed Ukehi constructor, recursive-call caching and deferred evaluation, the general contextual alias and observation store, speculative option branches, and the caller’s use of those facts when rewriting a sequent. [Compiled source controls](../formal/lean/audit/NativeProof/ground_source.sh) · [Package audit](../formal/lean/audit/NativeProof/ground_package.sh)

### Carrier defaults and fresh option payloads

For every type resolved from a finite dependency-ordered declaration table, a successful bounded ground default equals the `Inhabited` value of the emitted carrier model. The theorem covers unit, Boolean, machine and mathematical integers, refinement aliases, arrays, slices, sequences, options, enums and nested records. Arrays share the list carrier and receive the empty list even when their source length is positive. Refinements use their raw base carrier. Enum declarations require at least one variant and choose the first variant in declaration order. Each record field receives the default of its declared carrier. The proof follows the ground evaluator’s shared field budget and depth check. It discharges the default premise for ordinary list reads and compact repetitions. It also supplies the typed element witness allocated by the records selector when an option is absent, and the actual element when it is present. [Default and read theorems](../formal/lean/audit/NativeProof/CarrierDefaults.lean) · [Declaration resolution and fresh payloads](../formal/lean/audit/NativeProof/CarrierDeclarations.lean)

The audit compiles Ukehi’s unchanged emission, datatype and evaluation APIs. The [observer](../formal/lean/audit/NativeProof/production/declarations.mkt) links the production modules. It checks fifteen closed out-of-range reads, nine under profile 3 and six under profile 4, rejects an empty enum, and compiles and independently replays the emitted Lean modules. A structural encoding relates the default of its nested record directly to the universal theorem, covering both field order and a non-alphabetical enum. Two altered but well-typed instances fail these proofs. Eight changes to those emitted declarations elaborate and are then rejected by their proofs. The [source check](../formal/lean/audit/NativeProof/lowering/carrier_defaults.json) reviews 107 items of the toolchain, most of them in [`ob_datatypes`](../toolchain/obligations/ob_datatypes.mkt) and [`ob_render`](../toolchain/obligations/ob_render.mkt). It rejects nine changes to the semantics and 119 changes to the source shapes, including omitted map or set type dependencies and altered spellings of specification names. Applying the result to every compiled program still requires the general correspondence between validated type-table identities, emitted Lean syntax and the model. [Emission checks](../formal/lean/audit/NativeProof/runner/src/declarations.mkt) · [Emitted declaration fixture](../formal/lean/audit/NativeProof/CarrierFixture.lean.inc)

## Arithmetic prefixes and branch scheduling

The traversal can emit a case when its queue empties, opposite bounds meet,
the difference graph reports a conflict, or a producer-selected or replayed
cut requests an early stop. All four paths send the case’s own signed rows
to the ordinary checker. A proof for arbitrary integer valuations covers
root assignments, gate propagation, row recording, both forked cases and
early termination. At each successful step, a satisfying valuation still
belongs to a pending case or satisfies an emitted matrix. A drained stack
therefore has a covering matrix. [Prefix semantics](../formal/lean/audit/NativeProof/Prefix.lean) · [Stack coverage](../formal/lean/audit/NativeProof/PrefixStack.lean)

The root-assembly proof covers any number of original hypotheses. The lowerer requires the full claim to translate as a proposition. It may omit a whole unsupported premise and must propagate every other error. The lowerer collects retained premises in reverse order, appends nonnegative length facts for actual lists, then appends the false conclusion. Every counterexample satisfies those roots. The prefix theorem preserves it through the successful traversal and through projection to live binder columns. The signed-matrix theorem rules it out when the extracted Makoto program accepts every terminal branch. The shared-graph proof constructs one valuation for the claim, the retained premises and all length facts across the complete sequence of gate insertions. It covers truth of translated scalar expressions and weakening of positive list equality to length equality. Applying it to an executable run assumes that the trace records the production term translations and gate operations, and that omitted storage columns have zero coefficients. The operational scheduler below derives those column facts from the input atoms and binder encounters and consumes the graph directly. Eight changed decisions of [`np_lower`](../toolchain/nativeproof/np_lower.mkt) test the polarities, omission, order and failure boundaries. [Root assembly and projection](../formal/lean/audit/NativeProof/TranslateRoots.lean) · [Shared formula graph](../formal/lean/audit/NativeProof/TranslateGraph.lean) · [Terminal Makoto calls](../formal/lean/audit/NativeProof/TranslateTerminal.lean) · [Source extraction](../formal/lean/audit/NativeProof/lowering/translate_roots.json)

The operational scheduler runs directly from the initial case, ordered roots and graph. It pops changed identifiers from the back, visits each gate and its parents, consumes candidate splits from the front and preserves both case copies. A compiled observer records the ordered queue writes of the actual local Boolean methods for all 810 port assignments and alias cases. The invariant covers the pending stack and previously emitted rows, including rejected local cases, early cuts and arithmetic prefixes. If the scheduler drains successfully, every source counterexample satisfies an emitted matrix. The scheduler preserves each atom’s affine construction through case cloning, negative row rendering and prefix emission. Given the binder encounters and a width that covers their allocated slots, it derives the binder-order permutation and every discarded zero coefficient. Each emitted row, including the empty-success sentinel, retains its value after projection. The source claim follows when the Makoto kernel refutes each projected matrix. The model gives separate outcomes for resource exhaustion and integer overflow. Its observation fuel only bounds the audit. Five matrices emitted by the production module check terminal order and polarity across completed, selected, opposite and difference prefixes. Six changed loop decisions fail the source controls. [Operational scheduler](../formal/lean/audit/NativeProof/Scheduler.lean) · [Storage through the scheduler](../formal/lean/audit/NativeProof/SchedulerStorage.lean) · [Source claim](../formal/lean/audit/NativeProof/SchedulerGoal.lean) · [Concrete cases](../formal/lean/audit/NativeProof/SchedulerCases.lean) · [Source and queue extraction](../formal/lean/audit/NativeProof/runner/src/worklist.mkt)

The [harness](../formal/lean/audit/NativeProof/runner/prefix.sh) compiles the production
case traversal [`np_expand`](../toolchain/nativeproof/np_expand.mkt) and the complete
difference-constraint detector [`np_prefix`](../toolchain/nativeproof/np_prefix.mkt) with
appended cases. A restricted source match extracts
the polarity, complement and destination of each prefix exit and fixes the
remaining traversal syntax. Kernel-checked examples use the actual emitted
matrices. Altered sources reverse the recorded polarity, change the integer
complement, drop a cut, truncate the gcd constant and report a negative
cycle prematurely. The last case still emits a satisfiable matrix. Separate
proofs cover gcd normalization, the signed 128-bit edge case, binder-order
permutation and dropping columns with zero coefficients. Applying the operational theorem to an arbitrary compiled run still assumes faithful input term and graph identities, binder encounter order, affine construction of the input atom rows, the semantics of Makoto vectors and integers, and agreement with the observed control decisions of the numeric prefix hints. Coverage holds for every Boolean answer supplied by those hints.
[Source check](../formal/lean/audit/NativeProof/observer/README.md) · [Compiled cases](../formal/lean/audit/NativeProof/production/expansion.mkt.in)

## Unsigned Norito prefixes

The audit exports the actual Ukehi declarations after the production code
recognizes the four radix recurrences and the compact prefix wrapper. For
any list of integers, the source predicate checks every element's byte
domain and each position it reads. A successful base-128 encoding identifies
both a unique value and its minimum width. The comparison of a marked prefix
with the shortest encoding proves that the prefix is shorter, that the next
byte is positive after a continuation and that it equals one under the
selector's upper bound. The converse proofs build the encoding after an
in-range terminal write or after combining the marked prefix with its final
byte using the real unsigned mask, shift and bitwise OR. The fixed-width
and compact branches determine a unique endpoint and value. Both preserve a
true prefix when bytes outside its half-open interval change and both lists
meet the source length and whole-byte-domain requirements. The
parameterized marked recurrence also gives the digit at any valid position
in decimal. [Radix induction](../formal/lean/audit/NativeProof/Radix.lean) · [Norito declaration proofs](../formal/lean/audit/NativeProof/NoritoRadix.lean.inc)

The driver checks the complete regenerated definitions and replays the
theorems independently. Changing the continuation marker, width increment,
recursive marked quotient, fixed-width read position or fixed-width endpoint
still yields well-typed declarations and loses the corresponding theorem. The optional package audit
also checks the live recognizers before exporting both pinned source versions.
[Source audit driver](../formal/lean/audit/NativeProof/norito_radix.sh)

A separate audit extracts the expression builders and checks the remaining
matcher control flow against the source of [`np_radix`](../toolchain/nativeproof/np_radix.mkt). For every successful match in
the typed syntax, it derives the recurrence from its declaration equation
for arbitrary qualified function names, fresh parameter identifiers and
argument values. The marked predicate can impose extra domain conjuncts.
Its successful applications determine the marked digits. The shortest-word
matcher validates both directions, including the whole byte domain and cursor
bounds. The proofs give the exact power and width recurrences, read positions,
terminal digit and reconstruction for every accepted literal radix.
[Extracted classifiers](../formal/lean/audit/NativeProof/lowering/radix_rules.json) ·
[Declaration correspondence](../formal/lean/audit/NativeProof/RadixDeclaration.lean)

Ukehi's raw codec matcher permits other element intervals. Its bounded
normalizer checks the scope of integer aliases and conditional proof binders
before accepting a cursor test. A successful normalization computes the
original range predicate for every environment. The extracted raw codec and
wrapper shapes give uniqueness for any accepted radix, fixed width and
pure fixed-reader function. Eight changes to the source matchers lose the corresponding kernel proofs.
The correspondence uses the typed Ukehi constructors and the admitted
function's defining equation.
[Raw matching rules](../formal/lean/audit/NativeProof/lowering/radix_codec_rules.json) ·
[Cursor normalization](../formal/lean/audit/NativeProof/RadixRangeWalk.lean) ·
[Raw predicate and wrapper](../formal/lean/audit/NativeProof/RadixCodec.lean)

### Publication in the declaration's binder environment

The publication audit enumerates every admitted power, width, marked-digit
and shortest-word declaration in a package. It reifies the tree returned by
the actual observed-body matcher on fresh arguments. A single interpretation
maps named calls to the emitted functions and extra marked-domain conjuncts
to propositions over their in-scope inputs. Lean checks the classifier again,
unfolds the emitted declaration's own equation and proves its `Publishes`
theorem for every binder valuation. This supplies the input to the general
radix theorems directly. [Publication audit](../formal/lean/audit/NativeProof/radix_publication.sh) · [Observed expression export](../formal/lean/audit/NativeProof/production/radix.mkt)

The signed and catalogue Norito revisions each supplied four such publication
theorems. A renamed decimal package with an extra marked-domain requirement
also supplied all four. Swapping the two integer arguments of the power
function, changing an additional marked guard or replacing the emitted
off-domain zero with one loses publication while preserving the syntax
classifier's verdict. Another theorem connects the printer's parameter order,
the stored formals and their pairing with fresh observed arguments for
arbitrary scoped expressions. It assumes the printer's rendering trace.
The per-package publication check compares the complete concrete body.
The audit still trusts the translation from Makoto source into those
declarations. [Binder interpretation](../formal/lean/audit/NativeProof/RadixBinding.lean) · [Source-order checks](../formal/lean/audit/NativeProof/lowering/radix_binders.json)

## Application-level frame footprints

The finite-read theorem covers pure expressions built from length, recorded
integer indices, complete element-domain tests, conditionals and bounded
universals. The same-position fold theorem uses induction on the interval
length. Its body can depend on the absolute start and end, provided a read of
the final byte or a recursive call appears only where the end differs from the
start. Both lists must satisfy every recorded whole-list domain. Separate
lemmas justify choosing a proven recurrence branch, substituting an earlier
call equation and applying the signed integer complement identity.
[Footprint and recurrence proofs](../formal/lean/audit/NativeProof/FrameFootprint.lean) · [Production interval matcher](../toolchain/obligations/ob_footprint.mkt)

A compiler-backed test compares the footprint inferred from actual Makoto
source with independent ground evaluation of the emitted definitions. It
exercises shifted input arrays of different lengths, a changed final byte,
an invalid element outside the slice, a position-dependent seed, a fixed
out-of-window index and a base case that reads an arbitrary byte.
[Footprint cases](../toolchain/nativeproof/cases/footprints.cases)

The optional Norito audit regenerates the selected package’s declarations,
checks that the matcher admits its shifted checksum and its same-position
arbitrary-seed variant, then proves both results for all valid input slices.
The independent kernel checks the complete step equations. Moving the read
to the exclusive end or setting the recursive seed to zero produces a
well-formed declaration whose required step equation fails. This establishes
the source transfer for these declarations. The correspondence
between arbitrary executions of the [matcher](../toolchain/obligations/ob_footprint.mkt) and the Lean footprint algebra
remains open. [Norito source theorem](../formal/lean/audit/NativeProof/FrameChecksum.lean.inc) · [Audit driver](../formal/lean/audit/NativeProof/frame_checksum.sh)

## Replaying a production lowering trace

For literals, negation, conjunction, disjunction, equivalence and implication, the independent traversal proof constructs the graph from the expression and its existing input roots. Each child can allocate or reuse nodes. Every earlier root retains its meaning for every valuation, and the returned root denotes the original expression. An input reference must exist before traversal starts. Given a matching plan and satisfied original premises, checked contradiction certificates for every branch of the negated result establish the original expression. [Boolean traversal and certificate replay](../formal/lean/audit/NativeProof/BooleanTraversal.lean)

The audit runs 16 Ukehi terms through the production lowerer [`np_lower`](../toolchain/nativeproof/np_lower.mkt) and compares every stored node and returned index with the Lean computation. Its six controls change child visit order, repeat an operand, replace disjunction with conjunction, drop negation, reverse an implication or negate its antecedent too early. The module visits both operands before it allocates the negation. The theorem covers arbitrary expressions in this fragment. The compiled comparisons exercise the recorded fixtures with free propositions already allocated. [Production comparison and mutation controls](../formal/lean/audit/NativeProof/observer/README.md)

The optional audit adapter passes canonical certificate bytes back through Kamotsu's native verifier. It records the actual formula vertices, signed requirements, dense column order and terminal matrices. The adapter also writes the bytes of the arithmetic checker that it compared with the audited digest and loaded, and captures each call’s typed word arrays and column count just before execution. For the arithmetic congruence procedure it also records the canonical expression at each vertex, backward edges, class representatives and the allocation of integer columns. The adapter is a separate Makoto program, built from copies of the checker's modules with recording added at named places. The release and public certificate formats use their ordinary code paths. [Replay observer](../toolchain/nativeproof/observe/main.mkt) · [Places that record](../toolchain/nativeproof/observe/hooks.txt) · [Independent trace checker](../formal/lean/audit/NativeProof/dag_witness.sh)

For each Boolean graph, the checker proves that every valuation satisfying the requirements satisfies at least one emitted branch. This proof treats the inequality atoms as independent propositions. Separate proofs connect each required source hypothesis, each length fact and the negated conclusion to their own graph vertices. Each observed argument word, selected multiplier and column count must agree with the signed matrix. Evaluating the live program on those observed arguments must return true. The resulting theorem quantifies over all source assignments and has the exact regenerated Ukehi proposition.

For a supported arithmetic congruence trace, the checker interprets each integer column at the actual expression of its selected representative. It checks the selected class equalities and reconstructs each output row independently using at most two normalized premises, including the negated claim. A source transfer proof must then justify the normalized goal from the original one. For a literal Euclidean quotient it instantiates the new coordinate with the source quotient and checks the guard rows. For an observed unary integer countdown it proposes guarded recursive calls as coordinate values and checks their defining equations in Ukehi's emitted definitions. A maintainer may supply a Lean transfer proof for a different shape. Each transfer receives its own kernel and axiom checks.

The regression cases cover a fully released two-branch inequality proof, equivalence over a Boolean argument, nonrecursive definition expansion, quotient and remainder at a positive literal, and a guarded recursive application. The contextual and recursive cases request their selector explicitly. The direct release uses the selector recorded in its Ofuda. Negative controls remove a Boolean sibling, perturb a merged integer expression, flip a transported coefficient’s sign and erase positive weights. These cases passed with the former Rust compiler in December 2026. A complete run with the Makoto toolchain is not recorded yet. [Regression cases](../formal/lean/audit/NativeProof/dag_cases.sh)

This is translation validation for the audited traces. The formal statement for an arbitrary production execution of every lowering and recursive admission rule remains open. The congruence replay currently supports one arithmetic continuation per recorded class terminal, at most 14 normalized assumptions including the negated claim, 32 rows and 1,024 vertices. The generated matrix reductions use the concrete path budget described above.

For a pointwise loop, the native checker compares shared expressions from the previous prefix, the store and the conclusion. The store theorem proves the extended prefix for every integer list and index using the pinned prelude's `get` and `update`. The expression-ID proof shows that cache hits and successful insertions preserve values, including older IDs held by SSA aliases. It covers ordered operands and application arguments, nearest lexical bindings and the replacement of an SSA variable under a true equality. Starting with an empty node map, its proof constructs a value table for every probe valuation. Two expressions assigned the same ID under the common probe therefore agree for every integer index. The store theorem applies this result directly to the previous and updated lists. For the supported pure expression fragment, successful one-step substitution preserves the original declaration’s meaning. It installs the complete caller arguments under the declaration formals, evaluates each lexical let in its enclosing scope, and preserves a copied conditional’s condition and both branches. A proof-dependent branch is eligible for erasure only if copying succeeds with its proof binder forbidden. The expression-ID theorem therefore needs an equation for the original declaration. [Substitution and application theorem](../formal/lean/audit/NativeProof/PointwiseCopy.lean) · [Ukehi traversal](../formal/lean/audit/NativeProof/lowering/pointwise_copy.json) The source correspondence represents distinct atom and operator tags of [`np_pointwise`](../toolchain/nativeproof/np_pointwise.mkt) by distinct abstract labels. It relies on the comparison and the table operations of [`np_map`](../toolchain/nativeproof/np_map.mkt), and on the extractor’s interpretation of the raw Ukehi term variants. [Interning and probe theorem](../formal/lean/audit/NativeProof/PointwiseIds.lean) · [Source extraction and mutation controls](../formal/lean/audit/NativeProof/lowering/pointwise_ids.json) Seven changed store guards and six changes to expression allocation, argument order or binder lookup break their respective proofs. The compiled regression also changes specifications, store positions, inputs, loop increments and stored values. [Production rule](../toolchain/nativeproof/np_pointwise.mkt) · [Store theorem](../formal/lean/audit/NativeProof/PointwiseStore.lean)

The mixing publication audit builds the scalar and pair packages from the shipped benchmark generator, reads the equation that the [obligation generator](../toolchain/obligations/ob_bodies.mkt) publishes for fresh parameters, independently reifies the output, and checks it against the actual emitted declarations. For every integer word and mask, the declared `mix_word` applies four copies of the observed `mix_round` to their 64-bit XOR. The check relates each successful expression-ID lookup, under the supplied integer argument values, directly to the published function result. A separate recursive declaration exercises Ukehi’s actual precondition guard, local let, recursive call and off-domain default on arbitrary inputs. The current pointwise checker refuses conditional expressions during value numbering. The guarded fixture qualifies the Ukehi substitution and publication step. Six controlled changes of [`ob_copy`](../toolchain/obligations/ob_copy.mkt) invalidate the substitution proof. For both benchmarks, changing a multiplier or removing a round also produces a kernel-checked counterexample. Changing the companion declaration’s guard or default gives distinct counterexamples. General source-to-Ukehi elaboration and declaration publication for other packages remain separate obligations. [Compiled observer](../formal/lean/audit/NativeProof/production/equations.mkt) · [Publication audit](../formal/lean/audit/NativeProof/pointwise_publication.sh)

The parallel dispatch audit extracts the grain rule and the emitted call from the C generator, then the C worker selector, quotient, remainder, callback arguments and scalar fallback. The grain fits a 64-bit word and is positive. On Apple targets the dispatcher submits four to 32 chunks. Each callback’s 64-bit offset and count agree with the mathematical partition. The operating system chooses how many threads execute the callbacks. Every complete callback schedule visits every scalar index exactly once. When each checked scalar step produces its specified output under the independence guard, the proof transfers that result to any worker order and preserves the modeled store outside the mapped index range. The compiled C harness uses reverse callback order and checks the scalar fallback, threshold, clamp, remainders and the largest unsigned count. Changes to the grain threshold, worker threshold, clamp, remainder, callback argument order and fallback count break qualification. The source lift, C arithmetic model, pointer validity and the system dispatcher's synchronous completion and callback contract remain trusted. [Dispatch theorem](../formal/lean/audit/ParallelDispatch.lean) · [Source extraction and mutations](../formal/lean/audit/parallel_dispatch.sh)

For the scalar and paired mixing loops, a second audit takes the release C actually emitted by the public compiler. It checks the caller’s slice bounds, the byte-count overflow check and the distance from the destination to each input. On a 64-bit flat-address target with aligned, live word arrays, Lean proves that passing those guards establishes independence across iterations. Removing the second input check or treating the element count as a byte count admits displaced overlap. Both alterations fail the Lean audit and the compiled C controls. Pointer provenance and the operating system’s synchronous dispatch semantics remain assumptions. [Emitted guard audit](../formal/lean/audit/parallel_guards.sh) · [Independence proof](../formal/lean/audit/ParallelGuards.lean)

For two captured shift counts, the audit extracts the bounds, argument slots and masks from an ordinary checked map that shifts right, left and right again. At each supported width (8, 16, 32 and 64 bits), Lean proves the emitted plan agrees with the scalar choice and value for all possible words and both 32-bit counts. The compiled C probes exercise the fault path at each width. Removing the second guard, swapping the count slots or narrowing a mask produces a counterexample. [Guard and arithmetic proof](../formal/lean/audit/ParallelShiftGuards.lean) · [Emitted C and controls](../formal/lean/audit/parallel_shift_guards.sh)

For the scalar-seed and paired-input mixing loops, the audit reads every instruction in the emitted callback, from the pointer setup through the last store. It compares ordinary and release callbacks byte for byte. Independent replay establishes that each of the eight interleaved stores and the scalar tail store has the value of the regenerated `mix_word` declaration for arbitrary 64-bit inputs. This holds both for the fixed-shift benchmark and for every runtime count from 0 through 63. Given the checked independence condition, committing those stores yields the same value at every memory address as the original sequential iterations, including when an input is mapped in place. Controls change a multiplier, read a neighboring key, store an earlier tail value, narrow a runtime mask and pass the wrong captured argument. The C-to-Lean translation of this instruction subset and the host C compiler remain trusted. [Emitted arithmetic and controls](../formal/lean/audit/parallel_lanes.sh) · [Runtime shift proof](../formal/lean/audit/ParallelRuntimeMixLanes.lean) · [Store and index proofs](../formal/lean/audit/ParallelMixMemory.lean)

The record normalizer emits congruence facts for two observed opaque calls. The independent proof shows that every retained guard list covers every differing argument for the same function and arity, even when the work limit suppresses a fact. Under any interpretation of the function, equality of the retained arguments therefore entails equality of the call results. Removing the head check, arity check or partial-result discard, or reversing the argument filter, breaks the proof. [Source decisions](../formal/lean/audit/NativeProof/lowering/record_calls.json) · [Guard completeness and congruence](../formal/lean/audit/NativeProof/RecordCall.lean)

For a read from a literal list, the checker narrows the possible indices using their signed lower and upper bounds and combines the corresponding cell intervals. For every integer index the resulting interval contains the prelude’s actual read, including its zero default outside the list. The proof covers unknown endpoints and overflow when forming the exclusive upper bound. Discarding the first possible cell, omitting the last one, or dropping the default at the list length each breaks the proof. [Extracted slice bounds](../formal/lean/audit/NativeProof/lowering/list_bounds.json) · [Literal read theorem](../formal/lean/audit/NativeProof/IntervalRead.lean)

The interval verdict proof covers known hypotheses, conjunction, disjunction, reflexivity, all six integer comparisons, and successive rounds of learning from true comparison facts. Each successful modeled verdict entails its claim for every valuation consistent with its operand enclosures. Five changed decisions of [`np_ranges`](../toolchain/nativeproof/np_ranges.mkt) break the proof, including accepting inequality on equal operands, accepting an equality from a singleton bound on the left alone, and returning success when all rounds are exhausted. The range analysis still needs full correspondence for constructing enclosures of every supported Ukehi term. [Source decisions](../formal/lean/audit/NativeProof/lowering/range_rules.json) · [Acceptance theorem](../formal/lean/audit/NativeProof/IntervalVerdict.lean)

The guarded sum recognizer admits a list function with a zero default outside the unsigned 64-bit element domain. The independent proof constructs its unique solution and derives the exact subtraction and addition used by the native update rule for every in-bounds index. Lean also proves this rule for the actual Ukehi ledger declaration. The [golden test](../toolchain/obligations/check.sh) of the obligation generator regenerates the declaration and checks its complete bytes. Changing the default, empty case, recursive prefix, addition or update arithmetic breaks the proof. [Recognized equation and live fixture check](../formal/lean/audit/NativeProof/lowering/guarded_sum.json) · [Generic guarded sum proof](../formal/lean/audit/NativeProof/GuardedSum.lean)

Ukehi emits the same lexicographic decrease formula for specification self-calls, recursive function calls and loop back edges. At every fixed arity, its exact disjunction and conjunction folds entail a decrease in a well-founded tuple of natural ranks. The theorem covers arbitrary signed component values, even when the chosen component moves from zero to a negative integer. Four mutations omit earlier equalities, weaken either bound, or accept an empty tuple. Each breaks the independent proof. [Decrease-claim lift](../formal/lean/audit/NativeProof/lowering/descent_goal.json) · [Well-foundedness proof](../formal/lean/audit/NativeProof/Measure.lean)

The runtime checks for loop back edges and recursive calls both compare the first differing component of two signed measure vectors. For arbitrary inputs, including different vector lengths, these two checks agree with the exact formula Ukehi emits. The independent proof rejects changes to the old and new argument order, first-difference test, component order, sign guard or empty-vector outcome. [Runtime comparison](../formal/lean/audit/NativeProof/lowering/runtime_measure.json) · [Equivalence theorem](../formal/lean/audit/NativeProof/RuntimeMeasure.lean)

For loops, Ukehi emits ordered obligations at entry and on the back edge, checks a decreasing measure on normal iterations, and adds a false guard on normal exit. Given faithful evaluation of the head and body blocks and their cut-state facts, the checked clauses imply termination and the reported exit facts for arbitrarily many iterations. The theorem also covers an early return from either block. Moving an invariant into its own assumptions, reversing the rank or changing either guard breaks the proof. [Source extraction](../formal/lean/audit/NativeProof/lowering/loop_goals.json) · [Termination and exit theorem](../formal/lean/audit/NativeProof/LoopGoal.lean)

For conditional branches, the proof checks the polarity of both tests. After a normal return from one exclusive branch, its facts satisfy the disjunction of surviving guards, every guarded fact learned within either branch, and the equations for initialized locals at the join. A plain assertion uses the incoming facts for its own proof before it can become a premise for later statements. Nine changes to these decisions of [`ob_exec`](../toolchain/obligations/ob_exec.mkt) each break the check. The result assumes the chosen branch’s facts hold at exit. [Source extraction](../formal/lean/audit/NativeProof/lowering/branch_goals.json) · [Assertion and join proofs](../formal/lean/audit/NativeProof/BranchGoal.lean)

Ukehi’s item rules produce goal drafts. For arbitrary lists of drafts, including repeated goals and equal site keys, the [inventory proof](../formal/lean/audit/NativeProof/GoalInventory.lean) preserves every occurrence through the per-item sort. The proof follows the per-item counter for each site and class through registration. Success preserves the original payloads and gives them pairwise distinct IDs, even if two candidate labels would collide. Each ID reaches the statement and digest functions with its original ordered binders, hypotheses and claim. The theorem starts at drafts returned by each item rule and takes the renderer and digest function as parameters.

The [inventory audit](../formal/lean/audit/NativeProof/lowering/goal_inventory.json) rejects ten changes to traversal or duplicate handling. It also pins the reviewed text of [`ob_items`](../toolchain/obligations/ob_items.mkt) for item collection and function dispatch, including the rules gate, checked cases, and selection of symbolic models outside tests. Eight more controls change those decisions or drop drafts. The source comparison detects changes to the reviewed code. Proving that every item rule produces the required drafts remains open.

The countdown audit pairs the emitted recursive traversal with its guard and call records in order. Complete consumption preserves call identifiers, their sequence and the number of occurrences. On a source-reachable branch, direct integer comparisons, bounded literals and lengths of integer-sequence formals give the signed facts carried to the recursive call, including conjunctions and negations. A compiled two-call function exercises its off-domain branch and both call sites. The nondecreasing edit fails normal admission, and missing or reordered observations fail replay. The general theorem takes projected records as input. Its remaining source boundaries include the observation of arbitrary production runs, arithmetic and alias keys, the value of each recursive argument and the admitted domain and return equations. [Typed guard keys](../formal/lean/audit/NativeProof/CountdownGuardKeys.lean) · [Occurrence proof](../formal/lean/audit/NativeProof/CountdownOccurrences.lean) · [Compiler fixture](../formal/lean/audit/NativeProof/runner/countdown.sh)

## Open correspondence obligations

| Boundary | Current result | Remaining obligation |
| --- | --- | --- |
| Makoto frontend and Core serialization | The production verifier pins the entire canonical program. An independent typed traversal of the installed interpreter and Lean's independent decoder agree on the entry and all four reachable functions. The signed matrix theorem applies directly to the observed program. | The concrete observation depends on the compiler seed, the C compiler, the typed traversal and the provenance of the build. General frontend parsing, elaboration, validation and serialization of arbitrary Makoto programs remain open. Release pinning relies on SHA-256 collision resistance. |
| Interpreter values, places and straight-line execution | Every rvalue in the four bodies is executable with an erasure proof, including array/repeat, division, shifts and masks. Slot and projected loads, writes and bounds checks agree. | Establish the formal correctness of the restricted extraction from [`int_exec`](../toolchain/interp/int_exec.mkt) and [`int_heap`](../toolchain/interp/int_heap.mkt) and its assumptions about casts, primitive arithmetic, vectors, indexing and copies of heap blocks. |
| Interpreter control and calls | The executable model computes successful traces, including nested calls, mutable restoration, statement/loop steps, call depth, argument checks and result extraction. Universal acceptance implies a true return of the independent Core evaluator. | Prove a full refinement from the operational semantics of Makoto or the compiled interpreter to this source-matched executable model. The audit currently collapses distinct rejected outcomes. |
| Signed arithmetic bridge | The source-derived call construction proves dimensions, resource bounds, zero-weight omission, exact signed words and weights for every input that dispatches. Acceptance in the executable host and typed interpreter model refutes all satisfying assignments of the original rows. | Relate the production binary to this source-matched extraction. The source lift from [`np_kernel`](../toolchain/nativeproof/np_kernel.mkt) assumes the semantics of Makoto integers, slices and vectors, as the Makoto front end and the C emitter compile them. |
| Serialized evidence and replay | Every encodable certificate with 32-byte digests round-trips uniquely through the independent byte reader. Acceptance through any decoder transfers to that reader for the same original goal and kernel dispatch. The former Rust reader and the independent reader agreed on all 5,868 archived witness objects and 110 boundary and malformed cases in December 2026. The [Makoto decoder](../toolchain/nativeproof/np_cert.mkt) and the independent reader agree on 1,405 accepted and refused byte strings. The independent encoder matches 198 encodings. The dispatcher gives the expected outcome and calls for 1,393 inputs over 51 selectors. | The [writer theorem](../formal/lean/audit/NativeProof/CertificateWriter.lean) relates the lifted source of the `np_cert` writer to the modeled byte writer for every typed certificate, when no reservation of memory is refused. The lift and the compiled execution of that writer are not proved. A replay of the 5,868 archived objects with the Makoto modules is missing. Source implications for the selected goal transformations and the compiled dispatch remain open. [Byte-level proof](../formal/lean/audit/NativeProof/EvidenceRoundtrip.lean) |
| Emitted carrier defaults | For arbitrary resolved declaration tables, successful ground defaults agree with the emitted instance model. Option payload witnesses, enum ranges, field projections and out-of-range list reads follow. A nested record connects these facts to actual generated declarations. | Establish general refinement of the datatype table and printer in [`ob_datatypes`](../toolchain/obligations/ob_datatypes.mkt) and [`ob_render`](../toolchain/obligations/ob_render.mkt) for arbitrary inputs and the remaining environment, scoping and conditional rules of the records selector. |
| Source assumption inventory | Ordered occurrences survive modeled 0.1 lowering under any site numbering. The modeled gate checks emptiness. Declared axioms and assumptions in arbitrary nested Core trees preclude admission. | Prove that the parser, declaration pairing, operand selection and site assignment of `toolchain/syntax` and `toolchain/front` implement the projection for arbitrary programs. Connect rendered statements to the original expressions. |
| Formula construction and traversal | Typed scalar lowering and indexed gate construction preserve source valuations. Structural interning maintains the actual cache-to-node association and constructs each insertion witness. Source-matched root assembly, propagation, forks, arithmetic prefix exits and signed row rendering preserve every counterexample in the audited schedule model. Terminal acceptance for all projected branches proves the complete claim under its original hypotheses. Kernel checks cover gcd normalization, column permutation and actual emitted prefixes. | Connect each successful recursion of the production Ukehi term lowerer to its typed expression, graph-node requests, affine atom constructions and binder encounters. Tie the vector and table operations of [`np_lower`](../toolchain/nativeproof/np_lower.mkt) and [`np_expand`](../toolchain/nativeproof/np_expand.mkt) and the numeric-hint observations to the operational model for arbitrary compiled runs. |
| Contextual theory and recursive admission | Arithmetic, list and derivation-tree lemmas, typed ground evaluation, concrete encoding facts and selected contextual and recursive source transfers have independent proofs. | Prove all selector-specific rewrites and their coordination, variable capture, emitted definitions and obligations, descent recognition, recursive domain/return rules and their composition with canonical source-to-Ukehi semantics before the lifted radix recognizers. |
| Build and target | The sources, interpreter version and exact kernel body are bound for these audit runs. Independent ARM64 qualification has separate artifacts. | Connect the source-level results to the general behavior of the compiled toolchain. This includes the Makoto front end, the C emitter, the C compiler, the compiler seed, the runtime primitives, operating-system boundaries and all relevant generated ARM64 code. [Target inventory](arm64-qualification-inventory.md) |

The outer statement renderer in [`ob_term`](../toolchain/obligations/ob_term.mkt) and the independent frame agree for any ordered binders, premises and claim, including early failure of an individual rendering call. Twelve changed source rules failed the proof. The extractor of the former Rust renderer also rejected two edits that discarded errors. The Makoto renderer keeps a failure in the printer and tests it once at the end, and the digest of its text covers this test. The theorem assumes correspondence of the individual rendering calls. [Outer layout and effect order](../formal/lean/audit/NativeProof/StatementFrame.lean)

The independent statement printer reconstructed all 5,868 original statements, which the former Rust program had printed for the nine releases in December 2026. Together, the nine release inventories used 24 of the 31 term constructors. Six further fixtures cover all 31 constructors, all seven carriers, all 15 infix operators, all five pattern forms and the three binder spelling conventions. Six unbound fixtures and ten spelling, scope and expression controls exercise failure paths and distinguish changed operands. The binder proof establishes freshness, innermost resolution and scope restoration for arbitrary scopes in the independent model. [Binder proofs](../formal/lean/audit/NativeProof/StatementBindings.lean) · [Printer controls](../toolchain/nativeproof/observe/po_printer.mkt)

For every carrier and all 15 infix operators, the independent printer agrees with the spelling, qualification and parenthesization rules extracted from [`ob_term`](../toolchain/obligations/ob_term.mkt). The theorem covers arbitrary nesting, module names and type names. Twelve changes break the proof, among them the integer type, nested option parentheses, atomicity, the qualified name and the implication symbol. The certificate object proof establishes the exact UTF-8 field order for any map enumeration and omission of empty optional fields. Complete canonical objects are prefix-free. Appending arbitrary bytes to an encodable certificate precludes acceptance through every decoder. [Carrier and operator proof](../formal/lean/audit/NativeProof/StatementCarriers.lean) · [Field order](../formal/lean/audit/NativeProof/EvidenceObjectOrder.lean) · [Prefix theorem](../formal/lean/audit/NativeProof/EvidenceRoundtrip.lean)

The compiled [canonical string writer](../toolchain/obligations/ob_goals.mkt) of the toolchain produced the expected fragment for every Unicode scalar value. It preserved the existing buffer and string delimiters in all 1,112,064 cases. The kernel proof lifts those fragments through the writer’s ordered append loop to every input string. The independent bounded reader recovers the same string and unconsumed tail. Nine [changed writers](../formal/lean/audit/NativeProof/production/strings.tsv) were refused, among them changes to the tab escape, the hexadecimal case and the upper control boundary. [Compiled character audit](../formal/lean/audit/NativeProof/canonical_strings.sh) · [Arbitrary-string theorem](../formal/lean/audit/NativeProof/CanonicalStrings.lean)

The type-domain proof identifies the emitted signed and unsigned bounds with the integers representable by a machine word. The integer quantifier over a sequence covers exactly its elements, the array guard adds the precise length, and the slice guard adds its maximum permitted length. Every list of typed bytes therefore satisfies the implicit `Seq<u8>` premise at the word and quotient sites. The signed inventories’ regenerated parameter domains and typed off-domain results were checked for all 26 and 27 declarations. [Type-domain theorem](../formal/lean/audit/NativeProof/CoreTypeDomain.lean) · [Core type decoding](../formal/lean/audit/NativeProof/emitted_domains/src/types.mkt)

For `frame::word`, the audit reads the canonical Core library artifact from the signed release. At Core slot 52 on the older revision and 54 on the newer one it connects the scoped recursive operand, input domain, shift and byte-read bounds, default, return equation and termination statement. Four source changes give concrete counterexamples in each revision. The complete Core projection extends the comparison to every recursive declaration on both signed revisions. It proves equality of the whole return expression for every recursive callback, uniqueness under the checked equations, and the callee domain and rank at all 27 and 28 call sites. A companion audit derives every emitted nonrecursive return equation from the signed Core, including all 12 functions reachable from recursive declarations on each revision. All 57 and 59 equations passed kernel replay for arbitrary arguments. Three altered source constants change the return value on concrete inputs. Calls resolve to the authenticated function table and each primitive uses the pinned prelude. [Nonrecursive specifications](../formal/lean/audit/NativeProof/nonrecursive_core.sh) General correspondence for future programs remains open. [Complete Core audit](../formal/lean/audit/NativeProof/recursive_core.sh) [Scoped argument proof](../formal/lean/audit/NativeProof/ScopedWordCore.lean) · [Signed Core audit](../formal/lean/audit/NativeProof/scoped_word.sh)

The imperative writer model follows the schema of a certificate through optional field omission, UTF-8 key sorting, strings, signed numeric payloads, row formatting and the byte cap. For any enumeration of the actual typed fields it returns precisely the modeled canonical bytes or refuses on the same condition. This removes a mathematical assumption about the writer in receipt replay. For the derived Rust writer of revision `48cecfbf` a proof related all ten certificate fields, all 51 selectors and all 18 step representations to that byte writer, including arbitrary nested lengths, nonrepresentable weights and optional omissions. For every typed certificate its output was the canonical byte sequence. The comparison used the derive expansion and 29 compiled cases, including all signed 16-bit values and the byte-cap boundary, and detected thirteen mutations. This result is a record of that revision. Its audit was removed together with the Rust writer. [Theorem about the Rust writer](../formal/lean/audit/NativeProof/SerdeCertificate.lean)

The toolchain now writes and reads certificates in [`np_cert`](../toolchain/nativeproof/np_cert.mkt). Three comparisons stand behind this module. Its decoder and the independent typed reader agree on 1,405 accepted and refused byte strings, and the independent encoder in Lean matches 198 encodings. The dispatcher gives the expected outcome and calls for 1,393 inputs over all 51 selectors. Its string writer agrees with the reviewed table on all 1,112,064 Unicode scalars. These are finite comparisons. The [writer theorem](../formal/lean/audit/NativeProof/CertificateWriter.lean) covers every typed certificate. It states that the writer, lifted from the source of `np_cert` and its helpers, returns the bytes of the independent encoder. It assumes that every reservation of memory succeeds and that the text fields and the list of steps are shorter than 2^64. The [decoder theorem](../formal/lean/audit/NativeProof/CertificateReader.lean) states that every record the lifted decoder accepts is the record of a typed certificate. It also assumes that the JSON parser returns valid UTF-8 strings and distinct keys, which the audit tests with 15 texts and three changed parsers. No theorem states that every canonical text is accepted. The [audit](../formal/lean/audit/NativeProof/certificate_writer.sh) regenerates the lifted model and compares it with the tracked one. The lift, the C emitter and the C compiler remain implementation assumptions. [Reader comparison](../formal/lean/audit/NativeProof/evidence_read.sh) · [Encodings and dispatch](../formal/lean/audit/NativeProof/evidence_decoder.sh) · [String writer](../formal/lean/audit/NativeProof/canonical_strings.sh) · [Canonical writer and concrete decoder](../formal/lean/audit/NativeProof/CanonicalCertificate.lean)

The source-matched conjunction and disjunction builders have the expected semantics for empty, singleton and arbitrary lists. Erasing a syntactic `True` retains the other conditions. The guarded implication and quantifier enforce all guards at the same bound value. The extract covers the functions of [`ob_term`](../toolchain/obligations/ob_term.mkt) used in type well-formedness, example, assertion and branch construction. It assumes the interpretation of each component term. Five changes to identity, filtering, implication order or erasure break the proof. [Term builders](../toolchain/obligations/ob_term.mkt) · [Checked theorems](../formal/lean/audit/NativeProof/GoalConnectives.lean)

The [well-formedness extractor](../formal/lean/audit/NativeProof/lowering/well_formed_types.json) reads the `wf` branches of [`ob_render`](../toolchain/obligations/ob_render.mkt) and the width, sign and integer bound functions of [`core_types`](../toolchain/image/core_types.mkt). The [domain theorem](../formal/lean/audit/NativeProof/WellFormedDomain.lean) identifies each of the eleven integer domains with the representable bit patterns, including signed and unsigned 128-bit words. It relates quantified indices to stored elements for arrays, sequences, slices and vectors. It checks the vector capacity, erased wrappers, options, refinements, record projections and the payloads of the active enum variant.

The theorem takes the result of `wide_slices(p)` as an input. It covers the original byte and non-byte slice limits and the extended limit of 2⁶⁴ − 1. The program classification, name resolution, discriminant tests, projections and source refinements remain premises. The theorem only applies to successfully expanded type shapes. Recursive expansion failures and rejected carriers supply no such shape.

## Verification record

With Lean, Lake and elan outside the native tool path, the installed compiler migrated all seven acceptance packages from their Lean locks, verified 317 obligations and reproduced each executable, certificate, lock and evidence object under a locked rebuild. Both signed Norito regressions passed (2,747 and 2,804 obligations), including source edits and evidence mutations. The native unit suite passed 178 tests and the ordinary native release suite passed 13. The signed tests are opt-in and run separately. These results were measured with the former Rust compiler in December 2026. The package tests of the toolchain take the place of these suites. [Signed release regression](../toolchain/package-tests/proof-norito.sh) · [Pins and reproduction commands](native-proof-tasks.md#signed-norito-qualification)

An earlier December 4, 2026 snapshot of 183 static NativeProof modules compiled with warnings treated as errors and passed independent Lean kernel replay, including the aggregate axiom check. The five new source comparison and mutation suites passed. The public compiler's 15 direct translator regressions passed. This compiler was the former Rust program. Its ARM64 build produced a one-goal `makoto-linear/3` certificate for the guarded affine assertion with weights `[[1]]` and an empty assumption ledger. Separate verification accepted it, the locked build reproduced the executable, evidence, certificate and lock, and changing the added constant to a subtraction reopened the assertion. [Positive and negative matrices](../formal/lean/audit/NativeProof/DirectAffineCases.lean)

The independent Lean encoder also matched all 52 tested certificate encodings of the former Rust program under `makoto-linear/3`. The scheduler cases reproduced five exact terminal matrices from its traversal. The [present observer](../formal/lean/audit/NativeProof/runner/prefix.sh) emits them from the Makoto traversal. The six altered scheduler decisions and the changed storage, root and countdown rules failed their corresponding checks. These measurements apply to the source-matched models and fixtures described above.

On December 4, 2026, on ARM64 macOS using Lean 4.30.0, the fixed-kernel qualification compiled and independently replayed the six Core reader and decoder modules, 20 generated byte-fragment modules and the complete decoded-program theorem with warnings as errors. The original stream matched all 53,016 bytes. The changed operand and changed arithmetic operation each reproduced their captured bytes and failed equality with the original typed program. The type checks and erasure equalities for the four functions passed. The shared audit driver discovers every static audit module and submits each compiled artifact to independent `leanchecker` replay. The dynamic audit checked 47 interpreter calls, ten symbolic execution paths, two native releases with strict-inequality mutations, and five independently proved source obligations from recorded Boolean or congruence graphs. The five obligations exercised six live matrix calls containing 318 sign, low and high words. Both the released split case and the recursive class case rejected the structural, argument-sign and witness mutations. The kernel source digest is recorded above. These results apply to the audited profile, source and fixtures.

For an independently released native and Lean Ofuda for the same package, run the paired release check below. Supply the matching verifier for each release. It checks the local sources and replays both bundles, binds each result to the exact Ofuda bytes, and compares every obligation in order, including its proposition digest, class, dependencies and span. Both assumption ledgers must be empty. [Cross-profile check](../formal/lean/audit/NativeProof/cross_profile.sh)

```sh
bash formal/lean/audit/NativeProof/cross_profile.sh --package "$pkg" \
  --native "$native_verifier" "$native_ofuda" \
  --reference "$lean_verifier" "$lean_ofuda" \
  --selector-report "$report" --mutations
```

Every one of the nine paired releases supplied a Saniwa proof term for every original source proposition. The 5,868 positions comprise 317 fixture goals and 2,747 and 2,804 goals on the signed revisions. The report binds each selector and reference proof type to the verified bytes. The older signed revision also reproduced the entire Saniwa release and all evidence from clean source exports. These independently checked propositions establish finite release coverage. The source comparison proofs above address the behavior of the native implementation on other inputs. [Archived inputs and reproduction](native-proof-tasks.md#signed-norito-qualification)

The mixed receipt audit uses three ordinary Makoto packages. One proves an affine inequality, one proves an inequality inside an `if` branch, and one proves `x + 1 >= 1` from `x >= 0` in the presence of a nonlinear product premise. The release witnesses were respectively 263, 263 and 270 bytes. The audit reconstructs each statement from the ordered raw declarations and terms, recalculates its goal and replay-base digests, and checks each witness against the observed kernel. Independent kernel replay establishes the assertion for every typed assignment satisfying the original premises. Changing `+ 1` to `- 1` fails ordinary compilation in all three packages. The audit also refuses changed statement or evidence bytes. [Released witnesses and source assertions](../formal/lean/audit/NativeProof/mixed_receipt.sh)

## Reproduce the audit

The driver runs independent commands and modules serially by default.
Set `MAKOTO_AUDIT_JOBS=2` to allow two at a time. The ARM64 macOS release
fixtures remain serial. Each command reports its result on completion.
Each static module reports success only after `leanchecker` accepts it.
An interrupted run needs a successful result for every pending command.
Use `LEAN_NUM_THREADS` to limit Lean separately.
Use a frozen checkout and separate build directories for each
source revision. The temporary release fixtures select `--unreviewed`
only when the compiler advertises the option. These local rehearsals
exercise compilation and verification without supplying review signatures.
Packages requiring signed review still need the required approvals.

From the repository root, with the validation toolchain described in `formal/lean/lean-toolchain` available, run the following commands. `KAMOTSU` names the package compiler and `MAKOTO_SEED` the seed compiler, both built from this checkout. The source audits use temporary package and evidence directories. The kernel-path audit accepts an additional matrix with `--matrix file.json`, where the JSON object contains `rows` of signed coefficients and a `weights` array of nonnegative integers. The source audit accepts `--kamotsu PATH` for a packaged binary. Both audits accept `--runner PATH` for a prebuilt audit adapter from the same source revision. To evaluate a proposed change to the embedded Core before updating the production pin, use `bash formal/lean/audit/NativeProof/core_witness.sh --candidate-core`. It prints the candidate digest and runs all the same independent proofs. Production verification always enforces its checked-in pin.

```sh
formal/lean/audit/NativeProof/check.sh
bash formal/lean/audit/NativeProof/core_witness.sh
bash formal/lean/audit/NativeProof/source_witness.sh --kamotsu "$KAMOTSU"
bash formal/lean/audit/NativeProof/dag_cases.sh
```

For a Norito package with its linked libraries resolved, run
`sh formal/lean/audit/NativeProof/frame_checksum.sh --package PATH`
after building the static audit modules. The unsigned-prefix and decimal-digit
audit uses the same package and is reproducible with
`sh formal/lean/audit/NativeProof/norito_radix.sh --package PATH`.
For the four radix classifiers in any package, use
`bash formal/lean/audit/NativeProof/radix_publication.sh --package PATH`.
Its `--mutations` controls require a power and a marked predicate with an extra domain conjunct.
Run `sh formal/lean/audit/NativeProof/ground_package.sh --package PATH` for the closed-goal and concrete-candidate audit.

To audit another package, use `bash formal/lean/audit/NativeProof/dag_witness.sh --package PATH --goal ID` with one of `--evidence FILE`, `--selector NAME` or `--release`. The release option creates and independently verifies the package's normal release artifacts before extracting its selected evidence. Existing evidence must match the source inventory and verifier build used by the harness. The standalone audit driver writes its Lean modules and traces to a temporary directory.

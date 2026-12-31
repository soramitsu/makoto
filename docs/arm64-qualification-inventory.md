# ARM64 qualification and its Lean dependencies

The qualification target is a **particular linked Darwin ARM64 Mach-O image** and its corresponding canonical Norito Core and source Ofuda. The drivers rebuild the image and run the certificate verifier before admitting machine evidence. The new Makoto source checker can discharge source obligations. The machine-level proof families below still have their own models, proof formats and checkers. [Checked-build driver](../formal/native/norito.sh) · [Release driver](../formal/native/release/verify.sh)

| Qualification work | Checker and retained evidence |
| --- | --- |
| Core entry results and effects | Two symbolic interpreters translate Core and decoded ARM64 instructions to a Lean proposition. The per-entry module checks the specified ABI domain, applicable return paths and observed results. Ordinary obligations use kernel proofs. Bit-vector obligations use a restricted reflected assertion and independently replay the generated DIMACS and LRAT proof. Both paths run `leanchecker`. `core-results.json` records Core, code and obligation digests, method and dependencies. [Entry driver](../formal/native/core_verify.py) · [Axiom audit](../formal/native/core_axioms.lean.inc) · [LRAT replay](../formal/native/rup_check/src/main.mkt) |
| Whole-image control, stack, effects and checked faults | The image decoder and specialized Python lifters instantiate Lean models for control transfers, stack preservation, fault rendering, and algorithm-specific return or memory effects. The checked-build suite combines entry evidence with models for CRC, SHA, Unicode, frames, collections and the entry adapter. `coverage.json` names the entry, admitted domain, dependencies and gaps. [Suite](../formal/native/checked_workers/) · [Control-flow model](../formal/native/Flow.lean) · [Fault verifier](../formal/native/faults/verify.sh) |
| Native A2 objects | Makoto checks the source prerequisites and binds the exact bundle to the image, Core and Ofuda. Kamotsu verifies the source first. Saniwa regenerates goals from checked observations and replays each Lean proof. Some families still use Python for symbolic observations. The Makoto rank checker derives a separate A2 bundle from linked transfers, using independent Flow observations. [Native A2 driver](../formal/native/saniwa/verify.sh) · [Bundle reader](../formal/native/saniwa/evidence_bundle/README.md) · [Saniwa harness](../formal/native/saniwa/linked_proofs/main.mkt) · [Release call graph](../formal/native/release/call_graph.sh) |
| Release composition | The release checker rebuilds with release code generation and verifies its own image and entry domains. The composition driver replays the source certificate, derives transfers from linked bytes, aggregates per-site domain and reachability evidence and records callee and import assumptions. Its outputs include `release.json`, `composition.json`, `calls.json` and `imports.json`. [Release verifier](../formal/native/release/verify.sh) · [Composition driver](../formal/native/release/composition.sh) |
| Progress and normal returns | The progress driver checks finite execution for linked scalar, SHA, CRC and UTF-8 routines and records which Core entries still need full termination proofs. A separate checker proves preservation of saved stack canaries and takes each epilogue through its normal branch under the Darwin ABI. [Entry progress](../formal/native/release/library_progress.sh) · [Stack guards](../formal/native/release/guard_package.sh) |
| Timed executable | The benchmark executable is a separately linked input. The verifier checks the specialized String frame encoder, preflight, prefix writes and hardware CRC on that executable and binds the result to its image and timing log. Library entry evidence alone cannot identify those instructions. [Benchmark verifier](../formal/native/release/benchmark.sh) · [Reproduction commands](../formal/native/README.md) |

## Execution refinement of the Sail model

The Sail comparison has its own proofs and packets. The
[threaded refinement](../formal/native/reconciliation/semantics_threaded.md),
[compiled bodies and decoders](../formal/native/reconciliation/semantics_bodies.md),
[flag and PAN decoders](../formal/native/reconciliation/semantics_flags.md) and
[runtime helpers](../formal/native/reconciliation/runtime_replay.md) each name
their inputs by digest and replay without tools. Their open premises are ARM-04
to ARM-13 in the [assurance ledger](assurance-ledger.md).

## Store demo

On December 14, 2026 the [store driver](../formal/native/kvstore/verify.sh)
replayed the local, unreviewed `makoto-linear/4` release and checked its
Ofuda (`14955e1d…91efbc28`) and executable (`d911a64b…c06fc89d`).
After correcting vector growth in the interpreter, the same driver
verified Ofuda `1ad26d36…66d8b002`. The executable and all 29 Core
traces were byte-identical. The two simulation reports differed only
in the verified Ofuda digest. The wider collision and rollback tests
exercise Core and generated C separately from these linked demo runs.
The interpreter trace file carries both the Core and generated C digests.
The driver requires the verified identities and all 2,031 source proofs.
See the [reproduction commands](native-proof-tasks.md#lookup-and-undo-in-the-linked-store).

The [simulator](../formal/native/kvstore/simulator/src/main.mkt) started at `LC_MAIN`
and stepped 36,262 instructions across the clean run and all 28 possible
first allocation failures. Together they reached 1,087 of 1,299 text words
and 18 of 24 stub words. Every failure stopped at the refused allocation
count. The [read checks](../formal/native/kvstore/read_audit/src/main.mkt) matched the
expected flag, output, allocation interval, Boolean reply and next
instruction at all 26 reached calls.

| Read of `colour` | Calls reached | Allocations on success | Expected reply |
| --- | ---: | --- | --- |
| After overwrite | 14 | 16 and 17 | `green` |
| After deletion | 9 | 21 | Missing |
| After undo | 3 | 27 and 28 | `green` |

The [stateful Lean replay](../formal/lean/audit/NativeProof/DemoTable.lean.inc)
independently derives the same 28 request sizes in order and the prefix
through each refusal. Undo copies the key and rebuilds the five-byte value
at requests 22–26. It reuses the bucket slot left by deletion. Request 27
therefore belongs to the final read. This agreement concerns the observed
demo path and the modeled store operations.

The [history proof](../formal/lean/audit/NativeProof/HistoryCapacity.lean.inc)
generalizes reuse of a deleted slot to every reachable store in the
model. The separate [retry audit](../formal/lean/audit/NativeProof/retry_ledger/README.md)
checks 83 consecutive calls, including 60 allocation refusals, against
the interpreter and instrumented process C. It records 17 history node
lifetimes. These calls bypass the linked demo entry point. They add no
instruction coverage to the 29 runs above.

With `--lean`, the [local decoder](../formal/native/kvstore/ReadSites.lean.inc)
checks 17 raw words independently of LLVM's operand text. It checks both
Boolean results for each call. The first rejection jumps to cleanup.
The second rejection reaches the shared epilogue with status 1.
The last read inverts its result into the status register. These claims
assume normal returns with a Boolean in W0 from `show` and preservation
of X19 and SP by the drop routine. Reversing the second branch permits
execution to continue on a failed read. The
[controls](../formal/native/kvstore/read_controls/src/main.mkt) reject ten altered traces
and expose four changed-image counterexamples without executing those
images on the host.

### Releasing undo histories

On December 15 the [drop audit](../formal/native/kvstore/history_audit/src/main.mkt)
checked both history destructors in the same executable. The
[Lean decoder](../formal/native/kvstore/DropCode.lean.inc) takes the 36
little-endian instruction words directly from the executable. It also
decodes the three instructions of the shared import stub and checks
that its address calculation selects the slot bound to `_free`.

The [execution proof](../formal/native/kvstore/DropExecution.lean.inc)
follows the decoded loads, branches, register moves, calls and stack
pairs for arbitrary finite chains. It allows the modeled volatile
registers to change at each normal return from `free`. It restores the
incoming SP, X19, X20, frame pointer and saved caller pairs. A direct
node call needs 32 bytes of private stack per node. A non-null box
adds a 32-byte wrapper frame. A null box returns without a push.
These exact peaks exclude stack use inside libSystem.

The [memory proof](../formal/native/kvstore/DropMemory.lean.inc)
replays each node read against the live blocks at that step. Every
byte loaded from a node is initialized and in range. Addresses do not wrap.
An absent previous value needs no payload bytes. Each owned buffer is
released once. A direct node call leaves the root live. The box
wrapper also frees the root. The
[composition](../formal/native/kvstore/DropSafety.lean.inc) assumes
correctly linked fields, private stack space and disjoint blocks.

The Python scan finds eleven direct calls. The [caller check](../formal/native/kvstore/DropCallers.lean.inc)
decodes two calls inside the pair, two that pass stack locals, one to
the box wrapper and six that select the same root for a subsequent
free. The six continuations use a direct call, a shared branch or a
tail transfer. The proof checks the register and branch patterns and
appends the corresponding release to the helper's trace. It assumes
entry through the argument move and normal execution of the caller's
continuation, including its register restores. The
sites at `0x10000071c` and `0x100001024` are checked statically and
were never reached by the 29 demo runs.

The [observations](../formal/native/kvstore/ownership/src/main.mkt) cover 50 invocations
across those runs. They include 49 node calls, one box call and three
unboxed roots on the stack. Counting nested releases only once gives
94 frees inside the helpers and 25 by their callers. The
[linked proof](../formal/native/kvstore/DropImage.lean.inc) reconstructs
the active fields from 72-byte dumps. Fourteen distinct combinations
of helper, chain and entry SP cover
all 50 calls, with local peaks of 32, 64 and 96 bytes in 29, 15 and six
calls respectively. The observer rejected 20 altered records. A separate
Lean counterexample replaces the wrapper's final branch with a return.
SP and the return address still match, but the root leaks.

The [undo proof](../formal/native/kvstore/DropDetach.lean.inc) starts
at `0x1000008cc`. The three words before the argument move read the
link at X20 + 56, clear it and save the pointer at SP + 192. For an
owned, nonempty chain and a writable, disjoint stack slot, the
[link update](../formal/native/kvstore/DetachedChain.lean.inc) and
[little-endian store](../formal/native/kvstore/StackStore.lean.inc)
leave only the head to destroy. With 32 bytes of private stack for
the helper, the modeled releases spare the entire tail and both
stores preserve every byte of its allocations. Omitting the clear
would free the saved node for every nonempty tail.

The clean run and refusals 27 and 28 reach that code with the same
three-node input. Lean checks the captured links, bounds and separation
against the head and tail at the two subsequent destructor calls.
The simulator also compares the registers, stack and heap across the
cut and checks all five surviving allocations at final cleanup.

The model assumes the ARM64 instruction semantics used by the decoder,
the loader's section and import identities, isolated saved stack pairs,
freeable heap storage for each released block and a normally returning
`free` that preserves other live storage.
The proof starts with a valid chain. Establishing that precondition
from arbitrary linked writes and proving that the caller always has
enough stack remain open.

### Simulator scope

The full traces trust the [loader](../formal/native/kvstore/listing/src/main.mkt),
Apple LLVM, `dyld_info` and the Makoto machine. They use fixed stack
and heap addresses, zeroed successful allocations, modeled memory
operations and successful standard output. The runs check access ranges,
stack initialization, call returns, saved registers and all frees. Other
layouts, unvisited instructions, host failures and arbitrary input
programs remain outside this qualification.

## Linked wide division helpers

The [Darwin replay](../formal/native/wide_division_arm/check.sh) checks two linked
test libraries, including all 202 unsigned and 218 signed instructions.
The [word equations](../formal/lean/audit/WideDivisionArm.lean) cover the
operand tests, both correction steps, sign conversion and both stored
results. Lean checks the decoded path expressions and their mathematical
results. The [Makoto decoder](../formal/native/wide_division_arm/src/machine.mkt),
transfer semantics, ABI and memory layout
remain trusted. The signed fault theorem assumes the caller applies the
specified check. Neither a general compiler proof nor a timing guarantee
follows from this audit.

## NiuePay reconciliation benchmark

The [grouped qualification](../formal/native/reconciliation/grouped-arm64.md)
covers a separate opt-in specialization of the original emitted C.
Its 422-word batch and 1,527-word scalar fallback have 62 checked
certificates per link. The chain adds 479 caller and runtime words,
for 2,428 words and 79 certificates. Twelve proved-infeasible edges
exclude 472 scalar words from the path analysis. Single-instruction
checks still include those words. Peak modeled stack is 1,456 bytes.
All four timed links have their own file identities. Both rebuilds
matched the original sections, fixups and calls.

The [Core bridge](../formal/native/reconciliation/BlockedSource.lean)
proves agreement with the checked row loop given ordered typed rows.
The linked access, arithmetic and decoding checks use separate trusted
interpreters. Three SLEIGH writes require the explicit
[upper-register rule](../formal/native/reconciliation/BlockedVSet.lean).
The [linked helper check](../formal/native/reconciliation/BlockedHelpers.lean)
reassembles five batch and 16 scalar instructions from their bytes in
Lean. It proves the byte order and register effects of all 16 extracts.
The [upstream Sail emulator](../formal/native/reconciliation/grouped-arm64.md#sail-execution)
executed 70,032 individual steps with both outcomes at 327/327 branch
sites across the two drivers. It also executed 24 complete batch calls
and two refusal paths through the atomic counter at EL0.

The [segmented retail run](../formal/native/reconciliation/grouped-arm64.md#segmented-retail-run)
executed all 20,069,979 successful-path instructions in 33 separate
Sail processes. It includes all 16 batch bodies and their scalar tails.
All 34 checkpoints matched an uninterrupted Unicorn run. The comparison
covers every PC, 66 visible registers at each boundary, all stack and
result bytes, each object's read and write masks and byte totals, and
the number of page-table bytes read. Of the 50,000,000 input bytes,
49,987,728 were read. The 12,272 remaining bytes belong to the two
unused assessments on 767 scalar maintenance rows.

The [input proof](../formal/native/reconciliation/BlockedColumns.lean)
accounts for the eight byte-backed columns and D and Q lane order.
The [retail theorem](../formal/native/reconciliation/RetailPrefixes.lean)
connects the measured descriptors and ledgers to each checked prefix
and the 96 result bytes. It assumes the entry bytes, row validity and
prefix sums. Lifting separate executions to one run requires the
[simulation premise](../formal/native/reconciliation/SegmentReplay.lean)
for hidden state and backing bytes left out of each segment. The external
checks do not prove that premise or the interpreter correspondence.

The [uninterrupted run](../formal/native/reconciliation/grouped-arm64.md#uninterrupted-retail-execution)
now covers the same 20,069,979 steps with a single boot and no state
replacement. The 34 checkpoints, raw PC stream, access masks and totals
matched. All 44 recorded controls had zero deviations over 20,069,980
observations. [SeededRetail](../formal/native/reconciliation/SeededRetail.lean)
derives validity and the 17 ledger values by recomputing the million
seeded rows. The one-run theorem uses the reference trajectory directly.

[RetailExecution](../formal/native/reconciliation/RetailExecution.lean)
proves identical publication under changes confined to 861 of 1,391
register objects for the measured A64 dispatch. Without dispatch filtering
the [corresponding theorem](../formal/native/reconciliation/SeededSupport.lean)
covers 38. The static object ranges and direct references were checked
on both model links. The graph projection alone assumes faithful steps,
the attribution of semantic effects to the generated C graph, observation
and entry-image correspondence, and mediation of indirect storage.
Changing debug status outside the selected profile halted execution
at the first instruction with the same visible entry state.

The [guarded replay](../formal/native/reconciliation/grouped-arm64.md#guarded-instruction-replay)
adds a separate executable interpretation of the reached words.
[OperationalEffects](../formal/native/reconciliation/OperationalEffects.lean)
proves the decoded effects faithful to the script evaluator, including
faults. For the guarded interpreter, agreement on the 44 control fields
and 96 descriptor bytes suffices for [equal visible outcomes and ordered
events](../formal/native/reconciliation/OperationalTrace.lean) at any step
bound from an equal visible state. This result covers the interpreter.
The projection for the generated Arm model still needs a correspondence
proof.

[RetailEnd](../formal/native/reconciliation/RetailEnd.lean) derives the
result bytes from accepted replay and the independent boot, seed, image
and history records. [HeapProvenance](../formal/native/reconciliation/HeapProvenance.lean)
checks the ownership chain for each allocation. The [epoch audit](../formal/native/reconciliation/HeapWatch.lean)
checks the observed in-place resize during the first instruction.
Allocation identity is explicit in the model. Raw C pointers, transient
operations, the GMP implementation, evidence acquisition and the compiled
replay remain in the trust boundary. See the [coverage and commands](native-proof-tasks.md#guarded-arm64-retail-replay-on-2026-12-20).

The [decoder and observer audit](native-proof-tasks.md#arm64-decoder-and-path-checks-on-2026-12-20)
checks the ordered arguments of 1,036 projected Sail and generated C
decoder clauses with shared additional predicates. The branch
specialization covers 116 sites. [SailPath](../formal/native/reconciliation/SailPath.lean)
checks the pinned PC stream in the kernel, including all continuations
and the final return. Its conditional edges allow either outcome. The
[replacement theorem](../formal/native/reconciliation/SailReplay.lean)
uses successful replay for the actual branch choices, trace and 96
output bytes. The [caller proof](../formal/native/reconciliation/SailEntry.lean)
evaluates 1,472 instructions in the kernel, checks 107,714 recorded
bytes and derives each ending PC, slot values, stack, publication and
data byte counts without an intermediate trace. Entry uses the boot
request. Each subsequent caller piece assumes the preceding block's
recorded exit. These premises belong to the individual packet checks.

The [full kernel replay](../formal/native/reconciliation/retail-trajectory.md)
now connects those pieces and all 16 intervening vector blocks. It
evaluates all 20,069,979 instructions from one loaded image, derives
the branch choices and checks the one million source rows from the
same columns. [Flat.retail and Flat.everyStep](../formal/native/reconciliation/TrajectoryLoaded.lean)
give all 96 published bytes and confine stores at every step in one
writable byte map, for both projected decoders and arbitrary surrounding
memory. This proof needs neither a successful native replay nor a
checkpoint hypothesis. The base run recovers the word at the 855
nonbranch sites and uses the independent interpreter for their effects.
The [direct handler proof](../formal/native/reconciliation/SailDirect.lean)
then uses positional operands at all 971 sites, covering 116 branch,
181 add/subtract, 185 other scalar, 166 SIMD and 323 memory sites.
[Read confinement](../formal/native/reconciliation/SailMemoryAccess.lean)
restricts every loaded byte to the eight columns, pointer, header or
stack and excludes address wrap. The two decoders in this proof share
mathematical handlers.

The [body audit](../formal/native/reconciliation/decode-bodies.md)
checks a further connection to the actual definitions. Its two sets of
guarded decoder programs agree on all 971 sites, reaching 35 pairs
of execution routines. The order and argument checks cover 808
distinct requests and 1,455 symbolic paths. Lean derives the next PC
and link writes from the [branch calls](../formal/native/reconciliation/ConditionBranches.lean)
and proves that byte counts in each direction agree with every
[projected transfer](../formal/native/reconciliation/ConditionTransfers.lean).
It evaluates the [flag programs](../formal/native/reconciliation/ConditionProof.lean)
on all 256 inputs and the [adder](../formal/native/reconciliation/carry-body.md)
on arbitrary operands. The [register helpers](../formal/native/reconciliation/register-body.md)
agree through sequences of writes starting from 128-bit vector imports.
A synthetic preexisting high bit can distinguish the source clearing
choice from the generated low-bit update outside that domain.

[The memory proof](../formal/native/reconciliation/memory-calls.md)
uses the extracted memory actions at 323 sites. It checks 258 requests,
464 paths per side and 2,560 cases of the inner helper projection.
[The combined replay](../formal/native/reconciliation/branch-helpers.md)
also installs the PC computed by the branch helper throughout the
20,069,979-step run. It recovers the return PC, 96 output bytes, caller
memory outside the reserved area and one optional announcement per step.
It assumes normal little-endian, flat memory and a fixed translation
profile. Reset catch, guarded stack operation, sampling and recording
must be inactive.

The older archived C and newer Sail projection disagree on the
branch-type register even in the opening 29 instructions. The kernel
derives the seven mismatch positions in the projection. The original two C runs
compare the snapshot with a disposable two-assignment candidate. This
version difference prevents a full-state equivalence claim. A
temporary edit does not qualify a compiler translation. The
[build-input check](../formal/native/reconciliation/sail-preflight.md)
found 10 changes among the 22 Arm input files. The later source requires
a library file absent from Sail 0.17.1. All 1,036 numbered decoder
clauses, 62 reached decoder bodies and 35 reached execution bodies agree
across the two Arm sources. The helper differences still matter.

The [operand interpreter](../formal/native/reconciliation/branch-operands.md)
recomputes targets, predicates and BL link values from the extracted
bodies at 116 branch sites. The
[terminal proof](../formal/native/reconciliation/BranchHalt.lean)
forces a return through X30. After the full projected run the archived
kind is `DIRCALL` and the later kind is `RET`. Across all
20,069,980 cuts the [paired proof](../formal/native/reconciliation/BranchPrefixes.lean)
gives identical projected branch states within each revision pair and
the same flat state and announcements across the two pairs. In the
initial experiment the later pair uses a temporary edit of the snapshot.
The 834-module replay
includes the memory and branch helper extensions. It rejects
paired changes that leave the earlier plan-driven event patterns intact.
The result still depends on the readers, external primitive summaries,
execution mode and the measured image.

The [Sail 0.19 build](../formal/native/reconciliation/regenerated-sail.md)
then regenerated `armv9.c` at Arm revision `329d5009` without changing
either input or output. The matching [handler replay](../formal/native/reconciliation/sail_handlers/README.md)
recovered the same decoder, instruction, branch and memory proof inputs.
It checked the 1,036 clauses, 971 instruction sites, 1,455 paths and
1,683 managed scalar and bitvector scratch slots. The archival C output
and the regenerated C output have different raw branch kinds. In
1,308 probes the regenerated kind agreed with the newer rule throughout,
while the old kind differed on all 633 taken cases.

[The profile proofs](../formal/native/reconciliation/branch-profile.md)
cover the disabled recording and sampling paths under the stated EL0
conditions. The [translation register proofs](../formal/native/reconciliation/ADDRESS-REGISTERS.md)
connect the context and address announcements to 41 register-path
functions and 93 scratch slots. These counts overlap earlier checks.
Both C output files were independently compiled twice with identical
object bytes per release. The [native comparison](../formal/native/reconciliation/regenerated-run.md)
checks all four instruction and branch streams. Each uninterrupted
run matched all 1,303,714,456 bytes of the historical instruction
packets. The raw branch kinds differed at 20,068,072 of 20,069,980
cuts, with equal taken and validity bits. Both reached `0x340000000`
after 20,069,979 steps with the same 96 output bytes. The C and Sail
readers, assumed primitives, boot profile, storage representation
and observer remain trusted. Full equivalence of the complete language
semantics for arbitrary programs, inputs and fault paths remains open.

The later [dispatch proof and reset tests](native-proof-tasks.md#arm64-dispatch-and-counterexamples-on-2026-12-21)
check all 3,939 numbered selectors and disprove equivalence of the
unmodified optimized translation on reachable T16 instructions.
The [compiler patch](../formal/native/reconciliation/runtime-reads.md)
is confined to an independent build. [Reset probes](../formal/native/reconciliation/dispatch-pending.md)
also reach the unmatched catch on 17 A32 and six T32 words. The
[wrapper and decoder simulation](../formal/native/reconciliation/dispatch.md#different-state-representations)
allows different state representations and checks the formal bindings
for every decoder. [The terminal extension](../formal/native/reconciliation/terminal.md)
covers 30 decoder bodies under the stated external observations.
[Execution signature checks](../formal/native/reconciliation/execution-formals.md)
cover all 2,573 remaining named C routines. Their effects, the other
decoder bodies and external calls still need proofs. The measurements above retain
the original compiler and emission.

For arbitrary starting states [the prefix result](../formal/native/reconciliation/ConditionPrefix.lean)
stops before an unsupported instruction or failed effect. There are
71 possible direct exits to 15 addresses beyond the measured sites
and five register-dependent returns. The [prefix proof](../formal/native/reconciliation/ConditionCoverage.lean)
checks every successful step of such runs. When a nonempty prefix ends
outside the address inventory, its PC must occur in the list of 15 or
come from the previous link register on a return. The full language semantics,
decisions and slot bindings in the readers, exact runtime addresses
and contents, and physical backing of the [1,683 scratch cells](../formal/native/reconciliation/body-scratch.md)
remain outside this result.
The association of the constants with the files still relies on readers.
Comparison of the entire serialized observer stream uses native replay
and assumes that the callbacks observed all relevant operations.

The [transient and GMP audits](native-proof-tasks.md#arm64-transient-storage-on-2026-12-20)
check 3,890 events of one isolated instruction and one reached resize
body. The [96-step entry audit](../formal/native/reconciliation/heap-prefix.md)
adds a separate capture with 442,036 events, 113 resizes and 28 stack
borrows. It proves permissions for repeated observations between live
endpoints and checks two inlined limb reads in the register sampler.
The probe still relies on hook coverage and lifetime tags. Transient
operations during the other 20,069,883 instructions remain open.

Agreement of the complete model revisions,
general equivalence in a single verified machine model, dynamic loading,
both external callees, concurrent interference, faults and side channels
remain open. These checks apply to the pinned benchmark only. They
confer no release-stage upgrade.

### Earlier collected-first link

The [relocation and counter check](../formal/native/reconciliation/README.md#relocation-and-the-first-shared-access)
extends the private prefix below by 20 words. Combined coverage is
1,468 distinct addresses, 9,100 p-code operations, 1,596 local paths
and 48 checked RUP certificates. Lean checks the table against the
linked file, decodes direct PC-relative offsets and proves the slide
equations. A separate [execution theorem](../formal/native/reconciliation/CounterTrace.lean)
decodes the two continuations from the same file. It starts with the
private prefix's register conditions and one arbitrary observed counter
value. The [joined proof](../formal/native/reconciliation/HandlerClosed.lean)
now establishes the register conditions from the closure failure edge,
the frame-pointer premise and the 91-word private trace. The memory
contract supplies the aligned, separate live frame and resolver.
The check includes the relaxed increment, both outcomes of the old high
bit, the ordered trace and the next call targets and link addresses.
The shared-state contract requires the whole image separate from host
objects. The layout has 33 separation checks and the same 912-byte
maximum stack requirement up to these calls.

The result assumes an LSE-capable target, valid accessible memory and
a correctly bound thread-local resolver. The projected interpreter
uses mathematical addresses. The static checks do not follow either
callee, establish the live loader state or implement the concurrent
Arm memory model. Full architectural semantics, resource faults and
timing leakage remain open. The release remains unreviewed S0.

The [external architecture comparison](../formal/native/reconciliation/README.md#external-instruction-semantics)
checks the pinned closure, adapter and batch plus the outer wrapper
and private assertion setup. It compares 1,448 words to SLEIGH with
arbitrary input registers, flags and load bytes. The 47 grouped RUP
certificates use a separate bit circuit for the same comparisons.
The Sail check matches the encoding fields and uses a manual translation
for the EXT byte slice. All 16 signed links in the [four timing studies](../crates/makoto-cgen/benchmarks/reconciliation/order.md)
contain the same batch. The caller claim applies to the chain links.

The private prefix covers the wrapper through normal return or through
assertion setup to the shared increment. The extension consumes that
register and stack state in the symbolic interpreter. Its Lean theorem
takes the specified register values as premises.

The [independent qualification](../formal/native/reconciliation/README.md#independent-arm64-qualification)
extends the collected-first build to the assertion handler entry. It
checks 102 Lean modules with 316 dependency reports plus 22 caller
reports. The independent decoder covers all 1,347 words in the timed
chain, including the 989-word batch. Its 60 symbolic paths have their
own checked RUP certificates. They share the source contracts, circuit
translation and RUP checker with the original verifier. An additional access check
follows all 16 calls, 32 failure edges and all eleven adapter guard
paths. The [signed-page check](../formal/native/reconciliation/image_fields/src/main.mkt)
originally covered six chain links and six slice links. Each of the former has
131 signed pages and each of the latter has 108. The batch is identical
in all twelve files.

These are conditional checks of one pinned ARM64 implementation. The
separate decoder, symbolic models, external ABI, valid memory layout
and trusted tools remain assumptions. Static signature checks establish
file integrity relative to the pins. They cannot authenticate a publisher
or establish loader or hardware behavior. The earlier proof boundaries
below describe the successive stages of this work.

The [collected-first qualification](../formal/native/reconciliation/README.md#collected-first-fees-and-linked-caller)
uses batch digest `d2b003f6…5180`. Lean reads the linked Mach-O pages
and binds the 281-word caller, 77-word adapter and 989-word batch.
It checks the 18 direct calls, selected symbol records and function
boundaries, and 714 dynamic fixups. The fetched batch checks 411
scalar and frame words, including W/X branch widths, plus 578 SIMD
words. A single addressed execution supplies results and ordered
ledger stores. The [driver theorem](../formal/native/reconciliation/LinkedDriver.lean)
carries the ledger through all reached windows using fixed-width indices.
The [closure theorem](../formal/native/reconciliation/LinkedClosure.lean)
feeds the machine results to the linked count and status tests.
The [service proof](../formal/native/reconciliation/LinkedService.lean)
derives the initial ledger, vector guard, descriptor setup, both return
paths through the adapter and the final result copy. Each reached call
starts from the previous byte memory. The successful path returns all
twelve words in Rust tuple order, with SP, X19–X22, FP and LR restored.
The first refusal reaches the assertion path without a subsequent call.
The 98 modules produced 303 dependency reports, with 22 more from the
separate caller check.

The theorem assumes the projected Core, faithful page input, specialized
ISA rules, ABI and sequential, correctly separated storage. Private
scratch and dead register state are summarized. A full architectural
access trace, loader behavior and assertion handler execution remain
open. Unicorn checked the linked chain on finite inputs, stopping
before assertion code.
[Reproduction and open families](native-proof-tasks.md#collected-first-fees-and-the-linked-million-row-proof-on-2026-12-18)
cover the measured build. The prior milestones below used narrower
proofs.

The [kind-first image](../formal/native/reconciliation/README.md#kind-first-loads-and-byte-level-calls)
has batch digest `9baf3993…67e1`. The new
[call proof](../formal/native/reconciliation/ResidualCall.lean) reads
the eight descriptors, opening ledger and columns from caller-visible
bytes. One scalar graph checks the 411 non-SIMD words. The
[packed interpreter](../formal/native/reconciliation/SelectorISA.lean)
checks the 578 sample words. The 544-byte private frame includes 320
bytes of selector scratch. The proof checks saved registers, column
provenance, the cursor, every backedge and all 12 ordered ledger words.
On an invalid shape the ledger has no writes. A separate
[chain proof](../formal/native/reconciliation/ResidualChain.lean) carries
the actual 96 ledger bytes between calls and stops at the first failure.

The projections agree on results and ledger publication. They model
sequential execution with aligned, nonwrapping, suitably separated
storage. The theorem uses a separate trace for stores and does not
specify private scratch contents on return. Instruction semantics,
specialization, extraction and the calling convention remain trusted.
The [task list](native-proof-tasks.md#kind-first-loads-and-arm64-call-verification-on-2026-12-18)
records commands, controls and open proof families. The older results
below describe the narrower checks before this composition.

The [residual audit](../formal/native/reconciliation/README.md#residual-credit)
uses the same 989-word extent as payment-first, with seven changed
instructions. [Lean](../formal/native/reconciliation/ResidualLinked.lean)
now supplies the entry, mixed, regular and checked equations for this
projection. It relates the linked walk to the typed residual Core, first
failure and bounded chunk semantics. The scalar projections cover 378
distinct words including shared exits. The sample occupies 578 and the
frame, pointer loads and return account for the other 33. They use
separate representations.

The [byte proof](../formal/native/reconciliation/ResidualBytes.lean)
derives the typed reads from initialized backing bytes and interval bounds.
The [frame proof](../formal/native/reconciliation/ResidualFrame.lean)
checks restoration of X19 through X30 and the low 64 bits of V8 through V15,
given that the saved area survives the interior. The combined stack bound
for the measured caller remains 880 bytes. The live register and stack
mapping at each cut, instruction semantics, typed projections, external ABI
and physical separation remain trusted. The [task list](native-proof-tasks.md#residual-credit-and-compiled-batch-agreement-on-2026-12-17)
gives replay commands and open work.

The [payment-first run](native-proof-tasks.md#payment-first-reconciliation-on-2026-12-17)
adds the third kernel under this restricted model. Its 989 ARM64 words
have 60 local paths. The [Core audit](../formal/native/reconciliation/adaptive_rows/README.md)
also checks the five fast-row functions against the row equation for
each of the three builds, under five one-addition bounds. The subsequent
[batch proof](../formal/native/reconciliation/AdaptiveBatch.lean)
establishes those bounds at every fast call for all four typed projections.

The [adaptive audit](../formal/native/reconciliation/README.md#adaptive-and-valid-first)
links the two guarded builds to their source releases, regenerated C,
mapped sections and measured callers. It checks all 1,001 and 1,008 batch
words under a restricted ARM64 model. The selector uses an independent
Python circuit translation. For the 125 local scalar paths, the symbolic
CPU exports its unsimplified terms to the
[Makoto circuit translator](../formal/native/reconciliation/path_formulas/README.md).
A separate Lean proof
composes the four path equations over the earlier Delta model. These
equations remain hypotheses in Lean. The trusted boundary includes the
instruction lift, the circuit encoding and its correspondence to those
hypotheses. The new loops do not inherit the older Lean instruction
decoder proofs below. The maximum combined modeled stack for the new
valid-first caller is 880 bytes, including the adapter and the batch.
See [commands, coverage and open work](native-proof-tasks.md#niuepay-adaptive-kernels-and-wide-division-on-2026-12-17).

The [batch audit](../formal/native/reconciliation/README.md) targets the
retained benchmark executable. On the `7f2d9dfc` Darwin ARM64 build, the
182 instructions of `record_batch` lift to ten entry paths and 47 paths
from a loop head. The [entry and iteration proofs](../formal/native/reconciliation/Linked.lean.in)
establish the two local equations used by [loop induction](../formal/native/reconciliation/Batch.lean).
The [amount proof](../formal/native/reconciliation/Totals.lean) covers all
seven totals, including both spill slots on a late overflow. The
[chunk theorem](../formal/native/reconciliation/Chunks.lean) composes
successive calls with the same accumulators, including the million-row
partition. The [Rust adapter reader](../formal/native/reconciliation/batch_adapter/src/binding.mkt)
checks 77 instructions with ten rejecting paths and one call path. The
[timed closure](../formal/native/reconciliation/timed_closure/src/decode.mkt) checks 281
more instructions, recovering the 16 constant ranges and both assertions
at each site. The [normal-return theorem](../formal/native/reconciliation/Timed.lean.in)
uses these ranges and the checked results of the wrapper calls.

The [instruction decoder](../formal/native/reconciliation/Decode.lean) and
[interpreter](../formal/native/reconciliation/Machine.lean) independently
reduce the linked words in Lean. The [wrapping variant](../formal/native/reconciliation/CarryExecution.lean.in)
has 179 linked instructions, 40 branch destinations, ten entry paths and
22 loop paths. Its 128-byte frame uses three spilled limbs and a spilled
column pointer. The [joint proof](../formal/native/reconciliation/Bridge.lean)
compares the two machines with their respective Core interpretations.
The [audit commands](../formal/native/reconciliation/README.md#comparing-the-two-releases)
also compare the decoded operands with LLVM.

The [payment variant](../formal/native/reconciliation/README.md#payment-validation-and-column-bytes)
has 187 linked words, 39 branches, ten entry paths and 20 iteration paths.
Its 112-byte frame spills the last two payment limbs. The [byte-backed
machine](../formal/native/reconciliation/ByteBatch.lean) reads the eight
input columns inside an accepted wrapper range. Under initialization,
alignment, nonwrapping and separation assumptions it agrees with the row
machine. The [composition](../formal/native/reconciliation/PayBridge.lean)
covers one call with local writes, plus 16 successful calls on stable
columns. Byte addresses for all descriptors, spills and output values
throughout execution still need a full machine-level memory proof.

The [batch capacity variant](../formal/native/reconciliation/README.md#batch-capacity)
adds a second loop to that implementation. Its 290 linked words contain
69 branch destinations counted by site. The selector reaches instruction
68 or 130, or handles a bad shape or empty batch. In the 112-byte frame
the two heads use different registers and spill locations. The
[iteration interpreter](../formal/native/reconciliation/RoomIteration.lean.in)
checks 13 fast paths and 20 checked paths. The [execution proof](../formal/native/reconciliation/RoomExecution.lean)
ties the capacity assumption at each reached fast head to the initial
test and previous rows. At the shared epilogue, [six paired stores](../formal/native/reconciliation/RoomWriteback.lean)
write a little-endian 96-byte record, including the spilled low word.
The [return trace](../formal/native/reconciliation/RoomTrace.lean) connects
each returning execution to that store bank or to the direct restore
for a malformed shape. [Ledger completion](../formal/native/reconciliation/RoomLedger.lean)
constructs a successful 16-call execution for a million valid rows and
an initially zero record.
The input model assumes stable columns separated from the output and
stack. Descriptors, local slots and registers still use a tagged model.

The [grouped maintenance audit](../formal/native/reconciliation/README.md#grouped-maintenance)
checks a separate 280-word body. It recovers 64 branch sites and
33 paths across the two loop heads at words 68 and 120. The six paired
[stores](../formal/native/reconciliation/GroupedWriteback.lean) at
202–207 determine the full record even without assuming an initial
store bank. The [reached edge](../formal/native/reconciliation/GroupedTrace.lean)
supplies the actual CPU at word 202 or the malformed-input bypass at
208. [Ledger completion](../formal/native/reconciliation/GroupedStores.lean)
joins the stores to the public bytes between all 16 calls. A separate
[stack audit](../formal/native/reconciliation/GroupedFrame.lean) checks
the 128-byte frame, including the saved scheduled pair and its rollback
reload. The [112-byte version](../formal/native/reconciliation/FrameMemory.lean)
has its own slot inventory.

The [guard](../formal/native/reconciliation/AdapterGuard.lean),
[descriptor construction](../formal/native/reconciliation/DescriptorMemory.lean)
and [return](../formal/native/reconciliation/AdapterExit.lean) account
for 34, 37 and 5 words of the Rust adapter. The
[call proof](../formal/native/reconciliation/AdapterCall.lean.in)
checks the remaining BL at word 71, its signed displacement, the
target and the link register under relocation. The Python lift binds
the shared adapter to all six images. The byte lemmas rely on layout,
separation, normal call and return, initialization and register tags.
A single untagged execution deriving these premises remains open.

The [count-first audit](../formal/native/reconciliation/README.md#count-first-reconciliation)
covers 299 words and 69 branch sites. The loop heads at 66 and 120
give 13 and 20 paths. The [register check](../formal/native/reconciliation/CountMachine.lean.in)
excludes stack accesses at words 66–112. The
[trace](../formal/native/reconciliation/CountTrace.lean) requires x0
to still hold the totals pointer on reaching the stores at 284 or
bypassing them at 290. The [store proof](../formal/native/reconciliation/CountStores.lean)
decodes the six paired writes and suffix through RET at 298.
[Ledger completion](../formal/native/reconciliation/CountLedger.lean)
uses the reached CPU and transports the 96 bytes between the 16
calls. The entry and row model uses the 128-byte frame bound.

The [caller audit](../formal/native/reconciliation/README.md#rust-caller-and-returned-tuple)
adds all 281 Rust caller words. It checks 16 calls to the adapter,
32 branches to a common assertion block, the 176/160/128-byte frame
split and the 96-byte tuple. [ClosureVerdict](../formal/native/reconciliation/ClosureVerdict.lean)
proves that a modeled normal return exists exactly for valid rows
under the capture, layout, separation and initialization premises.
Every such return encodes the original fold and restores SP and
the return address. Only count-first has this composed result here.
The other five callers share the checked plan. Temporary assertion
slots and callee scratch memory are projected out. The saved register
tags and the ABI interpretation of live registers remain assumptions.

The [deferred ARM64 audit](../formal/native/reconciliation/README.md#deferred-arm64-execution)
separately checks 354 instructions and 67 branches. The loop heads at
76 and 130 cover deferred publication and checked fallback. The
[record proof](../formal/native/reconciliation/DeferredOutput.lean)
connects selected column bytes, returned count and status, 15 store
sites and the 96-byte record under the input and separation premises.

The [deferred caller proof](../formal/native/reconciliation/README.md#deferred-caller-and-first-refusal)
checks the measured 281-word closure and 77-word adapter with that
354-word body. Its 480-byte stack comprises 176 bytes in the caller,
160 in the adapter and 144 in the tagged callee. It derives descriptor
and ledger bytes for each of 16 ranges and follows both continuations.
From zero, a million valid rows produce the Rust tuple with all seven
sums. At the first invalid row the proof binds the prefix ledger and
both assertion arguments to the original input.

The [stack extension](../formal/native/reconciliation/README.md#deferred-stack-bytes)
checks the tagged callee against the same byte memory used by the
caller and adapter. The batch has 35 SP-related instructions. At RET
each restored x19 through x30 agrees with its final eight-byte slot.
The adapter reloads FP and LR from the resulting memory. This is a
proof under the modeled semantics. It introduces no runtime checks.
The layout, assembly lifts and caller proof are specific to this
executable. Keep these results separate from the count-first image
and from the signed Norito totals.

The [driver extension](../formal/native/reconciliation/README.md#receipt-array-to-closure)
models the generation and encoding of a million 160-byte receipts.
It derives the eight vector contents, their headers and the selected
closure call. For any seed, one edit from any of the thirteen
benchmark classes stops execution at the edited position. The instruction
reader checks 259 words and rejects all 8,288 single-bit edits. The
model preserves a separate receipt array on both exits. A Rust and C
probe checks 50 million live bytes, 576 additional receipts, 61 growth
checkpoints and 12 refusals with retries. It exercises all 26
combinations of defect and receipt kind and two valid controls.

The audit trusts the binary reader, byte export, Core translator,
instruction semantics, tagged memory model, Rust lifts and ABI
preconditions. It assumes readable receipt fields, successful allocation
and relocation, and preservation of live state across intervening calls.

The [linked generator](../formal/native/reconciliation/README.md#linked-receipt-generator)
reassembles 133 instructions and checks six literals. From successful
receipt allocation it accounts for the generator arithmetic, branches,
stores and countdown. For the linked seed all seven totals are independent
of initial scratch, registers and old memory. The first absent timestamp
still holds the prior scratch word at offset 176. Physical receipt bytes
are unsuitable for disclosure. A separate interpreter and reference
agree on 160 million receipt bytes and one million generator states.

The private scratch bank, pointer provenance, hardware semantics,
surrounding clock and scheduling loop, assertion handler and other
targets remain outside the proof or are modeled assumptions. This
unreviewed S0 rehearsal contributes no entries to the Norito inventory.

The [bounded caller](../formal/native/reconciliation/README.md#bounded-receipt-projection)
reuses eight preallocated vectors. A separate model connects their live
bytes to the existing decoded batch for every width from 1 to 65,535.
The exact prefix result accounts for a whole batch of producer reads
on refusal. A compiled probe checks every live byte and all seven
totals at the linked seed. The new Rust caller and its linked machine
code remain outside the proof. This does not extend the instruction
inventory or change the scope of the signed release.

The [relinked caller audit](../formal/native/reconciliation/README.md#relinked-bounded-caller)
adds 74 reassembled control words in four fragments of a 290-word
caller. The scalar model agrees with the committed prefix and
producer trace. The adapter checks reacquire the slice lengths
from all eight descriptors and follow the relocated link and return.
Only its call displacement changed. The 354-word Makoto batch matches
the earlier image. The remaining instruction patterns, including
the allocator calls and retry exercise, are checked by separate
readers. The 113 generator words have byte pins. The live headers,
register and stack preservation, allocation, the rest of the Rust
caller and ISA correspondence remain assumptions or open work.
This S0 relink adds no signed Norito entries or timing observations.

The [bounded generator follow-up](../formal/native/reconciliation/README.md#bounded-receipt-generator)
reassembles the 113 generator words in that relink and binds twelve
64-bit lanes. Together the generator and scalar control fragments
account for 187 distinct word positions in the 290-word caller.
The arithmetic, store and projection model covers arbitrary prior
slot bytes and preserves the random stream through the actual
read-ahead boundary. An interpreter checks the complete retail
sequence and four boundary lengths with two scratch patterns.
The combined local build checks 137 modules and 526 dependency
reports. This generator model assumes correct pushes and live
descriptors, frame separation and preservation across calls.

The [bounded store follow-up](../formal/native/reconciliation/README.md#bounded-column-stores)
checks all 143 words of `push_row` and brings reassembled caller
coverage to 213 of 290 distinct positions. The model follows the
header copy, length resets, indexed writes and readback into the
batch. A separate interpreter covers 115 helper words on successful
paths and 131 including stops at all eight growth calls. It checks
50,000,000 live bytes for each of two scratch patterns. The combined
local build checks 149 modules and 567 dependency reports. The models
assume valid allocation, disjoint private memory and preservation
across reservation and the adapter.

The [shared-memory follow-up](../formal/native/reconciliation/README.md#shared-memory-across-bounded-calls)
connects the sequential stores, adapter, batch, caller ledger and
next iteration. It checks the successful return of all 96 tuple
bytes and restoration of X19 through X30 and SP. Reassembly covers
290 distinct caller words, including transfers to external failure
handlers. A separately compiled harness checks 352 adapter calls,
including 117 retries from the first uncommitted row and 35
successful ranges repeated in two parts. The combined local
build checks 166 Lean modules and 642 dependency reports.

The [bounded destruction proof](../formal/native/reconciliation/README.md#bounded-column-destruction)
derives the earlier destructor assumption with a contract for
`_free`. It also checks partial allocation failure from an assumed
prefix of zero through seven live columns. Raw instruction replay
covers 1,024 synthetic entries into the 41-word body. A separate
instrumented program records 5,248 releases across 1,296 drops.
The combined local build checks 188 Lean modules and 738 dependency
reports. Allow 1,088 stack bytes plus external calls on the failure
path. Allocation, ownership, partial prefix construction, physical
caller state, library execution, panic and unwinding, general
compiler correspondence and independent ISA semantics remain
open. This relink adds no timing samples or signed release coverage.

The [reservation interpreter](../formal/native/reconciliation/README.md#reservation-from-entry-to-the-caller-branch)
checks the earlier helper calls for 19 interval paths with synthetic
pointers, including all eight first-failure positions. It reaches
327 of 379 instructions in scope. The deepest call to the imported
allocator starts 1,200 bytes below entry SP. The 1,088-byte cleanup
bound applies after those helpers return. External stack use and
allocator execution remain outside this separate replay.

The [reservation extension](../formal/native/reconciliation/README.md#reservation-proofs-for-the-bounded-caller)
checks the successful header transfer and the first null allocation
for arbitrary valid address ranges. The combined proof inventory
covers 208 Lean modules and 838 dependency reports. Full helper
execution, the allocator and loader, provenance and independent
ISA correspondence remain open. This work uses the same local
relink and adds no signed release or timing result.

## Optimized signed release

Signed Norito `00df9543` generated Core `f578fa16…ba6c79b`. Independent source verification accepted all 2,804 obligations. The loadable optimized library (`25b4ccf4…e268cb`) has 153 Core entries, three compiler-generated routines and 11,288 instructions. [Source release](native-proof-tasks.md#signed-norito-qualification) · [Native release reproduction](../formal/native/README.md#optimized-release-qualification)

| Property | Checked coverage |
| --- | --- |
| Normal execution and memory effects | Every entry has a finite-execution proof on its stated domain. Independent replay reproduced 155 effect rows across 11 proof families and all three generated routine contracts. [Native effect replay](../formal/native/release/normal_effects.sh) |
| Call continuations | The linked register, stack depth and caller/callee instruction records cover all 274 returns, 189 internal calls and six tail calls. There are 83 paired saves and 139 paired loads of the incoming X30. Each uses the exact eight bytes starting at entry SP minus eight. The isolation proof accounts for all 726 indirect store PCs and all 87 fixed-size argument windows at 81 calls. Six calls may write through two arguments. The SHA-256 and SHA-512 compressor proofs follow 2,945 and 4,801 execution steps respectively. [Saved-slot proof](../formal/native/release/link_slot_memory_package.sh) [Register invariant](../formal/native/release/link_marks/src/main.mkt) · [Byte memory](../formal/native/release/return_sites/src/main.mkt) · [Continuations](../formal/native/release/return_sites.sh) |
| Store operands | The kernel checked the decoded address, source registers, width, and writeback against independent LLVM disassembly for all 1,614 stores, including 707 paired stores. The byte-memory model defines each written byte. The linked trace checker derives the integer-register destinations and stack-pointer adjustment for each fetched store. Five operand mutations change the predicted byte, address or writeback. [Decoder and comparison](../formal/native/release/return_sites/) · [Linked store steps](../formal/native/release/linked_store_step.lean.inc) |
| Portable native entries | Saniwa independently replayed 85 objects for this optimized image. These cover 22 base entries, 33 guards, four width and alignment entries, 16 inlined loops, four SHA padding helpers, four tail calls and two stateful encoder callers. For the tail calls, the proof checks the computed argument, the other registers including X8 and X30, the stack pointer, memory and destination PC against the signed Core. A separate 99-object bundle covers the call graph. The checked library has 18 base entries. [Portable entry generator](../formal/native/portable_goals/src/main.mkt) · [Tail-call translation](../formal/native/saniwa/tail_goals.sh) |
| Checked diagnostic selection | The checked image has 103 diagnostic blocks for 83 distinct Core fault obligations. For every block, the verifier derives the guard from the function entry or a checked execution prefix on its stated ABI domain. The proofs include field and span bounds, scalar and vector frame copying, UTF-8 validation and literal formatting. Changing the exit status in each of the 103 blocks was rejected individually. [Fault verifier](../formal/native/faults/verify.sh) · [Frame copy](../formal/native/faults/FrameCopyFaults.lean) · [Literal formatter](../formal/native/faults/FormatFaults.lean) |
| Array writes | The reader and writer proofs checked all 12 indirect store sites. Seven can execute on typed layouts. Five writer sites are unreachable for every admitted stride. The compiler may write only within the mapped output slice along the reached paths. [Machine proof and mutation controls](../formal/native/release/array_paths/README.md) |
| ABI argument and private-stack writes | For 417 indirect stores across 65 routines, the kernel executes the decoded byte write and proves preservation of the caller’s saved return address. Of those stores, 317 target an incoming loan and 100 target the private stack. The theorem uses mapped, nonwrapping loan and stack bounds. [Register origins and physical store proofs](../formal/native/release/link_marks/) |
| Signed frame specifications | All eight public frame functions have machine-result proofs against regenerated source definitions. The reader takes its input and schema from a single physical heap. All 35 reader paths return the source result in the 24-byte option and preserve both loans. The two frame writers compare the returned option and the full caller buffer using the linked CRC helper’s output. The helper proof covers its 984 instructions and rejects 51 mutations. [Frame contracts](../formal/native/release/frame_contracts.sh) · [Hardware CRC](../formal/native/release/crc_bindings/README.md#crc64-copy-and-returned-checksum) |
| Read-only hardware CRC | The physical helper proof starts with the scalar prologue, follows the 16-, 8-, 4-, 2- and single-lane folds, and checks the final scalar table reads and return. Each selected vector load consumes its portion of the input exactly once. The count and data witnesses identify the physical tail pointer, remaining bytes and Barrett residue on the same execution. Every modeled return agrees with CRC64-XZ for its mapped input. [Read schedule](../formal/native/release/crc_read_schedule.sh) · [Complete helper](../formal/native/release/crc_full_read.lean.inc) |
| Streaming CRC byte update | A Saniwa proof covers all typed values of the previous CRC and incoming byte for the 13 instructions of `frame::extend_crc`. Lean normalizes the native and Core nibble lookups in its kernel. Four counterexamples cover a shifted operand, a missing complement, changed lookup data and a changed source return. [Proof script](../formal/native/saniwa/crc_step.lean.inc) · [Counterexamples](../formal/native/saniwa/counterexamples/README.md) |
| Physical frame reader | The 83 instructions of `frame::open_frame` yield the signed 24-byte option in all 35 modeled paths. The CRC call uses the original input at the signed payload offset and its exact remaining length. The proof covers bypass and rejection paths, and preserves memory outside the result and the private 160-byte stack window. [Physical reader and mutation checks](../formal/native/release/frame_open_physical.sh) |
| UTF-8 results | For every pair of 64-bit span bounds, the public validator’s W0 agrees with the two signed return clauses. The proof covers scalar and 16-byte SIMD execution on the same mapped byte slice. The private word scanner separately agrees with its signed scan definition. The checkers rejected 29 changed machine instructions and four changed source specifications across the two gates. [Public validator](../formal/native/release/utf8_result.sh) · [Private word scanner](../formal/native/release/utf8_paths/README.md) |
| Byte-slice string results | Signed success and failure contracts cover all layouts, all 24 bytes of the reader result, exact output bytes and unchanged memory on rejection. The proof covers all 46 reader and 30 writer instructions. Of 134 instructions in the linked prefix decoder, 110 are on admitted paths and 24 are unreachable under the entry bounds. The linked span writer checks all 11 prefix encodings and its disjoint copy on the returning Darwin `memcpy` path. [String contracts](../formal/native/release/string_results.sh) · [Span writer](../formal/native/release/span_writer_result.sh) |
| Field, byte, length and count operations | The field and byte readers cover all 101 instructions in the two public entries and the shared span reader. Their two writers cover all 28 public instructions. The length and count readers select the mode of the same 134-instruction prefix decoder, forward the hidden return pointer and verify all 24 result bytes. [Span readers](../formal/native/release/reader_paths/) · [Span writers](../formal/native/release/span_writer_result.sh) · [Length and count](../formal/native/release/reader_paths/) |
| Tagged values and byte-slice encoder | The six signed Option and Result helpers and public routines cover 382 instructions and the full 32-byte read result. The 51-instruction byte-slice encoder calls the validator and span writer directly, and its 48 control cases establish the signed cursor, failure, marker and byte effects. [Tagged values](../formal/native/release/tagged_paths/) · [Stateful byte-slice encoder](../formal/native/release/encoder_span_result.sh) |
| Owned Text assignment | The signed `text::assign` proof obtains the UTF-8 verdict from the physical input descriptor and checks the returned flag, stored length and copied bytes. Failure preserves the full caller heap. The checker covers 40 reachable caller instructions and rejects 17 native mutations. [Assignment checker](../formal/native/release/text_assign_result.sh) |
| Stateful field and byte writers | On the UUID-enabled library `25b4ccf4…e268cb`, Saniwa independently replayed the concrete `encoder::write_field` and `encoder::write_bytes` theorems. Across their 48 caller control cases, they prove the cursor, flags, every prefix and payload byte, unchanged bytes outside the write and original heap on refusal. The verifier regenerates the closed goals from the signed Core and linked words, authenticates the source and compiled dependencies of the concrete `put_span` proof, and checks both supplied terms with the endpoint theorems absent from its base. It rejects exchanged proofs, a false term with a valid envelope, and substituted source or compiled definitions. The domain requires typed disjoint loans, nonwrapping mapped extents, a private stack and returning Darwin `memcpy` with its copy contract. These two objects are qualified separately from the 85-object release aggregate. [Concrete Saniwa replay](../formal/native/saniwa/span_concrete.sh) · [Kernel admission](../formal/native/saniwa/ConcreteAdmission.lean) |
| Prevalidated Text writer | The library's `text::write` proof reads the length from the physical Text object, checks the fixed and three compact prefix widths, and proves the signed result and every caller-visible output byte. It includes undersized outputs and a stored length above 65,535. All 47 instructions in `encoder::write_text` compose with that proof across 24 layout, failure, marker and return combinations. The gate checks 21 native mutations and two changed source clauses. [Owned Text and encoder](../formal/native/release/span_writer_result.sh) |
| Public owned-string call sequence | The start, write and seal proof forwards the same output bytes and updated cursor through the three library calls. It checks both result registers for every return and the unchanged seal input on refusal. The joined proof decides admission from the signed offset and compact-width definitions for every stored length, alignment and mapped output capacity. Refusal returns zero and preserves the original caller heap. On success it checks the scalar cursor, the complete frame against the original schema and owned bytes, and all memory outside the output. For every admitted request the proof constructs the linked hardware CRC execution from the actual call registers. Every modeled return gives the same frame, including at the 65,535-byte owned Text limit. [Public encoder composition](../formal/native/release/prepared_seal.sh) · [Complete frame](../formal/native/release/prepared_frame.sh) · [Assignment through physical frame output](../formal/native/release/prepared_crc_machine.sh) |
| Prevalidated strings | On an Apple M4 Max, the compiler with signed-shift scheduling reproduced the separately linked benchmark executable `aa1ac21d…94e6e42` byte for byte. All 272 fresh case/process medians favored Makoto on both clocks. Median CPU speedups by case were 3.25×–4.47× for 0–63 bytes and 1.48×–3.58× for 64–65,492 bytes. The verifier checked all ten encoder paths and matched the Rust checkout, crate source and compiled archive to the benchmark build. [Measurements and comparison](../examples/norito/benchmark/typed.md#native-proof-rebuild-on-december-4-2026) |

The remaining S3 requirement is one source-to-machine functional refinement checked by Saniwa across every reachable entry, fault and call on its machine domain. The source Ofuda records S0. [Compiler assurance stages](../kotowari/05-toolchain.md#72-path-to-verified-code-generation-future)

## Archived report cross-check

The table records local archived outputs for signed Norito revision `5d44e69281dcc1b52056e0fe1913ba0489f5c8ad`. This inventory inspected the report fields and their producing drivers. A fresh qualification run requires the matching compiler, certificate, source revision, target ABI and images. The archived checked-build report records Lean 4.30.0. [Toolchain pin](../formal/lean/lean-toolchain) · [Image reproduction and mutation controls](../formal/native/README.md)

| Report under `target/norito-native` | Recorded scope |
| --- | --- |
| `qualification-a2/coverage.json` | 2,747 accepted source obligations, 147 Core entries checked on stated domains, 3 generated routines and 11,400 reachable instructions. Image SHA-256 `8b7d60b4db8da6fb86848be448c5a9b19cabe80372f3c04439911d63d0360f44`. |
| `release-complete/release.json` | 147 normal-return entries, 3 generated routines and 11,141 instructions. Image SHA-256 `7995f3124b32156b99df2491570ee8afc434de10da7570d2467cb9b6b93213a3`. |
| `release-call-sites/composition.json` | Of 192 internal transfers, 175 establish the callee's domain and 17 are unreachable on the admitted domain. Of 58 direct Darwin transfers, 17 establish the import domain, 10 are unreachable and 31 select the guard-mismatch path. |

All three archived reports set `whole_package_functional_refinement` to false. The backend remains at source assurance stage S0. Independent replacement of these Lean dependencies would need to validate bit-vector obligations, instruction decoding and execution, memory effects and control flow, composition across calls, the Darwin ABI and selected library contracts, and binding to the exact released binary. [Stage and remaining obligations](../formal/native/README.md) · [Scalar proof contracts](../formal/native/core_proofs.md)

## Streaming API revision

On signed Norito revision `cf2f34d6`, the streaming API and its dependencies contribute 153 Core entries to the Darwin release image `e124efbe…b618dc`. The bounded header reader and its wrapper return within 262 and 264 linked instructions respectively, including the two native reads of little-endian words. Their functional proof checks acceptance, every field, the caller-supplied limit and malformed inputs. The arbitrary-seed CRC range proof covers both invalid ranges, the empty identity, every payload and table access, and the exact instruction count for a positive range. The current-pin progress index records each admitted function and its image identity. [Streaming header](../formal/native/release/frame_paths/README.md#bounded-header-reader) · [CRC range](../formal/native/release/streaming_crc/README.md) · [Progress inventory](../formal/native/release/library_progress.sh)

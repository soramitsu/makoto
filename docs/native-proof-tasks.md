# Native source proof tasks

An unlocked package without a proof profile uses the embedded Makoto arithmetic
witness checker. Checking, emitting code, building and running require complete
replay and an empty assumption ledger. An unsupported definition or unproved goal
stops a native build. A release records its selected profile and the evidence
needed for independent verification.

Packages using the Lean profile, `saniwa/0.1`, send any remaining goals to Lean
after native replay. For this profile, Lean checks the entire regenerated package
when the embedded checker cannot admit its definitions. The machine-code audits
in `formal/native` have their own Lean dependencies.

## Assurance status on 2026-12-22

The [charter](../kotowari/00-charter.md) still places both profiles at
**S0**. In particular, a successful source replay cannot set
`verified_codegen = true`. That requires S3.

| Area | Evidence in this checkout | First remaining obligations |
| --- | --- | --- |
| Machine code | [Execution paths and permissible choices](#arm64-execution-paths-and-permissible-choices-on-2026-12-22), [register and memory comparison](#arm64-register-and-memory-comparison-on-2026-12-22), [concrete execution](#arm64-concrete-execution-on-2026-12-22), [joint runtime qualification](#arm64-joint-runtime-qualification-on-2026-12-22), [execution programs and runtime checks](#arm64-execution-programs-and-runtime-checks-on-2026-12-21), [inner paths and execution effects](#arm64-inner-paths-and-effects-on-2026-12-21), [execution call arguments](#arm64-execution-call-arguments-on-2026-12-21), [barrier and register proofs](#arm64-barrier-and-register-proofs-on-2026-12-21), [dispatch and counterexamples](#arm64-dispatch-and-counterexamples-on-2026-12-21), [regenerated Sail model](#arm64-sail-regeneration-on-2026-12-21), [instruction bodies and general prefixes](#arm64-instruction-bodies-on-2026-12-20) and [full fixed-input execution](#arm64-retail-trajectory-on-2026-12-20) | Prove raw extraction, all reachable executions, primitive contracts and runtime preconditions. Close exception entry, rollback and completeness of the uninstrumented observations. Extend the argument to the loader, external calls, exceptions and other inputs. |
| Memory and host boundaries | [Entry lifetimes and GMP](../formal/native/reconciliation/heap-prefix.md), [vector storage](../formal/lean/audit/S1/README.md#vector-reservation-and-storage) and [host contracts](../formal/lean/audit/S1/Host.lean) | Establish pointer provenance and storage transitions for all instructions, allocations and failure paths. Prove that the actual runtime, including synchronization and cancellation, implements its contracts. |
| S1 | [Control, ownership and interleavings](#s1-control-ownership-and-interleavings-on-2026-12-22), [unified package replay](#s1-unified-package-replay-on-2026-12-22), [mixed counter execution](#s1-mixed-counter-execution-on-2026-12-22), [aggregate checker](#s1-aggregate-checks-on-2026-12-22), [combined checker](#s1-combined-package-check-on-2026-12-22), [whole-word loans and boxes](#s1-whole-word-loans-and-boxes-on-2026-12-21), [general scalar Core](#s1-general-scalar-core-on-2026-12-21), [complete counter inventories](#s1-complete-counter-inventories-on-2026-12-21), [release and loop checks](#s1-release-and-loop-checks-on-2026-12-21), [typed execution with nested loans](#s1-control-and-loans-on-2026-12-21), [published receipts and loan calls](#s1-release-bytes-and-borrowed-calls-on-2026-12-21), [mixed-width procedures and nested loans](#s1-scalar-procedures-and-nested-loans-on-2026-12-20), [ownership](#field-ownership-and-release-checks-on-2026-12-20) and [program theorems](../formal/lean/audit/S1/README.md) | Connect the general control theorem to complete data, loan, destruction, intrinsic and interleaving semantics. Prove correspondence with the actual Rust checker and interpreter. |
| S2 through S4 | [Trusted source components](native-proof-soundness.md) and [native inventory](arm64-qualification-inventory.md) | Validate source lowering, prove backend and runtime refinement, then verify the self-hosted compiler and verifier. Whole-package functional refinement of Norito remains open. |
| Services and performance | [Releases, applications and Rust comparisons](#services-frameworks-and-linux-on-2026-12-20) | Resolve the strict writer differences, finish both Linux profiles and compare deployed applications. Exercise ordinary compiler optimizations without relying on the opt-in ARM64 specialization. Run the [performance gates](../kotowari/09-services.md#6-performance-gate) on a physical x86-64 host. |
| Security and release | [Local checks and workflow](../examples/0.2/DEFINITION-OF-DONE.md) | Verify timing and leakage properties under a stated threat model, obtain independent checker, certificate and specification review, and qualify sustained production workloads. A comparative security claim also needs the equivalent Rust threat model. |

### ARM64 execution paths and permissible choices on 2026-12-22

The deterministic candidate cannot reproduce every result allowed by
unrestricted Sail. The [choice proof and reset experiment](../formal/native/reconciliation/semantics_choices.md)
show why. Word `0xc87f0441` encodes `LDXP X1,X1,[X2]`. The provisional
`UNDEF` reply leads to PC `0x200`. The permitted `NOP` reply leads to
PC `4`. Both policies satisfy all 277 checked assertions. The Lean proof
shows different normalized early exits for all 4,096 overlapping register,
width and acquire combinations. The two native builds demonstrate the
resulting PC difference on four words and agree on a fifth control.
The native runs do not execute a second Sail interpreter.

Two goals remain meaningful. Prove correspondence under a shared
resolution of unspecified choices, and prove that every generated
behavior is permitted by unrestricted Sail. The earlier finite results
and the following proofs do not yet establish either goal for all inputs.

| Check | Measured result | First remaining proof |
| --- | --- | --- |
| [Ordered decode and wrapper execution](../formal/native/reconciliation/semantics_decode.md) | All 19 groups and 3,939 ordered clauses connect to 30 terminal bodies or 3,909 inner decoders. All 24 IT-sensitive fetch conditions derived. Includes 11,235 call sites and 2,573 targets | Prove the input adapters and the actual body effects for every target |
| [Compiled control flow](../formal/native/reconciliation/semantics_ir.md) | The printed LLVM module recompiles to the identical policy object. The Lean checker accepts 16,240 bodies, 755,759 blocks and 955,530 edges. No direct use before reset in 495,834 operands of 240,815 managed cells | Justify the IR projection, SSA reads, aliases and every indirect access against operational semantics |
| [Return paths](../formal/native/reconciliation/semantics_link.md) | The kernel checks 872 indexed roots and 65 transitive helpers. All 398 unchecked call sites get a clear return flag from an actual returning path in the projected model | Derive path existence from real C execution. Establish divergence and external behavior |
| [Exception writes](../formal/native/reconciliation/semantics_pending.py) | 59,946 possible starts, six explicit catches outside the decoder closures. All 17 writes to hidden results traced through all 24 callers of the six affected functions | Prove actual ownership of the pointees released by destructors and the full allocation history |
| [Flag, tag and cleanup](../formal/native/reconciliation/SemanticsABI.lean) | 8 tag stores and 128 payload transfers. The combined wrapper proof derives clear entry and preservation from the byte write bounds, disjoint layout and initial readback | Prove the concrete register, memory, string and exception regions satisfy those premises, including rollback and allocation failures |
| [Runtime operations](../formal/native/reconciliation/semantics_bits.py) | 7,787 sites across six primitives. 120 functions checked for result-pointer forwarding. 37,632 long-bitvector calls matched on each build | Establish every incoming caller pointer, width, GMP operation and canonical operand representation |

[The reached-call proof](../formal/native/reconciliation/SemanticsReached.lean)
restricts the body obligations to ordered selections with an actual
execution call, its argument vector and the corresponding exit. The
one-way theorem constructs a single resolution for all wrapper
depths, step counts and initial worlds, conditional on the allowed
body relation. The fixed-policy theorem specializes it to one result
per input. The proof checks the tag before masking private memory and
follows only the cleanup selected by the return flag. All 293 modules
passed a fresh kernel replay. Seven false ABI claims and five changes
to the new proof failed. Establish the body relation from Sail and
the C implementation, including how the environment supplies other
unspecified choices, primitive failures and input adapters.

The pinned `update_fbits` fails to clear an existing one. The
[single-bit proof](../formal/native/reconciliation/SemanticsFixed.lean)
shows the position-zero, initially-zero form used at all 4,293 call sites.
The proposed repair in `bits/update.patch` passed all 512 linked cases.
The original failed 128. The patch remains separate from the measured
policy build. The [fresh commands](../formal/native/reconciliation/semantics_ir.md#reproduce)
check both versions.

The portable command below checks the combined archive, including the
previous execution packet and the Core results below. It reconstructs
the IR analysis, compares all 293 cold Lean replay records with the
component proofs and authenticates the recorded native outputs.
It runs no archived program or compiler.

```sh
e=target/services-02
p="$e/qualification-semantics-20261222"
python3.12 -OBS formal/native/reconciliation/semantics_packet.py "$p" --jobs 3
```

### S1 control, ownership and interleavings on 2026-12-22

The [interpreter repair](../crates/makoto-interp/src/exec.rs) fixes a
validator-approved return after dropping both boxed fields of a struct.
The old interpreter borrowed each projected field, then incorrectly
reported a missing drop on the root. Dropping a pure field path now
replaces that component with a storage-free hole. Whole-root drops,
other projections and the independent return check are unchanged.
Tests include nested fields, replacement, live siblings, entry snapshots,
mutable parameters and deliberately false postconditions.

| Check | Measured result | First remaining proof |
| --- | --- | --- |
| [Control and progress](../formal/lean/audit/S1/RAW-SEMANTICS.md) | Arbitrary decoded control with all 17 statement forms. 1,046 driver positions in 48 Rust executions, including 36 exceptional or limited runs. All 192 altered observations rejected | Derive the primitive answers from the language semantics for every operation, including all faults |
| [Executable aggregate data](../formal/lean/audit/S1/RAW-DATA.md) | 27 returns and 17 faults at matching sites over 4,984 Rust ticks. 68 invalid cases rejected or faulted. All eight stale ownership diagnostics removed. Conservation proved for supported state transitions without an inventory comparison at every step | Extend the supported data language, calls, projected loans, generic intrinsics, indexed destruction and return contracts |
| [Local verification conditions](../formal/lean/audit/S1/DATA-INVARIANTS.md) | A necessary and sufficient invariant rule for safety of arbitrary decoded control under a response relation. Covers every live cut, including the cut before rejection. A two-box program satisfies the concrete rule for all distinct identities and Boolean contents. 25 modules, 105 theorem declarations and three rejected changes | Prove the actual Ukehi obligations imply the local rule and establish every Rust primitive response, including task and host effects |
| [Cooperative tasks](../formal/lean/audit/S1/COOPERATIVE-TASKS.md) | The two control representations agree for arbitrary finite scheduler prefixes under the shared primitive interface. 9,363 observations matched before and after the repair | Derive dynamic values, shared ownership transfer, host synchronization and liveness from the implementation |
| [Regression checks](../formal/native/reconciliation/semantics_packet.py) | 111 interpreter tests passed, one benchmark ignored. All 40 native proof tests passed. Seven fixtures replayed 317/317 goals. Signed revisions replayed 2,747 and 2,804 goals with empty ledgers. All 2,804 pinned Norito rows matched by ID | Derive validator and source proof soundness from the actual Rust algorithms for arbitrary programs |

The linked guides include the fresh runs. The packet binds the sources
at `75826d8b`. Run its portable Core checks from a checkout of that
revision with `p` set to the absolute packet path. The production
regressions also run on the current tree. Use one frozen source copy and
a dedicated Cargo target for the release sequences. The signed tests
require the historical objects in the three linked repositories.

```sh
x=formal/lean/audit/S1
python3.12 -OBS "$x/raw_semantics.py" --archive "$p/core"
python3.12 -OBS "$x/raw_data.py" --archive "$p/core-data"
python3.12 -OBS "$x/data_prefix.py" --archive "$p/prefix"
python3.12 -OBS "$x/cooperative_tasks.py" --archive "$p/tasks"
python3.12 -OBS "$x/cooperative_repair.py" . . "$p/tasks"
cargo test --locked --offline -p makoto-interp
cargo test --release --locked --offline -p kamotsu --test native_proofs -- --include-ignored --skip signed_norito
cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored
```

### Loop initialization and interpreter audit on 2026-12-22

The previous loop and frame readers failed on both the original and
repaired interpreters. The packet preserves those diagnostics. The
[loop audit](../formal/lean/audit/NativeProof/LOOP-INITIALIZATION.md)
now follows Ukehi's `pre_head` mask, the projected read helper and
borrowed slots. It reviews 64 Rust items and two complete modules.
All 41 flag changes failed the associated Lean proof. All 15 other
source changes were rejected. All 228 Ukehi tests passed. The
production compiler accepted and independently verified the control
and refused all seven false post-loop assertions.

[LoopInitialization](../formal/lean/audit/NativeProof/LoopInitialization.lean)
proves the one-step mask operations and supplies the initialization
premise of the loop cut for every reached state under a one-round
coverage hypothesis. Rust, Lean and the truth table matched on 162
rows. Derive coverage from the full Rust traversal and establish the
connection between the local-slot relation and the concrete interpreter.

The [frame audit](../formal/lean/audit/S1/FRAME-REPLAY.md) checks
borrowed slots, snapshots, the entry limits and the guard excluding
compact recursive folds from the embedded kernel. The five extractors
matched. All 43 Lean modules passed `leanchecker`. The refinement
extractor refused 25 source edits. Five changes to outcome conversion
each failed the downstream proof. Prove `RuntimeRefinement.Refines`
for the actual Rust calls and extend the argument to recursive structs.

```sh
python3.12 -OBS formal/lean/audit/S1/frame_replay.py --archive "$p/frames"
```

### ARM64 register and memory comparison on 2026-12-22

[Run the extended check](../formal/native/reconciliation/closure_state.md)
on the repaired policy candidate. All **2,090 earlier projection-only
targets** now have concrete comparisons. Together with the other 483,
this covers 2,573 direct execution functions. The full-bank run repeats
the direct inputs with a nonzero memory image. The [inventory](../formal/native/reconciliation/closure_packet.py)
retains the first comparison and adds register, step and memory counts
for each symbol.

From the patched checkout run the combined portable comparison with
the new packet. This includes the previous concrete comparison,
the new register, RAM, decoded atomic and conversion checks, and
the S1 results below. It validates recorded evidence and runs no
compiler. The linked guides give the fresh commands.

```sh
q=target/services-02
p="$q/qualification-closure-20261222"
python3.12 -OBS formal/native/reconciliation/closure_packet.py "$p" --jobs 3
```

| Check | Result | First remaining boundary |
| --- | --- | --- |
| [All generated register declarations](../formal/native/reconciliation/closure_execution.py) | 5,146 individual calls and 341 two-call programs. All 8,106,748 register comparisons matched, including 180 modeled exceptions | 47 functions only exited exceptionally. Prove all states and histories and correctness of the register observation |
| [Memory and tags](../formal/native/reconciliation/ClosureEffects.lean) | 27,818 matching byte accesses, 5,100 nonzero reads and 3,552 reads of another call's changed byte. All 341 pairs observed stores. 41 declarations checked | Establish allocator success or failure behavior, pointer validity and separation of the actual payloads |
| [Atomic operations](../formal/native/reconciliation/closure_atomic_proof.md) | Projected arithmetic, exact conditional write and sparse RAM result for all 11 named normal alternatives. 49 audited declarations including shared memory proofs | Establish helper and endian contracts, translation, exceptional paths, monitors and atomicity |
| [Atomic decoding](../formal/native/reconciliation/closure_atomic.py) | 264 words via the top-level A64 decoder, two states, 26 slots, 528 normal returns and 4,352 ordered byte accesses | Prove the remaining decoder paths and exception and concurrent memory behavior |
| [FPToFixed](../formal/native/reconciliation/closure_vector.md) | Projected arithmetic for 40 sites and 80 forms. Both builds passed 1,174 programs each, including 790 trapping positions | Prove common exception delivery, initial reads, primitive contracts, eight reverse conversion sites and remaining instruction families |

The six changed direct atomic paths use a selector that the tested
encodings do not supply. The separate decoder check runs the actual
encodings. More generally, a direct call does not prove reachability
through any of the 11,235 decoder call sites. Raw Sail and C semantics,
underlying operator implementations, alternate constraints and complete
runtime and loader correspondence remain open.

### S1 unified package replay on 2026-12-22

[The unified checker](../formal/lean/audit/S1/UNIFIED.md) now accepts
**37 of 37** distinct archived Core packages. [Its proof](../formal/lean/audit/S1/Unified.lean)
uses disjoint routes chosen before reading evidence. Every prior
acceptance is preserved. The common inputs are a bound, kernel model,
prelude and published package. The checker derives its goals and
matrices internally. The portable command above includes this check.

| Route | Packages | Ordinary declarations | Receipt occurrences |
| --- | ---: | ---: | ---: |
| Scalar | 12 | 30 | 81 |
| Ownership | 17 | 49 | 99 |
| Fixed aggregates | 5 | 14 | 13 |
| Mixed counters | 3 | 21 | 80 |
| Total | 37 | 114 | 273 |

The [mixed generator](../formal/lean/audit/S1/COUNTER-GOALS.md) regenerates
the 80 statements, syntax trees, classes, selectors and identities.
Lean also proved every original proposition directly. The [matrix
checker](../formal/lean/audit/S1/COUNTER-MATRICES.md) reconstructs
102 branches, 1,714 signed rows and 23,861 coefficients. No production
observation enters the mixed acceptance judgment. The observations
are used for the cross-check. Both evidence file orders passed and
148 altered packages were rejected. There are 245 distinct payloads.

The theorem covers accepted projections. Proving all raw syntax
correspondence, modeling arbitrary ownership and control flow including
destruction and task interleavings, and proving refinement of the
actual Rust checker, generator and interpreter remain necessary for
general S1. Earlier sections below record the narrower checks they
supersede.

### ARM64 concrete execution on 2026-12-22

[Run the C and Sail comparison](../formal/native/reconciliation/concrete.md)
on the repaired policy model. The [inventory builder](../formal/native/reconciliation/concrete_archive.py)
preserves every target and site count from the preceding inventory. The
2,090 targets previously marked `projection only` account for 8,802
sites and 60,643 C argument positions. All now have two measured direct
executions each. A second suite checks the 483 targets that already
had family evidence. This covers **2,573 execution targets**. Direct
calls leave decoder reachability as a separate obligation.

With the packet source patch applied, run the portable checks from the
repository root. This checks the saved evidence. The linked guides
include fresh interpreter, binary and kernel checks.

```sh
q=target/services-02
packet="$q/qualification-concrete-20261222"
python3.12 -OBS formal/native/reconciliation/concrete_archive.py \
  "$packet" --jobs 3
```

| Check | Result | Scope |
| --- | --- | --- |
| [Sail argument typing](../formal/native/reconciliation/concrete_arguments.py) | All 2,573 direct calls typechecked. Six negative files rejected | The two states use the same argument lists |
| [Independent Sail execution](../formal/native/reconciliation/concrete_bank.ml) | 5,146 cases and 168,006,559 interpreter steps. 4,966 normal and 180 exceptional endpoints matched | Ten initial modes, selected architectural state, exception kinds and byte RAM. The 47 exception-only targets are listed separately |
| [Intermediate calls](../formal/native/reconciliation/concrete_sail.ml) | 70,336 calls to 320 of 432 helpers across the original 2,090 targets. 2,097 altered traces rejected | This separate run checks each request before consuming the C reply |
| [RAM](../formal/native/reconciliation/concrete_ram.md) | 3,878 ordered byte reads and 4,788 writes in 513 cases. 28 declarations checked | Fresh RAM, all measured reads zero. Byte loop theorems allow arbitrary starting memory |
| [Integer projections](../formal/native/reconciliation/concrete_scalar.md) | 127 targets, 24,384 post-states and 312 bank routes. 17 declarations checked | Projected instruction semantics and direct C trials |
| [Vector and floating point](../formal/native/reconciliation/concrete-vector.md) | 174 targets, 7,825 programs and 2,538,715 observations per model. The packed proof covers 48 decoder sites and 110,592 selector and register combinations | 565 sites reached, three shadowed from initial SEE zero. Per-lane primitive agreement required |

[Trace transfer](../formal/native/reconciliation/ConcreteInteraction.lean)
and [context equivalence](../formal/native/reconciliation/ConcreteContexts.lean)
cover related stateful hosts, partial replies and divergence. The replay
checked 18 declarations and eight false controls. To establish full
Sail-to-C equivalence, connect the raw programs to these semantics,
prove the helper and storage contracts and establish agreement for every
reachable history. The trials do not cover every state, memory pattern,
exception path or decoder input. The observation machinery and runtime
still need a general proof.

### S1 aggregate checks on 2026-12-22

[The extended checker](../formal/lean/audit/S1/AGGREGATE.md) now handles
**34 of 37** archived packages in one formal checker. It checks 93
user declarations, 193 of 273 receipt occurrences and 165 distinct
payloads in accepted packages. The added cases cover fixed byte arrays,
nested record paths, repeated stores, multiple roots and earlier-ranked
whole-root calls. All five definition blocks, 13 statements and 13
matrices matched the production observations. The Lean replay checked
12 modules over 430 dependencies and audited 141 declarations. The
controls include 35 package and 78 row mutations.

The portable reproduction command above includes this audit. The
[aggregate guide](../formal/lean/audit/S1/AGGREGATE.md#reproduction)
gives the separate Lean and archive commands. Acceptance proves the
projected execution results for all admissible inputs, including finite
cuts and allowed writeback orders. The three excluded packages have
21 user declarations and 80 receipts. They combine scalar counters and
nested slice loans.

### S1 mixed counter execution on 2026-12-22

The [mixed counter audit](../formal/lean/audit/S1/COUNTER-EXECUTION.md)
uses the [counter reader](../formal/lean/audit/S1/CounterRead.lean) and
[execution theorem](../formal/lean/audit/S1/CounterAll.lean) to cover the
three remaining packages through a separate Core judgment. They
account for all seven user declarations per package, including the
helper, scalar countdown, mutable dispatcher and nested slice calls.
The proof handles all admitted array contents, valid counters and
a fresh choice of writeback order at each dispatch. It connects
the two machines at the call and covers both directions of the
[single-pass loop transformation](../formal/lean/audit/S1/CounterWindow.lean).

The [packet theorem](../formal/lean/audit/S1/CounterPacket.lean)
binds the execution and evidence claims to the same canonical Core.
Execution takes no receipt premise. All three definition blocks are
regenerated. The [arithmetic check](../formal/lean/audit/S1/CounterEvidence.lean)
uses production observations for statement strings, classes, selectors
and signed matrices. The check replayed 80 receipts across 102
branches, including six prepared field-slice receipts. The audit
checked nine modules over 275 dependencies, audited 330 declarations
and rejected 59 Core mutations, 27 package and reader edits and 240
row mutations.

Across both routes, all **37 archived packages** now have execution
proofs for their projections and all **273 receipt occurrences**
replayed. The combined checker regenerates the obligations of 34
packages. Regenerating the other three sets of obligations directly
from Core, proving correspondence with production generation, checking
and execution, and covering arbitrary Core constructs remain open.
This remains S0.

The [counter driver](../formal/lean/audit/S1/counter.py) runs in the
portable command above. To reproduce it separately, use the paths
in the [aggregate guide](../formal/lean/audit/S1/AGGREGATE.md#reproduction)
and its `set --` command, then run

```sh
packet="$e/qualification-concrete-20261222"
python3.12 -OBS formal/lean/audit/S1/counter.py "$@" \
  --aggregates "$packet/core" \
  --recognized "$e/qualification-retry-20261221/recognized-release" \
  --archive "$packet/core-counters"
```

For a fresh Lean and `leanchecker` run, replace `--archive DIR` with
`--jobs 2 --work FRESH_DIR`.

### ARM64 joint runtime qualification on 2026-12-22

Both Armv9.4-A candidates integrate the arithmetic right shift repair and
positive MOPS choices. The second adds a separate constraint policy.
[Build and replay instructions](../formal/native/reconciliation/integrated.md)
include commands for both complete objects, the retail workload, Lean
and the individual suites. The parent evidence still describes the old
model, including its failures. Neither candidate changes an installed
runtime or a release.

With the source patch applied, reproduce the portable checks from the
repository root. The last argument is optional and points to the
separately unpacked recordings.

```sh
q=target/services-02
packet="$q/qualification-integrated-20261222"
python3.12 -OBS formal/native/reconciliation/integrated_archive.py \
  "$packet" --jobs 2 --records "$packet-recordings"
```

The portable check reconstructs tables, Lean sources, evidence and
expected reports. With recordings it hashes all 105 streams in each run.
Fresh execution, compilation and kernel checking use the linked guides.

| Check | Measured result | Boundary |
| --- | --- | --- |
| [Uninterrupted retail execution](../formal/native/reconciliation/integrated_retail.py) | Each object matched 20,069,979 instructions and 1,303,714,456 packet bytes in 33 segments, ending at `0x340000000` | Single retail image with instrumented callbacks |
| [Independent instruction replay](../formal/native/reconciliation/integrated_runner.py) | Both recordings checked from boot through all 96 published bytes, 18,993,364 bank changes and 20 rejected mutations per recording | Native Lean execution of the fixed image |
| [Shift and memory proofs](../formal/native/reconciliation/integrated_proof.md) | 8,448 ASR selectors, ten MOPS arms, first faults, final registers, overlapping and wrapping copies. 164 audited declarations including reused results | Selected choices, bounds, GMP, storage and memory contracts |
| [Reset memory trials](../formal/native/reconciliation/integrated-memory.md) | 1,536 programs and 13,664 instructions per object, plus 2,112 negative programs on the policy object | Physical four-bit allocation tags are unspecified |
| [Constraint assertions](../formal/native/reconciliation/integrated_constraints.py) | 277 guarded calls compared with Sail. The old default fails 194 membership tests. Nine revised keys pass all 277. The policy object raises the expected exception on 28 formerly blocked A32 User returns | Fixed choices among allowed replies, 11 unguarded calls checked for unchanged fallback |
| [Scalar FP decoding](../formal/native/reconciliation/IntegratedFloat.lean) | 14 decoders, 56 static calls, 40 reached sites, 1,056,768 argument and fault checks | Separate entry probe, recorded rounding and feature choices |
| [Scalar FP execution](../formal/native/reconciliation/integrated-float-trials.md) | 6,381 programs and 2,789,767 instructions per object. All 65,536 binary16 patterns at 20 integer conversion forms matched | Exact integer reference and reset trials, other widths sampled |

The [comparison](../formal/native/reconciliation/integrated_correspondence.py)
regenerates the 933 graphs for 2,573 targets, 64 count bodies and 2,509
value comparisons from the shared definitions. All 3,909 decoder
definitions and all execution bodies match across the two builds and
the repaired dispatch translation. The [policy replay](../formal/native/reconciliation/integrated_lookup.py)
rebuilds 92 modules and audits 679 declarations. It updates both decoder
and operand reply tables. [The step proof](../formal/native/reconciliation/IntegratedMachine.lean)
covers every finite prefix, completion and the unique result of the
normalized value programs under the primitive contracts.
[Dispatch](../formal/native/reconciliation/IntegratedDispatch.lean)
retains the actual call site and arguments. [The local simulation
theorem](../formal/native/reconciliation/IntegratedBridge.lean)
reduces the remaining call correspondence premise to an execution path,
initialization, related transitions and a return observation.

The [inventory](../formal/native/reconciliation/integrated_archive.py)
in `targets.csv` now has 483 targets with additional family evidence.
The remaining 2,090 have 8,802 sites and 60,643 C argument positions
with general projection evidence only. Scalar half-precision conversion
in `execute_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd`
is the largest remaining family by site count, at 32. The raw reader
semantics, concrete transition simulation, primitive calls, allocation
and GMP lifetimes, exception entry, rollback and observation completeness
remain open. The [ARM64 inventory](arm64-qualification-inventory.md)
still governs whole-machine claims, including the loader and other inputs.

### S1 combined package check on 2026-12-22

[The all-declarations theorem](../formal/lean/audit/S1/CombinedCore.lean)
covers the unit entry and every ordinary function in the accepted scalar
and mixed ownership fragments, including unused functions. It starts at
the formal Core and receipt check. It proves termination and the declared
postconditions for admissible inputs, with completion of finite cuts.
The mixed path follows whole U32 loans, reborrows and box payloads through
calls, ranked loops and branches, checks move sites and proves that local
owner slots are empty on return. The dispatch choice uses the Core alone
and does not retry a failed check in another fragment.

The [Core reproduction guide](../formal/lean/audit/S1/COMBINED.md) gives
the fresh build, verifier and census commands. The portable command above
checks both archived reports. The audit rebuilt 27 modules over 340
dependencies and checked 301 declarations. All 26 main packages and
152 receipts replayed in both file orders. The wider archive has **29
of 37 packages**, with 180 of 273 receipt occurrences in accepted
packages. Three new releases reproduced with their locks. The production
controls rejected 17 false goals, six ownership changes and three
damaged witnesses.

All eight excluded packages reach decoding but fail goal generation in
this checker. They require fixed arrays, record paths or slices. The
arithmetic kernel model, production generation and execution correspondence,
general aggregate loans, partial moves, physical destruction, concurrency
and remaining intrinsics are open. This result does not establish S1 for
arbitrary Core programs.

### ARM64 execution programs and runtime checks on 2026-12-21

The [execution program guide](../formal/native/reconciliation/execution-programs.md)
gives the fresh proof commands and the exact scope of each comparison.
The [inventory](../formal/native/reconciliation/effect_inventory.py)
checks the target, decoder and site identities against the 11,235
ordered calls. These results use the repaired Armv9.4-A output. The
older optimized translation still fails the reachable MOVS case.

* The projected action graphs cover all 2,573 targets. They contain
  22,799 visible actions and 8,268 decisions. The graph proof requires
  shared choices and compatible responses, including clear returns
  from unchecked helpers.
* The 2,509 targets outside the earlier count proof now have paired
  programs with values. The 11,059 sites use 73,481 C argument positions.
  The comparison covers 1,500 distinct programs, 3,133 loops and 25,061
  guarded result uses. The table includes every SVE and SME execution
  in this population. [EffectExecution.reached](../formal/native/reconciliation/EffectExecution.lean)
  connects the table to the argument and return proofs. The combined
  build checked 87 modules and 654 declarations. The [lookup proof](../formal/native/reconciliation/EffectLookup.lean)
  selects the appropriate theorem at all 3,909 decoder indices.
  It restricts the ABI premise to actual arguments and input state.
  Its cold build checked 89 modules and 660 declarations.
* The [parameter check](../formal/native/reconciliation/effect_bindings.py)
  finds 46,669 formal references. Each of 33,300 same-type swaps
  changes the structural occurrence order. The [extension proof](../formal/native/reconciliation/effect-extension.md)
  derives the size premise for all 20 extension calls from the
  reached decoder path. The [selector proof](../formal/native/reconciliation/effect-selectors.md)
  does the same for the 25 computed DUPQ and XAR calls. All 120
  single-loop calls now have the required operand proof.
* [Word checks](../formal/native/reconciliation/effect_runtime.py)
  cover 353 arithmetic and complement masks. The [width reader](../formal/native/reconciliation/effect_widths.py)
  checks 4,582 explicit fixed-bit conversions in 1,610 targets. It uses
  local producer and primitive type contracts. Dynamic representations,
  reaching writes and runtime semantics still need proofs.
* [Signed conversions](../formal/native/reconciliation/effect-ranges.md)
  account for 16,850 narrowing expressions in 2,146 targets. The
  reader checks 16,854 visits against 502 interval trees. The [caller
  proof](../formal/native/reconciliation/effect-arguments.md) derives
  721 bounds at 662 sites, including 32 with the zero choice for
  unknown integers. Under the producer and representation contracts
  every related value round-trips through a signed 64-bit word.
  The LP64 runtime passed 606 round trips and nine outside-range
  controls, including every interval endpoint.
* [Vector](../formal/native/reconciliation/effect-vector.md),
  [predicate](../formal/native/reconciliation/effect-predicate.md),
  [remaining single-loop](../formal/native/reconciliation/effect-remaining.md),
  [PNEXT](../formal/native/reconciliation/effect-search.md),
  [A32](../formal/native/reconciliation/effect-a32.md) and
  [instrumented MOPS](../formal/native/reconciliation/effect-mops.md)
  results add 418 disjoint targets at 2,201 calls and 12,390 positions.
  The four SVE groups passed 44,900 enabled and 346 disabled native comparisons. Including the
  earlier count group gives 482 targets with additional family evidence.
  The other 2,091 targets at 8,858 sites have only the general projection.
  The largest of those by site count is the A64 integer floating-point
  conversion target with 56 sites.
* The original arithmetic shift runtime produced SIGFPE on a negative
  word shifted by more than 32. The separately clamped runtime passed
  77,680 normal trials and 448 branch trials. The 28 User-mode
  exception-return assertions remain a distinct blocked outcome.
* The pinned copy and set stubs choose zero. At 450 instrumented
  inputs this led to 252 invalid slices and 168 zero-width store
  requests. The other stages were empty. A separate candidate
  completed all 450 trials under the memory contract. Both runtime
  repairs are review patches. Neither changes the pinned evidence.
  Loop cutoff aborts in the guarded model.

The first open proof families are semantics of the two raw readers,
primitive implementations, initialization and live storage, the link
from raw evaluations to range proofs, MOPS size choices, exception entry and rollback.
The [ARM64 inventory](arm64-qualification-inventory.md) still governs
whole-machine scope. The projection does not license a code generation
claim. The broader release gates in the table above remain open.

### S1 whole-word loans and boxes on 2026-12-21

The [loan proof](../formal/lean/audit/S1/OPEN-LOANS.md) starts with
the formal package checker, checks ordered receipts and tracks
mutable and shared U32 roots through branches, loops, calls, reborrows
and decreasing self calls. It recovers source call positions and modes
and proves strict descent, exclusion, restoration and the frame property.
The new main example transfers through two calls. Eleven builds were
verified and reproduced with their locks. The audit checked 75 receipts,
334 declarations and 218 VM refusals.

The [box proof](../formal/lean/audit/S1/OPEN-BOXES.md) derives a joint
ownership execution for every completed payload run accepted by the
linear fragment. It synchronizes control and child replies and proves
that no local owner remains. Three releases gave seven receipts,
198 audited declarations, 46 VM refusals and 13 production refusals.
The split example covers every triple of U32 inputs.

An [additional structural check](../formal/lean/audit/S1/BOX-AGREEMENT.md)
now establishes agreement of each live boxed payload with its word
slot at every local transition of the synchronized execution. All
three box packages passed the stronger profile. Eight new modules
included 72 audited declarations. Calls remain atomic in the
caller’s ownership trace.

These are separate formal interpretations. The next obligations include
cross-frame ownership, combined loans and moves, actual heap destruction, field and slice projections, tasks,
intrinsics, and correspondence with production goal generation, checking
and interpretation. See the [soundness audit](native-proof-soundness.md).
Both profiles remain **S0**.

For the combined archived replay use a clean checkout with the enclosed
source patch applied, as described in the archive README. The parent
packets are nested. The reader reconstructs proof inputs and checks
the saved reports, without executing Lean or native binaries.

```sh
review="$PWD/target/services-02/qualification-effects-20261221"
python3.12 -OBS formal/native/reconciliation/effect_archive.py "$review" --jobs 2
```

### ARM64 inner paths and effects on 2026-12-21

The [decoder qualification](../formal/native/reconciliation/inner-paths.md)
starts from entry to a surviving inner decoder in the repaired Sail 0.19
translation. The [original optimized translation](#arm64-dispatch-and-counterexamples-on-2026-12-21)
still has a reachable counterexample. Where the Sail source allows
choices, this comparison uses a permitted choice matching C. It gives
a one-way result on those choices.

* The 3,909 inner decoders have 7,348 early events and 11,235 calls.
  The independent control-flow pass checked 894,259 normalized C lines,
  18,716 event locations and 20,180 unreachable match failures. There
  are 10,837 immediate pending-flag tests after execution calls. For the
  other 398, the audit follows 199 entry points through 740 definitions
  without direct flag references, under the external-call contract.
* [Decoder requests](../formal/native/reconciliation/InnerLocations.lean)
  match all 88 early helper sites and 196 arguments in order. The
  [combined theorem](../formal/native/reconciliation/InnerRealized.lean)
  derives the path, exception and successful-read preservation results
  for the projected state. The 64-module replay checked 506 declarations.
  The [system permission trial](../formal/native/reconciliation/inner-system.md)
  matched all 1,015,808 returning combinations of the 17-bit key, current
  EL and E2H. A child process checked one of the 4,096 keys that reach an
  assertion when the helper is called directly.
* The [availability partition](../formal/native/reconciliation/inner-replies.md)
  covers 11,063 direct cases and 172 with additional conditions.
  Successful early guards and the gate supply 104. The [SIMD](../formal/native/reconciliation/inner-expand.md)
  and [mask](../formal/native/reconciliation/inner-masks.md) proofs supply
  5 and 27. The [primitive proof](../formal/native/reconciliation/inner-primitive.md)
  covers 12 five-bit scans and 24 IT sites. The IT sites require a
  corresponding normal T16 fetch with matching instruction and nRW.
* [The invocation proof](../formal/native/reconciliation/InnerInvocation.lean)
  joins those families to the same ordered decoder tables. At every
  reached call it derives `atCall` and a shared vector of the required
  length. It covers all **11,235 call sites and 74,449 positions** in
  this model, subject to the stated architectural inputs and conditional
  Thumb fetch requirement. The argument check covers 81 modules and 633
  declarations with seven false propositions.
* [Caller cleanup](../formal/native/reconciliation/InnerCompletion.lean)
  binds all 11,235 labels to 261 return summaries, including the exact
  call-graph entry at each unchecked return. It lifts a target refinement
  through the selected caller cleanup under the graph and runtime
  contracts. Actual target behavior remains a premise here. The combined
  replay checks 84 modules and 644 declarations, including the argument
  proof. Three false statements test the two return modes and graph bound.
* [Selected execution](../formal/native/reconciliation/InnerSelected.lean)
  covers **64 of 2,573 targets** at **176 calls** and 968 argument
  positions. It includes the access decisions and X, Z, P and NZCV
  effects for SVE pattern counts. The [effect](../formal/native/reconciliation/inner-effects.md)
  and [access](../formal/native/reconciliation/inner-enable.md)
  trials include 89,600 enabled operations, 64 disabled cases and
  24 EL3 observations.

The other **2,509 targets** remain outside this execution proof.
The extractor and bindings, architectural read bank, primitive contracts,
exception entry and transaction rollback, defined C execution and allocator
behavior remain trusted or open. Complete top-level dispatch, compiled
execution, loader and trace correspondence remain open as well.

### S1 general scalar Core on 2026-12-21

[OpenCore.sound](../formal/lean/audit/S1/OpenCore.lean) covers every
program accepted by the formal scalar package checker, including
mutable locals, nested ranked loops, lower-ranked calls and decreasing
self recursion. It connects canonical Core and Ofuda decoding, the
regenerated claims and evidence replay to execution for the unit entry
and all admitted procedure inputs. The structural traversal budget is
a parameter in the general mode. At 32 this mode agrees with the
earlier structured checker. The termination proof uses no fixed runtime
iteration bound. The machine proof relates finite prefixes, faults and
cuts to S1 runs and successful returns to the evaluation rules.

The [cold rebuild](../formal/lean/audit/S1/OPEN-CORE.md#reproduction)
compiled and independently checked 259 Lean modules, including 19 new
modules. The audit examined 146 declarations and six transitive dependency
sets. The VM accepted Count, Guarded and Nested with 8, 8 and 12 receipts
and rejected 36 negative cases. Count also has an all-byte input theorem.
A 45-statement variant succeeded at 64. The false assertion generates
nine goals and cannot pass any of the three modes.

The formal checker assumes its arithmetic kernel model. It checks the
specified identities and ordered claims. It gives no guarantee about
signatures, all metadata or the provenance of the supplied build and
prelude. Private procedures require admitted inputs, which may be absent.
The raw observation equivalences alone give no safety guarantee for an
unaccepted program. General S1 still requires non-scalar ownership,
borrowing, destruction, intrinsics, scheduling and correspondence to
production lowering, certificate checking and execution.

For both milestones, restore the source from `changes.patch` as described
in `qualification-inner-20261221/README.md`. In that clean tree let `root`
be the absolute path of the unpacked evidence directory. Recheck the
pinned data and archived logs with

```sh
python3.12 -OBS formal/native/reconciliation/inner_archive.py "$root" --jobs 2
```

This command does not invoke Lean or a native model executable. For fresh
proofs and trials use the [ARM commands](../formal/native/reconciliation/inner-paths.md#reproduction)
and [S1 commands](../formal/lean/audit/S1/OPEN-CORE.md#reproduction).
Module and declaration totals include shared dependencies.

### ARM64 execution call arguments on 2026-12-21

The [ordered site proof](../formal/native/reconciliation/execution-sites.md)
fills all **5,848** previously open positions in 2,901 calls. For the
repaired C projection the resulting inventory covers **74,449 of 74,449
positions**, **11,235 of 11,235 calls** and all **2,573 targets**.
These are static argument counts. The unchanged optimization still has
[reachable counterexamples](#arm64-dispatch-and-counterexamples-on-2026-12-21).

* [Last writes](../formal/native/reconciliation/execution-writes.md) cover
  2,810 positions and 576 additional local histories. Of 1,154 uses, 68
  read `wback` before its later store. The checker rejects using that
  later value for `tagchecked`. The [integer audit](../formal/native/reconciliation/execution-write-arithmetic.md)
  checks all 4,840 alternatives for the 1,378 integer positions.
  The 584 direct positions with nontrivial helper replies divide into
  [550 other replies](../formal/native/reconciliation/execution-replies.md)
  and [34 immediate and carry results](../formal/native/reconciliation/execution-carry.md).
* [Scalar expressions](../formal/native/reconciliation/execution_scalar.py)
  cover 2,666 positions with 201 typed forms. Forty throwing guards
  justify the bounds for 127 positions. The [native trials](../formal/native/reconciliation/scalar-trials.md)
  matched 31,857 observations. The [dedicated helper proof](../formal/native/reconciliation/execution-helpers.md)
  covers the last 372 positions, including 102 permitted choices.
  The helper and carry trials matched 34,353 outputs and 16,384 pairs.
* [Conditional entry](../formal/native/reconciliation/EntryCondition.lean)
  checks all 256 combinations of NZCV and the stored condition. The
  condition guards 1,078 calls, including 674 without a gated local
  or write. On all 112 false combinations the repaired object returned
  normally for each of 1,022 decoders with zero or unit arguments.
  These 114,464 runs check selected state, including PC, NZCV and
  the exception flag.

The [combined proof](../formal/native/reconciliation/OperandSites.lean)
covers 4,817 ordered programs under 4,821 combinations of outer gate and
program. A failed outer condition skips the block. When it passes, the
argument theorem requires corresponding normal paths to the indicated
call, matching projected registers and valid reads. For unspecified
initializers it uses an allowed Sail choice matching C. The fresh build
checked 28 modules and 258 declarations with Lean and `leanchecker`.
The offline reader rejected changed instances, programs and labels.

The [inner path qualification](#arm64-inner-paths-and-effects-on-2026-12-21)
continues from these static rows. Remaining work includes the raw syntax
projections, callee effects, runtime and storage contracts.
The above counts give no general instruction, loader or execution-trace
equivalence.

### S1 complete counter inventories on 2026-12-21

[Caller derivation](../formal/lean/audit/S1/LOAN-CALLER.md) generates
17 rules for 20 caller positions and checks 949 signed rows. The
theorem accepts arbitrary weights passing the checked route. Together
with the helper proof this derives all 24 scalar positions across the
nested and grouped layouts. Lean and `leanchecker` checked 35 new
modules and 599 declarations. The VM rejected 110 edits.

[Borrower derivation](../formal/lean/audit/S1/LOAN-CALLER-BORROW.md)
checks the first 16 positions in each release, with 14 original routes
and two prepared field-slice routes per release. The printer and
arithmetic checks use the exact borrower declarations and annotations.
`Borrower.bytes` derives the inventory from successful reading.
`Borrower.published` transports the results to **27 of 27** and
**29 of 29** release positions. The dependency checks exclude the
earlier proofs of both borrower inventories. Nine new modules, 120
declarations and 76 rejected edits cover this extension. The general
implication applies to these checked counter layouts, every input byte,
the typed array and every allowed dispatch schedule.

Both releases declare an empty `main`. The counter theorem concerns a
separate invocation. The [entry proof](../formal/lean/audit/S1/LoanCallerMain.lean)
checks the unit return and absence of calls. Its [four-module audit](../formal/lean/audit/S1/LOAN-CALLER-MAIN.md)
checked 31 declarations and rejected 14 edits, including inserted
calls to `count`. The three extensions together checked 48 modules and
750 declarations and rejected 200 VM edits. The S1 runs reuse
checked parent objects after comparing the regenerated source bytes.
The kernel applications use the parsed trees with canonical encodings.
The VM separately exercises the raw byte readers.

The first open generalization is eliminating the fixed borrower
declarations, destination index and the two caller templates. Establish
annotation and formula generation for arbitrary control trees, then
connect the actual compiler and interpreter to the verified projections.
General ownership, destruction, concurrency and intrinsic effects remain
open. The assurance stage remains **S0**.

For both extensions, restore `qualification-operands-20261221` using
its README. From the restored source directory run the following with
`root` set to that extracted packet. The command regenerates the
inputs and checks recorded outputs without running Lean or native
binaries. The linked guides give the fresh build commands.

```sh
python3.12 -OBS formal/native/reconciliation/operand_archive.py "$root" --jobs 2
```

### ARM64 barrier and register proofs on 2026-12-21

The unchanged optimized Sail output still has the Thumb and exception
[counterexamples](#arm64-dispatch-and-counterexamples-on-2026-12-21).
The additional semantic checks use the private compiler repair. The
original emission is also covered by the register audit.

[Execution operands](../formal/native/reconciliation/execution-operands.md)
match assignment histories for 61,729 named and 2,976 anonymous
positions. The reader rejects all 896 nonidentity permutations in 252
same-type groups, including the two LDRBT temporaries that both start
at zero. The base proof covers 68,406 positions. [SME
dimensions](../formal/native/reconciliation/execution-dimensions.md)
add 195 positions under matching helper replies. Three Lean modules
check the 39 decoders, five length branches and 1,840 ordered arguments.
The reader rejected 21 edits. The combined static proof covers **68,601
of 74,449 positions** and all arguments of **8,334 of 11,235 calls**.
For 1,862 of 2,573 targets all incoming calls have their arguments covered.
At that stage, 5,848 positions in 2,901 calls still included guarded writes,
shadowed bindings, divisions, shifts and anonymous arithmetic. A
matched assignment history alone cannot justify the value or reachability
of a call.

[Barrier execution](../formal/native/reconciliation/barrier-effects.md)
continues through seven decoder and four execution bodies. For 100
words, Lean checks the exact call sequence and the equality of the
projected Sail and repaired C effects. The cold run covered 93 modules,
204 new dependency checks and seven false equalities. There are 32
T32 retries. When the condition passes and helpers return, A32 and
T32 DSB options 0 and 4 reach the assertion in Sail. A64 treats them
as aliases. Both repaired and no-fold native builds returned normally
996 times and exited at that assertion 64 times each. All 2,120
observations matched across builds. The earlier 64 exits are included,
with no post-state assigned to them.

[Flag updates](../formal/native/reconciliation/flag-effects.md) cover
AXFLAG, CFINV and XAFLAG. Nine conclusions connect selection and
the NZCV writes for every input tuple and both feature outcomes.
XAFLAG first calls MSR-immediate with `[1,0,0]`, then retries at
site 1030. All 48 enabled native cases matched across 56 observed
fields. [Feature initialization](../formal/native/reconciliation/feature-bank.md)
checks all 258 feature slots, the untouched spare slot, four conditional
reset writes and 168 direct wrappers. Twenty-one conclusions include
the three flag results and the 39 SME decoders with vector reads in
the model. The current-length selector preserves the order of reads.
Calculating the streaming and non-streaming lengths remains open.
The checks rejected 955 edits. All 268,836 direct native lookups
and 2,084 flag wrapper calls matched for 1,040 assignments and two
startup states.

[Register fields](../formal/native/reconciliation/register-access.md)
cover all 1,957 indexed accessors in each optimized emission and
1,959 in the no-fold control. The proof covers masks, wide slices,
split fields, read after write, unchanged bits, every finite prefix of
a policy choosing operations from its read history and the projected
scratch lifetimes. Seven Lean modules checked 23 conclusions.
All 659,094 native calls agreed, and 7,362 mutations were rejected.
The remaining obligations include formal extraction, the rest of
the instruction bodies, external state and exception effects, the
actual C and GMP heaps, resource failures and completeness of the
native observations.

### S1 release and loop checks on 2026-12-21

The [resumed recognizer](../formal/lean/audit/S1/LOAN-REPLAY.md)
reconstructed 586 sources and 1,048 project import edges. Independent
kernel rechecks passed on all 387 objects retained from the interrupted
build. A fresh 192-module build completed the parent set. The final
seven modules reproduced the sealed acceptance report byte for byte.

[Declared loop checks](../formal/lean/audit/S1/LOAN-LOOPS.md) add
12 modules and 211 audited declarations. The byte reader checks the
actual Core invariants and ranks of the recognized private counter.
They hold at every reachable loop head on every permitted schedule.
The outer loop reaches each rank from the input byte through zero.
Every completed positive iteration decreases that rank by one.
Both released inputs passed. Thirty edited Core programs passed the
earlier operational check and failed the new annotation check.
Ten marked variants with 34 loops passed, and the corresponding
unmarked variants failed.

[The release reader](../formal/lean/audit/S1/LOAN-RECOGNIZE-RELEASE.md)
checks canonical Core and Ofuda, the ordered base, statement identities,
receipt bytes and every manifest position. The incremental run checked
57 new modules, 748 theorem declarations, 56 rows across two releases
and 54 VM controls. [The combined theorem](../formal/lean/audit/S1/LOAN-LOOPS-RECEIPT.md)
links the reached states to ledger positions, IDs and classes for
the recognized family. Lean and `leanchecker` checked 14 more modules
after matching 655 parent sources. The audit covered 137 declarations
and 24 edits. For the two concrete inventories the closed application
proves all 27 and 29 propositions. Each return proof uses the eleven
live arithmetic statements from its own inventory. Two unreachable
branches in the larger inventory have separate contradictions.

[The byte decrement proof](../formal/lean/audit/S1/LOAN-STEP.md)
regenerates both statements and the signed matrices for the recognized
helper. For any input passing this extended reader the checked weights
refute both overflow branches. The postcondition follows from the
assignment in the original premises. All 23 overflow rows and the
single normalized postcondition row match the production observations
in each release. Eight new Lean modules checked 79 declarations
against 669 matched parent sources. The VM rejected 26 edits. The
next goals are the caller's entry invariant, helper precondition and
addition bounds, then preservation and termination across control
joins. The two inventories reuse IDs for different formulas at those
joins.

For a single offline comparison of the preceding ARM64 and S1
extensions, set `root` to the absolute path of the extracted
`qualification-retry-20261221` and restore its source snapshot as
described in its README. Run from that source root.

```sh
python3.12 -OBS formal/native/reconciliation/retry_archive.py "$root" --jobs 2
```

The reader checks files and regenerates proof inputs. The individual
guides above describe fresh Lean and native runs. The measurements
reuse locally checked parent objects as described there. The scope
is still S0. Regenerating every Ukehi formula and proving execution
for arbitrary checked Core, nested ownership, destruction, concurrency
and host effects remain open.

### ARM64 dispatch and counterexamples on 2026-12-21

**Full equivalence of the unchanged optimized C to its Sail source is
false.** [The reset suite](../formal/native/reconciliation/thumb-reset.md)
enters Thumb mode through a normal exception return. A MOVS at `0x1000`
leaves the PC at `0x1004` instead of `0x1002`. An SVC saves `0x1004` and
syndrome `0x46000001` instead of `0x1002` and `0x44000001`. The
[wrapper proofs](../formal/native/reconciliation/top-control.md) also
isolate an unmatched exception that can permit further execution.
[A later reset check](../formal/native/reconciliation/dispatch-pending.md)
reaches that path with no scripted calls, on 17 A32 words and six T32
words. A stop before the unassigned copy preserves the pending
exception and records its address, encoding, instruction and `SEE`.
The [compiler experiment](../formal/native/reconciliation/runtime-reads.md)
isolates both failures in a separate program, with 32 native trials.
A separate [condition check](../formal/native/reconciliation/thumb-condition.md)
finds the same behavior in Sail and C. All 224 tested T16 conditional
branches outside IT blocks were taken, including 112 combinations for
which the model's predicate on the encoded condition says false.

The [dispatch theorem](../formal/native/reconciliation/dispatch.md)
compares all 19 groups and 3,939 ordered instruction selectors with
21,597 arguments. It includes updates to `SEE`, forced exceptions at
26 sites, negative guards, fallthrough and 3,913 reached handler calls.
The cold run checked 78 modules, 82 named results, 30 edits and 164,361
native probes. A second check linked all 971 fixed image sites to the
previous 62 decoder and 35 execution projections. A private two-edit
wrapper followed the uninterrupted A64 path for 20,069,979 instructions.
All 105 files matched the original, totaling 1,590,398,050 bytes.
The repaired compiler and the stock control without constant folding
also completed separate uninterrupted runs. Every file matched in
both runs. The two compilers used the same 22 inputs and produced
162,077,784 and 174,667,230 C bytes, respectively. Each matched the
67 dispatch proof inputs, the retail projections and the 164,361
native probes. The control required an explicit check of three
additional primitives and 40 extra managed scratch cells in retail
bodies. The [compiler reproduction commands](../formal/native/reconciliation/runtime-reads.md)
include the three-run recording comparison and regression tests.
The A64 observations alone cannot certify the T16 path.

The [repaired translation](../formal/native/reconciliation/top-variant.md)
passed 121 dependency audits on 14 wrappers and selected helpers. The
combined Lean and `leanchecker` run covered 87 modules with 42
additional checks. The same native Arm object propagated all 23
unmatched exceptions and reproduced the 14 reset traces with dynamic
instruction widths. These experiments use a private Sail 0.19.0 build
with the stock compiler flags. The installed toolchain is unchanged.

The [handler entry proof](../formal/native/reconciliation/dispatch.md)
checks positional bindings and value preservation for all 21,597 data
arguments and the 33 unit entries. The expanded cold run checked 134
modules, including 52 new dependency checks. The [execution call
inventory](../formal/native/reconciliation/execution_edges.py) found
11,269 direct Sail sites and 11,235 C sites. A separate two-module
replay checked 33 declarations for the 30 terminal unit reductions
and four unreachable element-size alternatives in vector insert.
This call inventory alone leaves the guards, operand semantics and
effects of the other 3,909 decoders open.

[The execution signature audit](../formal/native/reconciliation/execution-formals.md)
matched the 2,573 remaining execution routines and 74,449 argument
positions. It caught 42 mutations. A same-type swap can pass the local
ABI test. The [later operand check](#arm64-barrier-and-register-proofs-on-2026-12-21)
tracks all 2,976 anonymous producers and leaves 1,891 of their values open. [The terminal body proof](../formal/native/reconciliation/terminal.md)
integrates 30 bodies with the repaired step, assuming matching external
observations. The 138-module check compared 768 predicate inputs. The
79-module and 89-module runs checked 48 selections and 30 full decode
prefixes, including 18 retries. In 435 boot trials, 291 returned with
the intended tag, 48 returned at an earlier CPS tag, 32 left a pending
exception and 64 exited at a DSB assertion. An assertion exit has no
qualifying post-state.

[Security state and translation](../formal/native/reconciliation/ARM-SECURITY.md)
add 41 conclusions to a 114-conclusion replay. The native slice
covered 4,096 assignments with 384 assertion failures. Remaining work
includes the source and C readers, the semantics of the complete handlers
and all external calls, the C and GMP memory model and observations
of unrestricted executions. The stock failures rule out extending
the positive result by dropping its guards.

To check the saved evidence, restore the source tree using the packet
README. Set `packet` to the unpacked dispatch directory and `recordings`
to the Sail recording companion. Omit `--recordings` to check only
its pinned manifest. The [compiler guide](../formal/native/reconciliation/runtime-reads.md)
and [dispatch guide](../formal/native/reconciliation/dispatch.md) include
fresh builds and kernel replay.

```sh
d=formal/native/reconciliation
python3.12 -OBS "$d/dispatch_archive.py" "$packet" --recordings "$recordings"
```

### S1 control and loans on 2026-12-21

The [first combined release](../formal/lean/audit/S1/LOAN-COUNTER.md)
joins a scalar loop and nested field slices. All 24 proofs replay, with
no assumptions. Lean checks all 24 original proposition types, including
the two nested slice selectors, from one manifest. The arithmetic half
uses the eight current witnesses, 13 branches and 309 signed rows.
The final composition rechecked 141 theorem declarations and rejected
four changes of a proposition to `False`.

The [typed control proof](../formal/lean/audit/S1/LOAN-CONTROL.md)
applies to arbitrary decoded control bodies using the stated borrower
graph and service interface. It handles nested loops and jumps,
decreasing ranks, early returns, typed slot effects and a separate
continuation stack. All reachable prefixes can finish at the same
satisfying return for their schedule. The second release includes a
nested loop, a break and an outer continue. All 27 native obligations
replay without assumptions. Both releases were independently verified,
reproduced on a locked rebuild, and tested with three changed programs
and altered witness bytes. The Rust and Lean runs agreed in 511 trials
per release, with 14,308 array output bytes per release.

[Caller vacancy](../formal/lean/audit/S1/LOAN-VACANCY.md) and
[inner writeback](../formal/lean/audit/S1/LOAN-INNER.md) relate
the logical and executable stack models. Three schedules each ran
4,785 product steps, 266 returns and 1,330 inner calls.
[Execution traces](../formal/lean/audit/S1/LOAN-TRACE.md) check 1,022
Rust comparisons across both programs. The [order theorem](../formal/lean/audit/S1/LOAN-ORDER.md)
covers every permitted schedule, every evaluation bound, and both
directions of prefix reachability. The [frame proof](../formal/lean/audit/S1/LOAN-FRAME.md) checks preservation
of slot zero and every undeclared slot on each reachable prefix. The
[cold rebuild](../formal/lean/audit/S1/LOAN-COLD.md) checked all 516
modules in seven overlapping audits from source.

[Static lengths](../formal/lean/audit/S1/LOAN-LENGTHS.md) applies
all 16 borrower statements with their premises at the corresponding
stages. The 23-module replay audited 643 declarations and checked
four more releases. [Call summaries](../formal/lean/audit/S1/LOAN-SUMMARIES.md)
cover arbitrary ranked segments with the stated typed arguments and
closure conditions. The 16-module replay audited 349 declarations
and excluded 12 prediction and child simulation dependencies from
the graph of 15,026 declarations.
[The forwarding verifier](../formal/lean/audit/S1/LOAN-FORWARD.md)
checks whole-root exclusive calls and nested byte writes on ranked
graphs. Its 11 modules and 223 audited declarations include a proof
of all 22 final bytes after eight writes for every input pair in the
fixture. All 1,280 interpreter comparisons matched. General subloans,
arbitrary store expressions and aliasing across other slots remain open.

[The 27-goal application](../formal/lean/audit/S1/LOAN-SPARSE.md)
authenticated the second release and rejected six false statement
types. The execution proof uses the typed premises, 16 actual scalar
checker calls with 48 nonzero rows, and explicit implications for four
constant cases. A separate pass reads the loop specifications and
evaluates the declared postconditions. The flow and sparse stages
audited 88 and 214 new declarations, respectively. The combined theorem
uses 47 required dependencies and excludes the earlier standalone
arithmetic proofs. The row associations are proved for this release.

[The decoded family](../formal/lean/audit/S1/LOAN-CANONICAL.md)
now covers every finite composition of the supported loop fragments.
It includes arbitrary lengths of adjacent dispatches. The proof
relates the verification conditions across regrouping and constructs
pairwise distinct decoded bodies for all natural lengths. The synthetic
family has no receipts. A third real release combines dispatch, choice,
inner loop and outer continue. It passed 29 native obligations with no
assumptions, locked rebuild and 511 Rust comparisons. Lean checked all
29 original claims, including two unreachable arms, with 250 audited
declarations plus 14 frame and schedule results. The verifier replays
the actual bytes. Lean proves the scalar statements independently.

[The rule derivation](../formal/lean/audit/S1/LOAN-RULES.md) recovers
the three scalar rules from the physical helper effect, the step
contract and the declared return condition. The three-module replay
checked 220 declarations against 576 source-matched dependencies. Both
nested counter programs passed the executable test, which rejected
22 changes and accepted seven synthetic examples. The dependency
audit requires 15 declarations and excludes nine alternatives.

[The Core recognizer](../formal/lean/audit/S1/LOAN-RECOGNIZE.md)
infers the fragment, slot layout and control budget, and checks the
services and borrowed graph. Its byte theorem requires only successful
recognition. It covers the private counter family at the fixed
procedure positions, with arbitrary legal inputs and schedules. The
seven new modules audited 340 declarations against 579 source-matched
earlier objects. Both production files and ten synthetic programs
passed. All 62 negative inputs were rejected.

The recognizer does not validate arbitrary loop annotations or connect
the production verifier to an unrestricted semantic judgment.
Establish that arbitrary accepted Core and the production goal
generator imply the needed execution conditions. Extend the proof to unrestricted
borrowing, moves, destruction, synchronization and host effects, and
prove the correspondence to the complete production interpreter.

Set `prior` to the extracted Sail packet inside `packet/base.zip`. The
two guides above include fresh compilation, VM checks and controls.
Use these commands for the saved proof inputs.

```sh
x=formal/lean/audit/S1
s="$packet/s1"
python3.12 -OBS "$x/loan_counter_final.py" --bundle "$prior/s1" \
  --combined "$s/combined" --rebase "$s/rebase/observed.json.gz" \
  --weights "$s/weights/observed.json.gz" --archive "$s/final"
python3.12 -OBS "$x/loan_nested.py" --bundle "$prior/s1" --combined "$s/combined" \
  --nested "$s/nested" --trace "$s/nested-rust.json" --archive "$s/nested-proof"
python3.12 -OBS "$x/loan_nested_binding.py" --bundle "$prior/s1" --combined "$s/combined" \
  --nested "$s/nested" --observed "$s/nested-observed.json.gz" --archive "$s/binding"
for name in lengths summaries forward; do
  python3.12 -OBS "$x/loan_$name.py" --bundle "$prior/s1" --artifacts "$s" \
    --check-report "$s/$name/report.json"
done
python3.12 -OBS "$x/loan_cold.py" --bundle "$prior/s1" \
  --dispatch "$s" --controls --archive "$s/cold"
python3.12 -OBS "$x/loan_canonical.py" --bundle "$prior/s1" \
  --dispatch "$s" --archive "$s/canonical"
python3.12 -OBS "$x/loan_canonical_frames.py" --bundle "$prior/s1" \
  --dispatch "$s" --archive "$s/canonical-frames"
python3.12 -OBS "$x/loan_canonical_rules.py" --bundle "$prior/s1" \
  --dispatch "$s" --archive "$s/canonical-rules"
python3.12 -OBS "$x/loan_recognize.py" --bundle "$prior/s1" \
  --dispatch "$s" --archive "$s/recognize"
for name in flow sparse; do
  python3.12 -OBS "$x/loan_nested_$name.py" --bundle "$prior/s1" \
    --dispatch "$s" --archive "$s/$name"
done
```

### ARM64 Sail regeneration on 2026-12-21

The [matched build](../formal/native/reconciliation/regenerated-sail.md)
used Sail 0.19.0 with OCaml 5.2.1 and Z3 5.5.0 on the 22 ordered
inputs of Arm `329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`. The default
optimized target emitted 162,046,875 bytes. The complete, unchanged
C file is in `toolchain/arm-v9.4-a/armv9.c` in the packet. Its SHA-256
is `ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748`.
The build used an empty solver cache. Six staging checks passed.

The [inventory](../formal/native/reconciliation/regenerated_census.py)
indexed 14,632 archived and 15,373 fresh definitions with `z` names.
Of 14,630 shared names, 4,300 had differences beyond presentation and
temporary renaming. The [two handler checks](../formal/native/reconciliation/regenerated_handlers.py)
reconstructed the checked inputs for six tables, 62 decoders and 35
execution routines. These cover 1,036 numbered clauses, 971 sites,
808 distinct requests and 1,455 symbolic paths. The audit checked
2,072 dispatch scratch cells in addition to the 1,683 managed cells
in the 97 routines. Both models reproduced the same 288 alignment
cases and 2,560 symbolic transfers. The [helper comparison](../formal/native/reconciliation/regenerated_binding.py)
checked 56 definitions and rejected 15 changes.

The [branch proof](../formal/native/reconciliation/BranchInterpreter.lean)
checks symbolic inputs, calls and effects of the two branch procedures.
The [profile replay](../formal/native/reconciliation/branch-profile.md)
and [register replay](../formal/native/reconciliation/ADDRESS-REGISTERS.md)
check the disabled recording and sampling paths, translation fields and
VMID. [The callback proof](../formal/native/reconciliation/CallbackMachine.lean)
checks the observed byte sequence and buffer bounds. The native callback
fixture passed 17,315 accesses per model and rejected 16 invalid cases
per model. The projections for the old and new pairs agree within each
revision. The earlier C leaves the kind at `DIRCALL` while the later one
records `RET` at exit. The new C matched the newer branch rule on
all 1,308 probes. The two profiles passed 3,712 additional recording
and sampling calls together.

The [native comparison](../formal/native/reconciliation/regenerated-run.md)
checks the separately compiled models on the fixed retail workload.
The 33-segment runs matched the historical 1,303,714,456 instruction
bytes over 20,069,979 steps. The branch kind differed at 20,068,840
of the 20,070,012 segmented samples. The uninterrupted C runs
matched each other and the historical instruction stream byte for
byte. Their branch kinds differed at 20,068,072 of 20,069,980 cuts.
All three flag bits matched. Removing the repeated process openings
and carrying the earlier branch kind across 800 initial fallthroughs
recovered the newer continuous stream exactly. Both returned the same
96 bytes at the terminal PC `0x340000000`.

Rebuild from the repository root with the [build inputs](../formal/native/reconciliation/regenerated-sail.md#build-inputs).
Set `packet` to the extracted `qualification-sail-20261221` and `bundle`
to `qualification-field-20261220` from its `base.zip`. Use fresh output
paths. The run first rebuilt all 827 prerequisites and checked 4,801
conclusions. The replay then reused those exact source-matched objects
and rebuilt 56 modules with 426 conclusions. All 18 tests passed. Omit
caches as shown below for a single source rebuild.

```sh
d=formal/native/reconciliation
python3.12 -OBS "$d/regenerate_sail.py" --arm "$new" \
  --release "$releases/sail-0.19.tbz" --sail "$op/bin/sail" \
  --plugins "$op/share/libsail/plugins" --z3 "$solver" --out "$build"
c="$build/arm-v9.4-a/c/armv9.c"
cmp "$c" "$packet/toolchain/arm-v9.4-a/armv9.c"
"$py" -OB "$d/regenerated_handlers.py" --bundle "$bundle" --new "$new" \
  --model "$c" --out "$work/handler-new.json"
"$py" -OB "$d/regenerated_projection.py" --old "$old" --new "$new" \
  --snapshot "$snapshot" --model "$c" --library "$build/lib" --bundle "$bundle" \
  --step-inputs "$packet/arm64/replay" --out "$work/projection" --complete
python3.12 -OBS "$d/regenerated_replay.py" --bundle "$bundle" \
  --observations "$work/projection/observations.json" --lean-bin "$leanbin" \
  --out "$work/replay" --jobs 4
MAKOTO_TEST_REGENERATED="$work/replay" MAKOTO_TEST_SAIL_C="$c" \
  "$py" -OB "$d/regenerated_tests.py" -v
python3.12 -OBS "$d/regenerated_archive.py" --packet "$packet"
```

The final command verifies saved identities, generated inputs and proof
reports. The [packet check](../formal/native/reconciliation/regenerated-sail.md#recheck-from-the-packet)
adds `--reextract` to reconstruct both sets of projections and
`--recordings` to authenticate the raw recording ZIP. It does not run
the native binaries or Lean. The first open
families are the full Sail and C semantics of the reached handlers,
extraction and uninstrumented callback completeness, the remaining
security and execution-state queries, and real translation, fault and
allocation effects. Full compiler correctness, the loader, host calls,
other workloads and whole-package Norito refinement remain open.

### S1 release bytes and borrowed calls on 2026-12-21

The [scalar verifier](../formal/lean/audit/S1/CORE-VC-VERIFIED.md)
takes the Core file, the Ofuda and the named evidence files. For an
accepted table it derives a decoding, the original ordered statements,
the obligations, successful proof checks and the execution result for
every eligible procedure and input. The checker infers the call or loop
mode, ranking and proof plans. The theorem assumes a qualified arithmetic
kernel. The executable reader checks the empty dependency lists, file
identities and proof status.

The [identity verifier](../formal/lean/audit/S1/CORE-VC-IDENTITY.md)
also checks the tagged SHA-256 computations for the Prelude, goals,
ordered base, Core and individual receipts. The staged Lean 4.30.0
replay and `leanchecker` passed on 270 modules, including reductions of
all 66 selected tagged digests. Minimum,
Distance, Count and Climb supplied 27,680 Core bytes, 18,882 Ofuda bytes
and 25 receipts of 8,290 bytes. Reordering evidence files preserves
acceptance. The four interfaces rejected 292 interpreter mutations. Comparing
the SHA implementation with the production Rust implementation and
authenticating the installed binary remain open. The module counts
overlap those of earlier audits.

The [entry replay](../formal/lean/audit/S1/CORE-VC-ENTRY.md) extended
the scalar replay to 275 modules. It checked six native receipts and
two invocations in the actual caller, including the ordered terminal
frames and final slots. Both evidence orders passed. The interpreter
rejected all 16 changes. The [mixed proof](../formal/lean/audit/S1/CORE-VC-MIXED.md)
combines branches, nested loops, direct self-recursion and calls to
lower-ranked procedures. Its unbounded evaluation relation has a unique
terminal frame and complete ordered trace. Each invocation satisfies the
callee contract. The structured variant regenerates obligations inside
the entry as well as those from the private procedure table.

The mixed replay checked 319 modules from source. It used 28 native
receipts, 45 matrices and 898 signed rows from Count, Guarded and Nested.
Each program called `count` with 9 and 255. The proofs cover every
byte input, the caller's four terminal slots and all subcall contracts.
Both evidence orders passed and 24 changed packages failed. The three
negative programs were refuted at their original private goals.

The [control stack](../formal/lean/audit/S1/CoreVCMixedMachine.lean)
proof covers every execution prefix for both entry verifiers and each
admitted private input. It derives progress, preconditions at every
call, postconditions at every return, a unique terminal frame and
a finite transition bound. The executable checks took 4,785, 4,795
and 10,593 transitions and matched 266, 266 and 530 nested and outer
calls respectively. Actual runtime stack limits remain outside this
result.

The [structured entry replay](../formal/lean/audit/S1/CORE-VC-STRUCTURED.md)
passed a clean 249-module rebuild. Branch and Loop supplied ten
receipts, 2,777 witness bytes, twelve matrices and 65 signed rows.
Both release checks, the exact final slots, the direct call trace and
the complete subcall contract theorem were kernel checked. Loop invokes
the helper nine times. A false precondition and a stalling entry loop
each left one goal open. Lean refuted those claims on the corresponding
Core bytes. The six interpreter examples rejected 54 altered inputs.

The [loan proofs](../formal/lean/audit/S1/nested_loan/BORROW-CHAIN.md)
cover ranked call chains and non-tail calls interleaved with local
operations. Their all-input results concern the decoded procedures and
the S1 semantics. The seven-case chain replay checked 60 modules and
103 conclusions. Dispatch replayed all 13 obligations with distinct
indices. The same-index change failed its disjointness obligation. The
62-module sequence replay checked 31 conclusions. Series replayed 16
obligations. Late failed its final bounds obligation. The 69-module gate
replay checked 19 conclusions, including the relation between the
16 proposition templates for the final-index family and execution.
Across 12 compiled index variants the audit checked 192 ordered statements
and their identities. Native coverage accepted 186 and left exactly the
six expected out-of-bounds goals open.

The [certificate audit](../formal/lean/audit/S1/nested_loan/BORROW-CERTIFICATES.md)
checked all 96 receipts from the six in-range releases. These contain
26,958 witness bytes, 108 arithmetic calls and 816 signed rows. The
kernel checked all 96 evidence digests. Six re-keyed changes were rejected
by the native verifier with K0402.

The [release linkage proof](../formal/lean/audit/S1/nested_loan/BORROW-CERTIFICATE-LINK.md)
adds 61 modules to that chain. The 285 additional conclusions include
222 ordered digest bindings on 142 distinct payloads. Each row is linked
to the original text, base, goal, decoded receipt and matrix verdict.
No VM hash check is assumed. A clean rebuild of all 302 modules with
Lean and `leanchecker` reproduced the same report as the run that
reused 237 checked prerequisites. The production compiler build label and
statement elaboration remain outside the proof.

Use the extracted `qualification-sail-20261221` as `packet`. Set `bundle`
to the previous `qualification-field-20261220` directory, also included
in `base.zip`. Use one immutable `kamotsu` build for the native controls.
Choose an empty output directory. The reports in `$packet/s1` contain
the measured source and evidence identities.

```sh
s1=formal/lean/audit/S1
work=$(mktemp -d)
python3.12 -OB "$s1/corevc_identity.py" --bundle "$bundle" \
  --jobs 4 --report "$work/identity.json"
python3.12 -OB "$s1/corevc_entry.py" --bundle "$bundle" \
  --jobs 2 --report "$work/entry.json"
if [ "$(uname)" = Darwin ]; then ulimit -S -s 32768; fi
python3.12 -OB "$s1/corevc_mixed.py" --bundle "$packet/s1/mixed" \
  --jobs 4 --report "$work/mixed.json"
python3.12 -OB "$s1/corevc_structured.py" --bundle "$packet/s1/structured/bundle" \
  --jobs 2 --report "$work/structured.json"
python3.12 -OB "$s1/nested_loan/borrow_certificate.py" \
  --bundle "$packet/s1/ownership" --jobs 2 --save-tags "$work/tags"
python3.12 -OB "$s1/nested_loan/borrow_certificate_link.py" \
  --bundle "$packet/s1/ownership" --jobs 2 --replay
for audit in chain sequence gate indices; do
  python3.12 -OB "$s1/nested_loan/borrow_${audit}.py" \
    --bundle "$packet/s1/ownership" --kamotsu "$tool" \
    --report "$work/borrow-$audit.json"
done
```

The first open families are general Core decoding and source-to-goal
correspondence, mixed recursive control and borrowing, shrinking or
aliased storage, partial moves and drops, and the production semantics
of intrinsics, shared tasks, synchronization and cancellation. The
index proof concerns one statement family. The scalar theorem covers
the admitted arithmetic fragment. Neither supplies a soundness theorem
for every package accepted by the production compiler.

## Services profile 0.2

The services compiler on Apple ARM64 accepts explicit Makoto 0.2.0 manifests with
`makoto-linear/4`. Rules 2 regenerate the goal, including each guarded host write,
before the verifier checks serialized evidence. The existing 0.1 manifests keep
rules 1 and `makoto-linear/3`. [Evidence and bounds](../kotowari/A3-native-linear.md#5-profile-makoto-linear4-02)
and [acceptance checklist](../examples/0.2/DEFINITION-OF-DONE.md) describe the scope.

### Nested field slices and current qualification on 2026-12-20

The new [field-slice preparation](../crates/kamotsu/src/native_proof/linear4/field_slice.rs)
closes both `main::fan#s3.precondition` goals in
[Copy](../formal/lean/audit/S1/NESTED-LOANS.md#native-field-slices).
The package releases at 10/10. The two new witnesses each contain
379 canonical bytes under `makoto-linear/4-field-slice/1`. The
[independent receipt check](../formal/lean/audit/NativeProof/FIELD-SLICES.md)
derives both original statements from their premises and all four 21 by 6
signed matrices. It detects exchanged field evidence, incorrect identities
and trailing bytes. Both typed readers agreed on 929 controls and accepted
all ten receipts. Only two receipts selected the new preparation. An empty
window on either side fails that side's goal.

To repeat the native qualification, use the three pinned sibling library
exports, historical reader and release commands under
[field ownership](#field-ownership-and-release-checks-on-2026-12-20)
and the [unit and harness commands](#combined-apple-arm64-qualification-on-2026-12-20).
Use one immutable binary, keep Lean and elan off the native tool path
and run the following checks in the frozen tree.

```sh
cargo test --release --locked --offline -p kamotsu --test native_proofs -- --include-ignored
target/release/kamotsu --package libraries/norito proof-coverage --report /tmp/field-coverage.json
```

The Rust 1.94.1 Apple ARM64 compiler had SHA-256
`397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3`.
The 670 inputs plus the Rust version gave toolchain fingerprint
`08ebce6efc3a1f9218d2eb9182b656bd742cf1a5997c0ca79ccff3263f531c25`.
The executable matched throughout. All 40 native integration cases
passed, including the seven acceptance packages and both signed Norito
revisions. All 177 service tests, 297 proof unit tests, 18 harness tests
and the host sanitizer refusal test passed. Six export-only entry points
are separate from the unit count. The five coverage reports agree on all
2,804 obligation IDs and every field except the proof base. No pinned
Norito goal reopened. Whole-package refinement remains open.

The same executable was checked before and after a fresh run of
`python3.12 -B formal/lean/audit/S1/check.py --release --jobs 5 --controls --kamotsu target/release/kamotsu`.
Lean 4.30.0 and `leanchecker` checked 284 modules and the assumptions of
1,685 conclusions. The 72 observations, 74 releases and 127 refusals
plus two aggregate checks gave the same 275 ordered records as the prior
qualification. Their newline-terminated SHA-256 was
`3575df6dc8a8e63a5337c03cc64f1d639a6406d5c8ae8c691ac4c7b8b930033c`.
The separate scalar and nested runs below share dependencies with this
audit. These counts cannot be added to infer general S1 coverage.

The [profile appendix](../kotowari/A3-native-linear.md#5-profile-makoto-linear4-02)
limits this rule to uniquely typed projections, bare integer endpoints
and literal lengths in unconditional premises. Conditional or symbolic
lengths, arbitrary computed paths and a general proof of Rust goal
construction remain open. The preceding qualification below records
the earlier build separately.

### Branch state and memory helpers on 2026-12-20

The [branch replay](../formal/native/reconciliation/branch-helpers.md)
and [memory audit](../formal/native/reconciliation/memory-calls.md)
extend the 809-module correspondence. Four branch and fourteen memory
modules add 75 checked conclusions. The integrated theorem obtains
the same output and PC through 20,069,979 projected steps. The measured
run reused the checked dependency cache. Run the following from the
root to rebuild all 827 modules from the archived sources.

```sh
python3.12 -OB formal/native/reconciliation/branch_replay.py \
  --bundle "$bundle" --lean-bin "$LEAN_BIN" --jobs 6
```

The archived C keeps a stale branch type. Its old Sail source agrees
with that behavior. The later source changes both hint and reset writes.
The newer projection and the archived model differ at boot and after
instructions 1–6 and 29 of the initial 29-step check. The two compiled
probes cover another 1,308 branch cases each. The temporary two-write
candidate matches the newer projection on these observations. Full
revision equality is false for the raw register. Rebuilding the matching
model, verifying source extraction, proving the remaining helpers and
handling faults and system state are still required.

The [operand audit](../formal/native/reconciliation/branch-operands.md)
then replaces the branch plan inputs with interpreted target, guard and
link expressions. Five further modules and sixteen conclusions cover
all 116 sites, 111 requests and 196 paths per implementation. Four
coordinated mutations change the retired effect while leaving the earlier
event templates unchanged. Four further body edits fail in the reader.
This additional replay used the trusted 827 modules after comparing
their source bytes. The [terminal proof](../formal/native/reconciliation/BranchHalt.lean)
rechecked those five modules and one new module with five conclusions.
The only possible final edge to `0x340000000` is the return via X30.
After all 20,069,979 projected steps the archived kind is `DIRCALL` and
the later kind is `RET`. Their full terminal branch states differ.

[The prefix proof](../formal/native/reconciliation/branch-operands.md#agreement-at-every-prefix)
adds four conclusions. At each of the 20,069,980 cuts the earlier
Sail branch helpers and the archived C projection produce the same
flat state, branch state and announcements. This also holds between
the later helpers and the temporary two-write experiment. The two
pairs share flat state and announcements. The replay used 827 trusted
objects after source comparisons and rebuilt the other seven modules.
Fresh and archived inputs yielded identical conclusion reports.

The [build-input preflight](../formal/native/reconciliation/sail-preflight.md#local-replay)
checks both revision lists, 1,036 numbered clauses, the 97 reached
bodies and 37 identical helper and overload spans. It rejects 13
mutations. The later translation function adds start and end events
outside the flat memory model. The later source needs a file missing from the original 0.17.1
library. The 0.19 direct includes pass. The subsequent
[matched build](#arm64-sail-regeneration-on-2026-12-21) used them to
regenerate and run the complete C model.
The [memory controls](../formal/native/reconciliation/memory-calls.md#reproduce)
reject 18 additional changes and check all 2,560 forced alignment cases.
The [operand controls](../formal/native/reconciliation/branch-operands.md)
reject 27 changes to active guarded-stack behavior. These checks stop
at the modeled helper boundaries. Delivery of faults and the full
machine semantics remain open. For a cold replay of all 834 modules run

```sh
python3.12 -OBS formal/native/reconciliation/branch_operands.py \
  --bundle "$bundle" --extension "$bundle/arm64/operands/branch-operands.json" \
  --lean-bin "$LEAN_BIN" --jobs 6 --prefixes --out "$work/operands"
```

### Combined Apple ARM64 qualification on 2026-12-20

This section records the earlier vector-slice build. The
[current field-slice results](#nested-field-slices-and-current-qualification-on-2026-12-20)
use a newly frozen executable.

Use the frozen checkout, three library exports, historical reader and
release commands in [field ownership and release checks](#field-ownership-and-release-checks-on-2026-12-20).
For the additional unit and sanitizer controls run

```sh
cargo test --release --locked --offline -p kamotsu --lib native_proof::
cargo test --release --locked --offline -p kamotsu --lib native::harness
cargo test --release --locked --offline -p kamotsu --test host \
  sanitizers_run_every_harnessed_case_before_refusing_a_skipped_one -- --ignored
```

The Rust 1.94.1 Apple ARM64 executable had SHA-256
`a2b1a5f52095987a7cd8f4d83dce19043935ff35e9a21833552f280d31372b3f`.
The 669 build inputs gave fingerprint
`a2dbefbba82f868ad5b870cb5f1065961d02db9309af39d6873a76c92a9d532e`.
The executable matched before and after the checks. All 39 native
integration tests passed, including the seven acceptance packages,
the vector-slice controls and both signed Norito revisions. Four
coverage reports matched on every field except the proof base digest,
including all 2,804 obligation IDs, goal digests, evidence profiles
and verdicts. No pinned obligation reopened. This covers source
obligations. It leaves whole-package functional refinement open.

All 177 service tests, 296 proof unit tests, 18 harness tests and
the host sanitizer refusal regression passed. Six maintainer-only
export entry points were excluded from the unit count. The
[framework qualification](services-native-examples.md) used the
same executable. All 821 cases passed the interpreter, checked native,
ASan and TSan runs. The [typed writer](services-niue-receipts.md)
matched 150 cases. The strict generic writer still differs in 266
comparisons over 146 documents. The Linux studies below used earlier
toolchains. They require a repeat on the current sources.

For the full [S1 audit](../formal/lean/audit/S1/README.md), run the
following command on the same frozen sources with the pinned Lean
toolchain available.

```sh
python3.12 -B formal/lean/audit/S1/check.py --release --jobs 5 --controls \
  --kamotsu target/release/kamotsu
```

Lean and `leanchecker` replayed 284 modules and checked the transitive
assumptions of 1,685 conclusions. The audit observed 72 original programs,
verified 74 native release variants with identical locked rebuilds and
refused 127 edited sources at the expected obligations. An earlier
four-worker run with compiler `c6854fd4…10d963cb` produced the same 275
ordered observation, release and refusal records. The task, storage and
loan audits below share dependencies with the main command. Their counts
are separate. A general link from arbitrary checked Core through production
obligation generation to execution remains open.

### S1 scalar procedures and nested loans on 2026-12-20

Use the frozen compiler from the combined qualification. The measured
SHA-256 was `a2b1a5f52095987a7cd8f4d83dce19043935ff35e9a21833552f280d31372b3f`.
With Lean 4.30.0, `leanchecker` and the locked offline Rust dependencies
available, run these commands from the root.

```sh
tool=target/release/kamotsu
s=formal/lean/audit/S1
python3.12 -OB "$s/core_vc.py" --release --controls --jobs 2 --kamotsu "$tool"
python3.12 -OB "$s/core_vc_widths.py" --release --jobs 2 --kamotsu "$tool"
python3.12 -B "$s/nested_loan_program.py" --release --jobs 2 --kamotsu "$tool"
```

The main qualification repeated all 275 ordered records from the
prior run. The supplementary commands also passed with a second frozen
executable, SHA-256
`42f1dbffe384ba21f77778ed42222f33f50e9bc6874ff715ee5bff0a75c2cf8c`.
For those two earlier builds the 669 inputs and the Rust version record
matched byte for byte. The executables include different build paths.
Both scalar reports were byte-identical across builds. The field-slice
rerun retains the five nested Core identities and inventories and improves
the native verdicts for Copy and Empty.

The [general scalar proof](../formal/lean/audit/S1/CORE-VC.md) derives
safe execution and the postconditions for every admitted call of every
accepted procedure, given exact inventory agreement and valid raw goals.
The two measured programs discharge those premises from 8 and 13 literal
statements respectively. All 21 native receipts verified and locked
rebuilds matched. Three mutations each opened the predicted goal and had
a corresponding execution failure. The two audits together covered
36 distinct modules and 103 conclusions, including all 11 integer
carriers. The first missing families are calls, loops and early returns
within this same generator, followed by noncopy locals and effects.

The [ranked-call proof](../formal/lean/audit/S1/CORE-VC-CALLS.md)
checks callee contracts by induction on procedure rank. The
[recursive proof](../formal/lean/audit/S1/CORE-VC-REC.md) permits multiple
self-calls with decreasing lexicographic tuples. A separate
[loop proof](../formal/lean/audit/S1/CORE-VC-LOOP.md) checks entry,
preservation and descent for top-level sequences of while loops, including
branching blocks. Use the compiler identified in the
[field-slice qualification](#nested-field-slices-and-current-qualification-on-2026-12-20).

```sh
s=formal/lean/audit/S1
tool=target/release/kamotsu
for mode in calls rec loop
do
  python3.12 -OB "$s/core_vc_$mode.py" --release --jobs 2 --kamotsu "$tool"
done
```

The new baselines verified 8/8, 7/7 and 6/6 respectively, including
byte-identical locked rebuilds. All seven changed programs reopened just
their predicted goal. Counting the original two scalar audits, the five
runs cover 73 distinct proof modules, 292 distinct conclusions and 42
baseline obligations. The full general statements require inventory
agreement and raw validity. The [receipt bridge](../formal/lean/audit/S1/CORE-VC-NATIVE.md)
derives validity directly from the unprepared linear selector in its
supported scalar language. A separate rerun with the field-slice
build covered the same five baseline tables and controls.

### Direct receipt execution on 2026-12-20

The [release and replay commands](../formal/lean/audit/S1/CORE-VC-NATIVE.md#reproduction)
and [four program results](../formal/lean/audit/S1/CORE-VC-NATIVE.md#direct-receipts-for-calls-loops-and-recursion)
use the frozen `397fa13b…eae3c3` executable. Minimum, Distance, Count
and Climb together cover 25 receipts, 258 ordered premises, 45 branches
and 816 signed rows. All four independent verifies and locked rebuilds
matched. Lean derives the underlying results from the Core projections
and actual canonical receipt bytes. It proves absolute difference for
every pair of signed bytes, a unique loop result equal to the input
for every unsigned byte and the recursive result `2*x+y` for every
pair of unsigned bytes. Minimum has the weaker emitted contract.
These runs reuse byte-matched local prerequisites.

The [ordering theorem](../formal/lean/audit/S1/CoreVCNativeOrdered.lean)
rules out every nontrivial reassignment of the same payloads to the
same ordered goals. It also supplies unique outcomes for ranked calls.
The inventory checks audited eleven general results, four release
controls and, for Distance, the exact return theorem. The independent
short replay enforced the assumption list for 79 declarations.
The [cold replay commands](../formal/lean/audit/S1/CORE-VC-NATIVE.md#rebuild-the-archived-proofs-without-rust)
compile the four scalar tables in 240 module builds and the two Copy
claims in a separate 135-module run, without importing prior objects.
The counts overlap. The file reader, source-to-Core translation and
binding of the statement digests remain external. General mixed calls and loops,
nested loops, mutual recursion, ownership, destruction, concurrency
and runtime correspondence still need proof.

### Five nested loan programs on 2026-12-20

The [nested-loan proof](../formal/lean/audit/S1/NESTED-LOANS.md)
supports repeated projections, typed restoration and arbitrary order of
disjoint replies. The [program audit](../formal/lean/audit/S1/nested_loan/PROGRAM.md)
includes that standalone check. It replays 53 modules and audits 162
conclusions. It derives `AllGoals` and `Correct` for both successful
models, including all caller inputs of fourteen bytes, and refutes
`AllGoals` in the aliasing, invalid-index and empty-slice controls.
Native Baseline passed 6/6 and Copy passed 10/10 with the
[field-slice receipts](../formal/lean/audit/NativeProof/FIELD-SLICES.md).
Overlap and PastEnd each failed with 5/6. Empty failed with 9/10.
Lean proves the 35 true statements and refutes the other three. Extending
this result to arbitrary call bodies, ownership transfers through
destruction and concurrent interleavings still needs proof.

### Multiple loans and vector slices on 2026-12-20

[Loan commands and assumptions](../formal/lean/audit/S1/LOAN-REGIONS.md)
cover two checked callers, one with a fixed array and the other with
a vector. Use the frozen compiler and build the NativeProof modules
for the receipt checks.

```sh
tool=target/release/kamotsu
python3.12 -B formal/lean/audit/S1/loan_regions.py --release --jobs 1 --kamotsu "$tool"
python3.12 -B formal/lean/audit/NativeProof/vector_slice.py --mutations
python3.12 -B formal/lean/audit/NativeProof/vector_slice_receipt.py --kamotsu "$tool"
python3.12 -B formal/lean/audit/NativeProof/evidence_read.py
```

The audit checked 36 modules and 96 conclusions. Each caller stages
five loans. Each now closes all 18 original obligations. The four
changed sources each reopened the expected goal. The general theorem
preserves disjoint terminal elements and ranges across any number of
roots, with order-independent restoration and readback. It assumes
successful setup and correctly shaped callee replies. For repeated projections see the
[nested program audit](../formal/lean/audit/S1/nested_loan/PROGRAM.md).
Arbitrary callee preservation and the production generation of all
bounds and separation obligations remain open.

The vector version previously stopped at 17/18. Row 17,
`main::fan#s5.precondition.2`, now uses `makoto-linear/4-vector-slice/1`.
This fallback follows the existing proof searches. It is confined to a
positive length test on a direct slice of an integer vector, with
unique binder declarations. It retains all original hypotheses. The
[receipt proof](../formal/lean/audit/NativeProof/VectorSliceBounds.lean)
uses the original length and endpoint facts to establish `0 ≤ 2`,
`2 < 4` and `4 ≤ 6`. It checks the 296-byte receipt separately from
those bounds and proves the quantified claim. The array fixture uses
no new selector. The new evidence identity is limited to rules 2.
Unsupported shapes, missing bounds and false or malformed inputs must
remain open. The original arithmetic checker is unchanged.

### Vector storage on 2026-12-20

The [storage replay](../formal/lean/audit/S1/README.md#vector-reservation-and-storage)
runs independently from the complete S1 command. It requires the same
Lean and Rust tools and the same frozen release compiler.

```sh
python3.12 -B formal/lean/audit/S1/reserve_storage.py --release --jobs 1 \
  --kamotsu target/release/kamotsu
```

The combined storage audit replayed 28 modules and checked the
transitive assumptions of 74 conclusions. The proof connects the
64-bit process growth plan to the S1 result,
allocator cursor and Core declaration. It checks arbitrary reservation
histories including retries, final release, preservation of the old
allocation and invalidation of earlier allocation generations. The
decoded `u8` fixture uses wrapper 6. The readback proof requires a
fixed-width encoder and recovers every element after each history.

The [owner proof](../formal/lean/audit/S1/HeapOwners.lean) checks arbitrary
interleavings of reserve and release across multiple owners. Starting
with disjoint live ranges, each grant must provide a fresh, non-null
range that fits in 64 bits before freeing the old allocation. The proof
preserves disjointness including spare capacity and excludes stale
permissions even when another owner reuses both address and generation.
The [controls](../formal/lean/audit/S1/HeapOwnersControls.lean) include
two overlap failures, address wrap, denial, retry and reuse. These are
atomic model operations. The allocator guarantee, actual C lifetimes,
raw pointer access, destructors, scheduler and library reallocation
and behavior under concurrent aliases remain open.

### Heap calls and task progress on 2026-12-20

Use the [S1 prerequisites](../formal/lean/audit/S1/README.md) and the
same frozen compiler for each release, verification and locked rebuild.

```sh
python3.12 -B formal/lean/audit/S1/check.py --release --heap-only --jobs 3 \
  --kamotsu target/release/kamotsu
python3.12 -B formal/lean/audit/S1/task_rights.py --release --jobs 1 \
  --kamotsu target/release/kamotsu
```

The [heap interpretation](../formal/lean/audit/S1/README.md#heap-contracts-and-direct-calls)
proves both directions of all 11 declared contracts for arbitrary
element values. For the direct wrappers the kernel reads all 37,892 Core
bytes. Their five original obligations passed. Removing the guards
reopened all five. The six undeclared operations failed with `U0007`.
The first remaining issues are the six missing specifications, general
composition through aliases and temporaries, and the runtime's physical
storage and failure behavior.

The [task audit](../formal/lean/audit/S1/TASK-RIGHTS.md) checked 25 modules
and the transitive assumptions of 72 conclusions, including a 7,177-byte
production Core fixture with a spawn, join and allocation fallback.
It derives handle validity and excludes cyclic join waits for every
schedule under its local permission rules. The host still needs an
admissible reply. The native worker postcondition passed and changing
the worker's result reopened it. The other source controls distinguished
detachment and a changed fallback. General transfer proofs from production
Core, runtime scheduling, fairness and cancellation remain open.

### Field ownership and release checks on 2026-12-20

Use the [S1 prerequisites](../formal/lean/audit/S1/README.md#field-drops-at-joins)
and one frozen checkout per target directory. Export the three library
pins as described in [AGENTS.md](../AGENTS.md) and retain the historical
Git objects in the disposable copies for both signed regressions. The
gate test also needs an older reader, built here from `90a2dd10`. Set
`LEAN_BIN` to the Lean 4.30.0 binary directory. Start with Lean and elan
outside the ordinary tool path. The two S1 commands add Lean for the
maintainer checks and the audit isolates each native release subprocess.

```sh
export RUSTUP_TOOLCHAIN=1.94.1 CARGO_INCREMENTAL=0 LEAN_NUM_THREADS=2
export KAMOTSU_PYTHON="$(command -v python3.12)"
if command -v lean || command -v elan; then exit 1; fi
PATH="$LEAN_BIN:$PATH" python3.12 -B formal/lean/audit/S1/check.py --release --drops-only
python3.12 -B formal/lean/tests/check_tokens.py
cargo test --locked --offline -p makoto-validate -p makoto-front -p makoto-interp
cargo test --release --locked --offline -p makoto-interp --lib benchmark_tree_inference -- --ignored
cargo test --locked --offline -p makoto-cgen --no-fail-fast
mkdir "$work/reader"
git archive 90a2dd10 | tar -x -C "$work/reader"
(cd "$work/reader" && CARGO_TARGET_DIR="$PWD/target" cargo build --release --locked --offline -p kamotsu)
export KAMOTSU_01="$work/reader/target/release/kamotsu"
export KAMOTSU_EVIDENCE_CACHE=off
cargo build --release --locked --offline -p kamotsu --bin kamotsu
PATH="$LEAN_BIN:$PATH" python3.12 -B formal/lean/audit/S1/check.py --release --jobs 4 --controls \
  --kamotsu target/release/kamotsu
target/release/kamotsu --package libraries/norito proof-coverage --report "$work/norito.json"
cargo test --release --locked --offline -p kamotsu --test native_proofs -- --include-ignored
cargo test --release --locked --offline -p kamotsu --test services_acceptance \
  --test services_core --test services_digests --test services_gate --test services_soundness \
  -- --include-ignored --test-threads=4
cargo test --release --locked --offline -p kamotsu --test services_env \
  --test services_native_arguments --test services_reserve --test services_std \
  --test services_tcp --test services_wording -- --include-ignored --test-threads=3
cargo test --release --locked --offline -p makotoc --test services_export -- --include-ignored
```

The [validator](../crates/makoto-validate/src/validate.rs) now distinguishes
a field dropped on one incoming path from a field released on every
path. This prevents overwriting a live vector and returning with an
unreleased sibling after different arms dropped different fields.
Releasing every field of a declared linear wrapper still requires
consuming the wrapper. Exhausting the loop analysis bound is a refusal.

The [field proof](../formal/lean/audit/S1/README.md#field-drops-at-joins)
checks 50 conclusions including nested control flow and separate linear
move obligations. The kernel and validator agreed on all 1,104 Core
cases. Of the 1,024 affine cases, 16 passed and 1,008 were refused.
Of the 80 linear cases, 7 passed and 73 were refused. The earlier
validator accepted seven of the current linear refusals. The validator,
front end and interpreter passed 118, 277 and 108 tests respectively.
The separate release benchmark checked tree inference down to depth
262,144. The C backend passed 206 tests on this Mac. The remaining
Windows image test passed on Debian ARM64 with LLVM 19.1.7. Both ARM64
and x86-64 PE images reproduced and the import control failed as expected.
This checks cross-compilation only. The [identifier check](../crates/makoto-cgen/tests/fixed_names.rs)
compared 269 fixed names against 32 templates, including the Metal
functions and task resume labels, and detected deliberate collisions.

To repeat the Windows test in a Debian ARM64 guest with
`/usr/bin/clang` and `/usr/bin/lld-link`, run

```sh
cargo test --release --locked --offline -p makoto-cgen --lib \
  both_windows_images_are_reproducible_and_restrict_imports -- --ignored
```

The earlier frozen Apple ARM64 release compiler (executable SHA-256
`52e12da5b3071b00a5d9052841edaba2b41f322442ed6540b8a51c16efa41e94`)
replayed 2,804/2,804 pinned Norito goals. All 38 native proof tests
passed, including both historical signed releases, independent
verification, locked rebuilds and mutation controls. The pinned Norito
reports matched by ID, class, goal digest and replay decision across
both Mac builds. That service run passed all 64 acceptance tests,
ten Core controls, two compatibility checks, eleven gate tests and 54
source fixtures. This includes an independent 0.1 reader refusing the
0.2 Ofuda at step 1. All 36 additional service tests and three library
export tests passed, including a Rust caller linked under both names.

The [host audit](../formal/lean/audit/S1/host_table.py) compared all
51 Core operations to 50 declarations and the built-in wipe rule.
All 20 changed inputs were distinguished, including four changed
contract shapes that parse successfully. The inventory check rejected
ten changes and the schema reader decoded all eight Core goldens.
The loan matrix accepted 402 calls and rejected 327 with `E0652`.
Across the 71 fixtures, 73 programs passed independent verification and
the locked rebuild. The CLI refused 126 source edits at the expected
open obligations. The complete S1 audit replayed 278 modules and checked
the assumptions of 1,654 conclusions. The compiler digest matched before
and after the run.

In a separate frozen tree with Python 3.12 first on the tool path,
`bash formal/lean/check.sh` passed the prelude, parallel dispatch,
shift and lane checks, the CRC-16 and UTF-8 audits, the proof corpus
and the token check. The real-goal harness checked 160 goals from
16 programs. It closed 140 automatically and kept 20 open as expected.

The first open families include general correspondence of the Rust
validator to S1, layout and borrow derivation, emitted destructor
effects, concurrency, and general obligation generation. These checks
do not change the trusted checker or its proof profile.

### Services frameworks and Linux on 2026-12-20

Use a frozen release compiler with Python 3.12. The [framework driver](../scripts/check-services-frameworks.py)
copies only package manifests and sources into private directories. The
second invocation builds the JSON corpus, synchronization stress program
and HTTP demo. It uses local loopback for the server and client.

```sh
python3.12 -B scripts/check-services-frameworks.py
python3.12 -B scripts/check-services-frameworks.py --conformance
python3.12 -B scripts/check-services-frameworks.py --tokio-seeds --jobs 4
python3.12 -B scripts/check-services-frameworks.py --native-examples
```

| In-tree library | Replayed obligations | Interpreter tests and examples | Byte-identical files including the lock |
| --- | ---: | ---: | ---: |
| serde_json | 2,363 | 126 | 2,366 |
| tokio | 1,677 | 196 | 1,680 |
| actix_web | 6,004 | 499 | 6,007 |

These are three separate linked inventories on Apple and Linux ARM64. The 10,044
goals include dependencies once per package. All three unreviewed
releases use `makoto-linear/4` with empty assumption and partial lists.
The driver compares the ordered IDs, classes and goal digests to
coverage and pins each inventory and source tree. Both ARM64
repetitions disabled the witness cache for both builds, both independent
verifications and the coverage pass. All 126 JSON cases
also ran natively. The two networking libraries use their recorded
interpreter worlds in the release check.

The fourth command now requires complete native observations. The
[frozen Apple ARM64 run](services-native-examples.md) matched all 821
linked cases in each of four modes. The interpreter, checked native
execution, ASan and TSan all passed 126 JSON, 196 Tokio and 499 Actix
Web cases. The old harness skipped 114 Tokio and 177 Actix
examples with `K0506`. Tokio also appears in the Actix closure, so these
cover 177 distinct examples. The new harness observes detached values
and still refuses values that could carry live resources. The earlier
executable failed this gate. Repeating the full comparison on Linux
and validating the live-resource paths remain open.

The third command isolates the existing
`spawn_and_join(10000, 256, true)` call in a temporary copy of the Tokio
stress driver. All 16 interpreter seeds returned 20,000 result words,
zero missing or duplicate IDs, zero lost results and zero running tasks
at exit. This exercises different interpreter schedules. The native
scheduler is independent of those seeds.

The native application driver replayed 2,512, 1,849 and 6,080 goals
respectively. JSON agreed on 7,575 records from 1,259 documents,
eleven exact-object cases and ten Rust known answers. The native Tokio
driver joined 10,000 tasks, received 32,000 channel messages and
delivered 1,000 one-shot replies without a failed check. The HTTP demo
passed 90 cases including keep-alive, timeout handling and
graceful shutdown. A separate run of
`python3.12 -IB libraries/actix_web/conformance/soak.py "$demo" 200000 16 500`
against the first frozen checked build completed 200,000 requests on
400 connections with zero errors. The first and last fifth median RSS
after warm-up differed by 48 KiB. This uses the local conformance
oracles and a checked build.

The [Rust writer comparison](../scripts/check-services-json-rust.py)
builds the actual Kasumi literal writer at `ec0e5db0` with its vendored
serde_json 1.0.151 and the receipt and audit functions from Niue Payments
at `d3111b81`. It takes those Git objects from the local repositories
without using any working-tree edits. Use Python 3.12 and Rust 1.94.1
with the [locked Rust dependencies](../scripts/services-json-rust/reference.lock)
available offline. Supply a new path for the report.

```sh
python3.12 -IB scripts/services-json-rust/test_reference.py
RUSTUP_TOOLCHAIN=1.94.1 python3.12 -IB scripts/check-services-json-rust.py \
  --kasumi ../kasumi --niue-payments ../niue-payments --report "$work/writers.json"
```

The direct comparisons on Apple ARM64 use the same 1,259 documents
for each operation. The parser decision matched for 806 acceptances
and 453 refusals. Every jointly emitted byte sequence agreed. Four
reader tests check valid replies, difference attribution, missing and
extra lines, changed output, canonical input flags and error codes.
An allocation failure cannot count as agreement on malformed JSON.

| Rust writer | Identical output | Both refused | Only Makoto refused |
| --- | ---: | ---: | ---: |
| Kasumi literal | 711 | 453 | 95 |
| Niue audit | 711 | 453 | 95 |
| Niue receipt | 474 | 709 | 76 |

Across the three comparisons 266 results differed on 146 distinct
documents. For Kasumi and audit all 95 additional refusals were
duplicate keys. Rust's generic `Value` has already collapsed them.
The receipt writer additionally accepted documents that Makoto refused
for duplicate keys (24), integer range (48) or a floating number (4).
These counts use the first Makoto error for each comparison. The
script pins the corpus and every differing document, error offset and
Rust output digest. Add `--require-parity` to require zero differences.
That gate remains open. The comparison uses generic JSON values.
The separate [typed browser receipt comparison](services-niue-receipts.md)
uses Niue's two checked Serde declarations and compares only the
published payload. All 150 cases agreed. The two implementations produced
18 identical payloads, refused 122 inputs in the typed reader and rejected
10 more at the browser-safe writer limit. The Makoto application replayed
2,517 obligations. Two clean exports produced byte-identical executables.
Neither signature verification nor business validation is covered here.

```sh
RUSTUP_TOOLCHAIN=1.94.1 CARGO_BUILD_JOBS=1 KAMOTSU_JOBS=1 \
  python3.12 -IB scripts/check-services-json-receipt.py \
  --kamotsu target/release/kamotsu --report "$work/typed.json"
```

For Linux use the [two recipe commands](../examples/0.2/DEFINITION-OF-DONE.md#linux-reproduction).
Debian 13 ARM64 and x86-64 guests on Apple ARM64 used Rust 1.97.1
and LLVM 19.1.7. The x86-64 tools and echo programs ran under Rosetta.
The frozen build including the linear-wrapper and symlink fixes had
Linux toolchain fingerprint
`a4436ba8b61a5fac8d7ed7961300de6f839dc0cfaf5425d151bdceb28714ab3f`.
Each target reproduced the clean echo builds. Its test-signed release
passed independent verification, all 233 witnesses, the locked rebuild,
559 wire controls, negative approval and executable checks, 1,021 send
schedules and two rounds of loopback trials.

| Target | Echo executable SHA-256 |
| --- | --- |
| Linux ARM64 | `4f545b5907836432fa6dd4a2b16b2f8d1b77dcafb20323a680d7af4816a23ac7` |
| Linux x86-64 | `aa6eef0f6807bee57804f059c30628766b793ce8bf4f48ab2ec941ce959438c8` |

Both Linux guests passed 71 selected Kamotsu tests each, including 52
source soundness cases, ten Core tests and two compatibility checks.
Each also passed the static C runtime regression in `linux_services`.

The final ARM64 Linux compiler (SHA-256
`2c46287f6991d58a660d5649aff8813f1fbf82a0d0ac351435de234e4fa95e87`)
also reproduced all 10,053 files in the table above. All 821 interpreter
cases and all 126 native JSON cases passed. The Linux run started
three concurrent invocations of the framework driver with
`KAMOTSU_JOBS=4`, one per `--package` value. It used the driver before
the application and package copy helpers were shared with the glibc
test. The shared version repeated the same inventories on Apple ARM64.

The preceding Linux toolchain
`98e3abbb4521ff13456a4f67b67e42cf2f6360d22687c033dda729da2dbf8661`
predates the linear-wrapper fix. On ARM64 it matched the three library
inventories above, all 821 interpreter cases, 126 native JSON cases and
10,053 reproduced files. All 16 Tokio interpreter seeds passed there too.
The ARM64 guest also matched 112 native comparisons across all seven
services packages and 16 seeds each. The library locked rebuild in this
earlier run could reuse witnesses. The independent verifier ran without
the cache.
The JSON application passed all 7,575 records on both guests. The full
Tokio application replayed 1,849 goals on both and then hit `K0102`
and `C0712`. Its linked TLS calls require OpenSSL. The static Linux
`/2` recipe currently admits embedded components only.

For the [supplementary application tests](../scripts/check-services-glibc.py)
use a Linux glibc host with Clang, LLD, OpenSSL 3 development headers
and curl.

```sh
cargo build --release --locked --offline -p makotoc
/usr/bin/python3 -B scripts/check-services-glibc.py
```

The Debian ARM64 compiler (SHA-256
`bc1d18bfa8a9152b8deb450efa963afc6ce103a3096aa5268fd3777a0f70aea4`)
verified all 1,849 Tokio and 6,080 Actix application obligations with
zero cache hits. The checked C matched the Mac emissions by SHA-256.
With glibc 2.41, Clang and LLD 19.1.7 and OpenSSL 3.5.9, both programs
passed the task, message and HTTP checks above. The two x86-64 Linux
programs passed the same checks under Rosetta using the Mac emissions,
Clang's Linux x86-64 target and Debian's x86-64 libraries. This exercises
the system allocator and installed TLS library. The static `/2` release
and x86-64 compiler checks for these applications remain open.

The [runtime regression](../crates/makoto-cgen/tests/linux_services.rs)
caught an incorrect error for a final symlink in directory mode 7.
Linux still enforces `RESOLVE_NO_SYMLINKS` for every component. Both
guest architectures passed the glibc host contracts with TLS and BLS
in both execution modes, plain and under ASan with UBSan and TSan.
The static musl and mimalloc scheduler stress runs are separate.

First open families include a single final compiler revision through
every Linux fixture and package sanitizer, full native example coverage,
general framework contracts and the external repositories, typed
requests to the deployed Rust services, physical x86-64 performance
and independent review. Guest timings do not establish those performance
gates. The [workflow](../.github/workflows/kamotsu-package-tests.yml)
defines further jobs. Local results do not attest a hosted workflow run.

For the [P4 offline checks](../crates/makoto-cgen/benchmarks/reconciliation/linux.md)
use the grouped and count archives and their original x86-64 pairs.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
e=target/services-02
b="$e/7f2d9dfc-grouped"
v="$e/7f2d9dfc-validation"
grouped="$e/7f2d9dfc-grouped-p4-linux-x86_64/p4"
count="$e/7f2d9dfc-closure-p4-linux-x86_64/p4"
python3.12 -OB "$bench/room_linux.py" --archive "$b" --grouped
python3.12 -OB "$bench/room_linux.py" --archive "$v" --count
python3.12 -OB "$bench/p4_build.py" --archive "$b" --check --out "$grouped"
python3.12 -OB "$bench/p4_build.py" --archive "$v" --count --check --out "$count"
python3.12 -OB "$bench/p4_native_tests.py" --archive "$b" --pair "$grouped"
python3.12 -OB "$bench/p4_native_tests.py" --archive "$v" --count --pair "$count"
```

Both archives and pairs passed validation. The grouped checks rejected
eight controls and the count checks rejected 33. These commands inspect
the retained evidence without executing the Linux payloads.

### S1 execution and obligation generation on 2026-12-22

[Reproduction and scope](../formal/lean/audit/S1/README.md) for the
[finite package theorem](../formal/lean/audit/S1/Package.lean),
[typed Core projection](../formal/lean/audit/S1/Schema.lean),
[arithmetic table proof](../formal/lean/audit/S1/ScalarTable.lean),
[byte-bound addition proof](../formal/lean/audit/S1/Release.lean),
[countdown proof](../formal/lean/audit/S1/FlowRelease.lean),
[word procedure theorem](../formal/lean/audit/S1/FlowGeneral.lean),
[extended control theorem](../formal/lean/audit/S1/FlowExtended.lean),
[mutable call theorem](../formal/lean/audit/S1/MutRelease.lean),
[projected loan theorem](../formal/lean/audit/S1/ProjectionRelease.lean),
[dynamic array theorem](../formal/lean/audit/S1/DynamicRelease.lean),
[mixed call theorem](../formal/lean/audit/S1/ArrayRelease.lean),
[mixed control theorem](../formal/lean/audit/S1/CrossRelease.lean),
[two-array call theorem](../formal/lean/audit/S1/MultiRelease.lean),
[repeated mixed call theorem](../formal/lean/audit/S1/ChainRelease.lean),
[nested mixed call theorem](../formal/lean/audit/S1/ForestRelease.lean),
[nested countdown theorem](../formal/lean/audit/S1/GridRelease.lean),
[running sum and short-circuit theorem](../formal/lean/audit/S1/NestRelease.lean),
[weighted countdown and Boolean tree theorem](../formal/lean/audit/S1/WeightedRelease.lean),
[signed scale theorem](../formal/lean/audit/S1/SignedScaleRelease.lean),
[interleaved call theorem](../formal/lean/audit/S1/InterleaveRelease.lean),
[live byte branch theorem](../formal/lean/audit/S1/DispatchRelease.lean),
[signed call tree theorem](../formal/lean/audit/S1/BlendRelease.lean),
[nested cut theorem](../formal/lean/audit/S1/BlendNested.lean),
[execution from valid rows](../formal/lean/audit/S1/BlendActualRelease.lean),
[independent endpoints](../formal/lean/audit/S1/DualSliceRelease.lean),
[signed mixed call theorem](../formal/lean/audit/S1/DualMixRelease.lean),
[per-loan endpoint theorem](../formal/lean/audit/S1/SplitMixRelease.lean),
[signed slice theorem](../formal/lean/audit/S1/SignedSliceRelease.lean) and
[boxed ownership theorem](../formal/lean/audit/S1/LinearRelease.lean).
Use the pinned Lean toolchain and Linux release tools in a frozen checkout
with a separate Cargo target directory.

```sh
export RUSTUP_TOOLCHAIN=1.94.1 KAMOTSU_EVIDENCE_CACHE=off LEAN_NUM_THREADS=2 CARGO_INCREMENTAL=0
cargo fetch --locked
cargo build --release --locked --offline -p kamotsu
python3 -B formal/lean/tests/check_tokens.py
python3 -B formal/lean/audit/S1/check.py --release --kamotsu target/release/kamotsu
python3 -B formal/lean/audit/S1/check.py --release --controls --kamotsu target/release/kamotsu
cargo test --release --locked --offline -p kamotsu --lib native_proof::replay_tests::linear4
cargo test --release --locked --offline -p kamotsu --lib native_proof::lower::tests
python3 -B formal/lean/audit/NativeProof/evidence_read.py
cargo test --release --locked --offline -p ukehi
cargo test --release --locked --offline -p kamotsu --test native_proofs
cargo test --release --locked --offline -p kamotsu --test native_proofs -- --ignored
target/release/kamotsu --package libraries/norito proof-coverage
```

Independent module replays use two workers. Add `--jobs 1` to either S1
command to run one at a time. The release builds, locked rebuilds and
combined assumption audit remain sequential.

Kernel replay passed with and without controls. The audit checked the
transitive assumptions of 2,791 distinct conclusions normally and 3,277 with
controls. Across 125 fixtures, 127 source variants passed independent release
verification and identical locked rebuilds. The release build refused 227 invalid variants
at the expected obligations. The original fixture has 5,049 canonical
Core bytes with identity
`sha256:4d6ebcd353fb0f3bfb7a80681ac671fe9f5d79df6ae41d642330f8ae9404ecbc`.
Both operand orders passed 8/8 obligations and independent verification of
ordinary and locked releases. Doubling the first operand left
`main::add#s0.overflow.1` and `main::add#s1.postcondition.1` open. Raising
the limit by one left only the overflow goal open. Neither produced a release.
The inventory rejected fourteen constructor and declaration changes,
including changes to both operator lists and to the macro that emits
the enums and their `ALL` tables. It tracks
17 statement and 16 rvalue forms. The allocation model covers 17 heap
operations of which 11 have declared contracts. Both environment operations
have separate capture and lookup proofs. The host audit compares all 51
record shapes, including built-in wipe, and distinguishes nine contract edits.
All 51 host tags round-trip. The status proof limits successful signal waits
to 2, 3 or 15. Both stat calls can write fresh bytes in the first 64 positions.
The typed reader preserves `clear_registers` when present and omits the
false default. Clearing registers on return needs a machine-code proof.
The scheduler simulation checks returning operations and keeps the draft
`runtime_workers` declaration closed to verification.

The [second fixture](../formal/lean/audit/S1/scalar/main.mkt) has 14,126
canonical Core bytes and identity
`sha256:1274cce299017ad3a789932ff915797256f1ac44ad90b5d69243ad65c3291559`.
The table proof handles arbitrary arity and consecutive checked arithmetic
temporaries. The fixture passed 33/33 obligations, including eight sealed
examples, with independent verification and an identical locked rebuild.
The substitution `a + b + b` left `main::combine#s1.overflow.1` and
`main::combine#s2.postcondition.1` open. The syntax projection checks
every field and span and bounds recursion to 128 levels per family.
The Lean VM decoded all eight digest-pinned Core goldens, including the
Norito golden, covering 228 function records, 95 specification functions
and seven lemmas. This is a syntax regression only.

The [flow fixture](../formal/lean/audit/S1/flow/main.mkt) has 6,930 canonical
Core bytes and identity
`sha256:c1b35f14422cd47126656a5078771edb2655ccda5946d54fa590492f69c73580`.
The original program and a variant that subtracts two with a matching
contract each passed 7/7 obligations, independent verification and an
identical locked rebuild. Lean proves that `drain` in the original program
terminates and returns zero for every seed from 0 through 100. Eight other
source mutations left exactly nine false obligations open, each with a
checked counterexample. The [trace proof](../formal/lean/audit/S1/FlowTrace.lean)
recovers the obligations of each procedure and nested statement from
the ordered inventory. The [transfer proofs](../formal/lean/audit/S1/FlowLink.lean)
handle selected branch states and reached loop heads. The
[call proof](../formal/lean/audit/S1/FlowCall.lean) handles arbitrary lists
of word arguments and contracts, including a swapped-argument rejection.

[Total.released](../formal/lean/audit/S1/FlowGeneral.lean) proves total
correctness for every accepted table of private word procedures. It
composes checked instructions, branches, register-ranked loops and calls
along checked acyclic edges. The [accumulator](../formal/lean/audit/S1/accumulate/main.mkt)
has 8,267 canonical Core bytes and identity
`sha256:391e5c785516a2801cdd0cd4a5d16e84e4d51a4ed1e74f0167340d46e5a4f11a`.
The nine obligations cover two loop variables and a two-argument helper.
Lean derives termination and the exact return value for every unsigned
32-bit seed directly from the decoded table. The release passed independent
verification and an identical locked rebuild. Changing the call's increment
to zero leaves only `main::accumulate#s2.invariant_preserved.1` open.
Lean checks a counterexample at seed two and rejects the original inventory
for the changed bytes.

[Extended.released](../formal/lean/audit/S1/FlowExtended.lean) also covers
branches with one surviving arm, returns inside loops, local and labeled
breaks and continues, and direct self-calls. Its call order combines a
checked priority for distinct procedures with an arithmetic measure at
entry. Both the loop and recursion proofs allow a final descent from
zero to a negative value. The [five added programs](../formal/lean/audit/S1/extended.py)
replay 31/31 obligations. Lean proves that each main word procedure
terminates with zero on every unsigned 32-bit input. Eleven edits each
reopen exactly one obligation. The checks include a loop with two
breaks in the reverse order of version allocation and a forward call
from a loop to a recursive helper with a precondition. Separate checks
reject cyclic calls between procedures, jumps to a loop from its own
head and reuse of a valid inventory for changed Core.

The [tuple checks](../formal/lean/audit/S1/tuple_cases.py) cover 18/18
obligations for a two-component recursive measure and a three-component
loop measure. Six edits reopen one termination goal each. The
[mutable call checks](../formal/lean/audit/S1/mutable_cases.py) cover
18/18 obligations for repeated swaps, mixed argument modes and a forward
call that clears a local. Eight edits reopen one goal each. These proofs
track pre-call values and writeback to distinct whole roots.

The [loan control cases](../formal/lean/audit/S1/control_cases.py) add
54/54 obligations across seven programs. A call through two exclusive
parameters preserves a loop sum. A conditional recursive reborrow inside
a loop reaches a shared lower bound while the caller returns its entry
value. Other cases cover both arms writing the same root, early returns
and writes before labeled breaks and continues to both local and
enclosing loops. Sixteen edits each
reopen one goal at the expected site. The [loop proof](../formal/lean/audit/S1/MutLoop.lean)
refreshes roots written only through loans. The [call proof](../formal/lean/audit/S1/MutCall.lean)
compares the recursive arguments with the saved entry measure even
when the caller has already written through its parameter.

The [loan matrix](../formal/lean/audit/S1/loan_matrix.py) compares the
Lean rule with the compiler on every ordered triple of values and loans
from three mutable word slots. Both accept 402 combinations and reject
327. Each compiler refusal must report `E0652`.

The [projected loan cases](../formal/lean/audit/S1/projection_cases.py)
cover 4/4 obligations for a pair of word fields and 10/10 for two
mutable slices of one byte array. Lean checks the full ordered inventory
against the decoded table. The [execution proof](../formal/lean/audit/S1/ProjectionExec.lean)
establishes the two writes, restoration in either order and preservation
of every other byte. Ten edits reopen one obligation each and Lean
checks a counterexample for each reported obligation. A second
borrow of the same field fails before verification with `E0660`.

The [dynamic array cases](../formal/lean/audit/S1/dynamic_cases.py)
cover 29/29 obligations across six programs. Each borrows one element
or a slice starting at a computed index. Twelve edits each reopen one
obligation. The [frame interpreter proof](../formal/lean/audit/S1/DynamicTotal.lean)
tracks the exact writes for each admitted input. The branch writes at
the input index only when the guard succeeds. Both countdown forms
write the prefix ending just before that index. All three preserve
array length and every element outside the written positions.
The [general frame proof](../formal/lean/audit/S1/DynamicFrame.lean)
tracks the actual projected addresses at each reached call. Its nested
example reborrows boxed fields, changes the selected pair after a
continue and preserves the fourth field through the final break.

The [mixed calls](../formal/lean/audit/S1/array_inputs.py) cover 197/197
obligations in 21 programs with two to five arguments. These include all
six orders of a mutable slice, a shared slice and a copied byte. Nineteen
mutations each reopen one goal, including wrong loads and stores, overlapping
loans, arithmetic overflow or underflow, empty required slices and invalid
endpoints. The frontend rejects two uses after move with `E0650` and one
duplicate move with `E0652`. The [general projection proof](../formal/lean/audit/S1/MixedPaths.lean)
relates ordered disjointness rows to runtime separation given the current
index bindings. The [array proof](../formal/lean/audit/S1/ArrayRelease.lean)
derives those bindings from checked arithmetic and range instructions,
executes the call and proves readback after any restore order.
[Two calls](../formal/lean/audit/S1/ArrayStores.lean) with identical
arithmetic rows produce different stores depending on whether the helper
drops a moved box or consumes its payload.

The [mixed control programs](../formal/lean/audit/S1/cross_inputs.py)
cover 163/163 obligations in twelve programs. Each of three control forms
uses four helper bodies with shared and mutable slices, a copied byte and
an optional moved box. Fifteen edits each reopen one obligation.
[CrossNecessary](../formal/lean/audit/S1/CrossNecessary.lean) derives the
required bounds from all admitted loop heads, including those above the
entry limit, and tests descent with a concrete return after the join.
[CrossTotal](../formal/lean/audit/S1/CrossTotal.lean) proves termination,
exact writes and preservation of other positions for every allocation
schedule. A failed allocation leaves the array unchanged at that step.
A successful transfer clears both the option and box slots.

The [repeated calls](../formal/lean/audit/S1/multi_inputs.py) cover 52/52
obligations in six programs with two independently sized mutable byte
arrays. Eleven edits each reopen one identified goal. The first call
uses the dynamic index on both roots. Later calls can reverse their
order and use a literal first index. Positive upper-bound tests can
nest inside a branch, countdown loop or direct recursion.
[MultiOrder](../formal/lean/audit/S1/MultiOrder.lean) relates each
decoded helper call to its two bounds rows, including skipped arms.
[MultiNecessary](../formal/lean/audit/S1/MultiNecessary.lean) checks
both the innermost access and the continuation after each join.
[MultiReplay](../formal/lean/audit/S1/MultiReplay.lean) uses the actual
call plans and helper assignments. [MultiTotal](../formal/lean/audit/S1/MultiTotal.lean)
proves the exact result on both roots, the origin of each byte and
preservation of untouched cells and unrelated caller slots.

The [three-array cases](../formal/lean/audit/S1/chain_inputs.py) cover
79/79 obligations across a guarded branch, a loop and direct recursion.
Each attempts two allocations per reached body, with different assignments
of the shared slice and two mutable slices. Six edits each reopen one
identified obligation. [ChainOrder](../formal/lean/audit/S1/ChainOrder.lean)
aligns the decoded calls with the bounds and precondition IDs.
[ChainNecessary](../formal/lean/audit/S1/ChainNecessary.lean) reaches each
site after any number of failed allocations. [ChainReplay](../formal/lean/audit/S1/ChainReplay.lean)
executes each decoded plan and the helper body. [ChainRelease](../formal/lean/audit/S1/ChainRelease.lean)
proves the three results and empty box and option slots for every
allocation schedule, including failures between successes. An independent
[schedule](../formal/lean/audit/S1/ChainSchedule.lean) consumes one
oracle entry per attempt in execution order.

The [nested mixed cases](../formal/lean/audit/S1/forest_inputs.py) cover
193/193 obligations. The four-, five-, six- and seven-array programs
contribute 64, 53, 52 and 24 respectively. Nine edits each reopen one
obligation, including arithmetic overflow, a bad slice on a shared-only
root and a false second output length. The seven-array loop replaces
only roots 2 and 6 at its cut. An additional twelve-array run without
output clauses passed 63/63 and rejected an oversized slice on root 11.
That run is separate from the four pinned fixtures.

[ForestOrder](../formal/lean/audit/S1/ForestOrder.lean) recovers every
obligation ID from the decoded calls, control and exit clauses. It also
recovers the cut roots from exclusive loans. [ForestInterval](../formal/lean/audit/S1/ForestInterval.lean)
splits counter intervals at each guard, then checks the continuation
over the entire incoming interval. [ForestRelease](../formal/lean/audit/S1/ForestRelease.lean)
equates that decision and the declared output lengths with validity of
the complete matching inventory. The execution proof tracks copies across
different offsets back to their original cells or successful box allocations.

The [two-loop cases](../formal/lean/audit/S1/grid_inputs.py) cover 133/133
obligations across three programs with 44, 45 and 44 goals. The guard
index and all slice endpoints independently use either countdown plus
a constant. A current byte selects the call. The seven-array case
retains the shared guard root and replaces only roots 2, 5 and 6 at
both cuts. Nine edits reopen ten obligations. A maximum offset fails
both the guard addition and the array bound at different cuts. Changing
only a zero threshold to 129 exposes an oversized slice.

[GridInterval](../formal/lean/audit/S1/GridInterval.lean) reduces the
two-dimensional invariant check to two opposite corners, with separate
rules for empty loops. [GridRelease](../formal/lean/audit/S1/GridRelease.lean)
connects validity of every matched row to this decision and the output
lengths. The [execution proof](../formal/lean/audit/S1/GridRun.lean)
counts exactly `i * j` attempts, tracks each resulting byte and clears
both pairs of owning slots. A [regression](../formal/lean/audit/S1/GridRunExamples.lean)
changes a later branch by accepting or refusing an earlier allocation.

The [running sum cases](../formal/lean/audit/S1/nest_inputs.py) cover
304/304 obligations across six programs with 53, 59, 42, 53, 46 and 51
goals. Thirteen edits reopen fourteen goals. One overflows a sum
before an empty inner loop. Another reaches an oversized guard index
through the right side of `&&`. A third reaches a bad call after
skipping the right side of `||`.

[NestRelease](../formal/lean/audit/S1/NestRelease.lean) covers any
nonempty list of countdowns accepted by the projection. Each starts
from either of two inputs and adds its decremented counter to the
enclosing sum. [NestInterval](../formal/lean/audit/S1/NestInterval.lean)
retains the dependence between the last counter and that sum.
[NestLogic](../formal/lean/audit/S1/NestLogic.lean) checks both layouts
of the guarded comparisons and their merged result. [NestRun](../formal/lean/audit/S1/NestRun.lean)
proves completion, byte provenance and cleanup for every allocation
schedule. The number of attempts equals the product of the selected
seed values.

The [weighted cases](../formal/lean/audit/S1/weighted_inputs.py) cover
330/330 obligations across six programs with 56, 60, 58, 48, 52 and 56 goals.
Ten source edits each reopen one obligation. Three isolate multiplication,
bias and final addition overflow before an empty inner loop. Two make
an invalid read reachable by changing one operand in a repeated comparison.
Another changes `>=` to `<=` and breaks the equality that guarded a load.

[WeightedRelease](../formal/lean/audit/S1/WeightedRelease.lean) relates
the decoded countdowns and ordered rows to the sum of biased, weighted
counters and the selected call. The guards support any tree of `!`,
`&&` and `||` over all six byte comparisons within the Core reader limits.
[WeightedProbe](../formal/lean/audit/S1/WeightedProbe.lean) uses the same
current byte for every occurrence of a cell in one guard.
[WeightedRun](../formal/lean/audit/S1/WeightedRun.lean) follows changes
between iterations and proves provenance and cleanup for each allocation
schedule. The [finite check](../formal/lean/audit/S1/WeightedInterval.lean)
preserves the dependence between a counter and its weighted contribution.
It can leave safe programs open when deciding that a path is impossible
requires more than the [recorded comparisons](../formal/lean/audit/S1/WeightedPaths.lean).

The [signed countdown cases](../formal/lean/audit/S1/signed_scale.py)
cover 42/42 obligations across three programs. Seven edits reopen nine
rows for product or addition overflow, invariant preservation and exit.
[SignedScaleRelease](../formal/lean/audit/S1/SignedScaleRelease.lean)
connects the ordered rows to checked `i64` execution. It proves the final
value equals the initial bias plus the runtime factor times the triangular
number of the initial counter. The cases cover a factor interval crossing
zero and both signed extrema.

The [interleaved cases](../formal/lean/audit/S1/interleave_inputs.py)
cover 252/252 obligations across five programs with 59, 75, 28, 61 and 29 goals.
Seven edits each reopen one row for an endpoint, invariant entry, a length
contract, a runtime product or the addition of that product to the enclosing
index. The
[interleaved call proof](../formal/lean/audit/S1/InterleaveRelease.lean)
permits arbitrary sequences of calls and nested countdowns within the
reader limits. Each loop multiplies its decremented counter by a shared
runtime `usize` scale. Each level can use this product alone or add it to
the enclosing index. A continuation resumes at the enclosing index.
[InterleaveNecessary](../formal/lean/audit/S1/InterleaveNecessary.lean)
realizes the maximal product at a positive cut and reaches each call
by declining earlier allocations. [InterleaveRun](../formal/lean/audit/S1/InterleaveRun.lean)
tracks the exact allocation attempts, byte origins and owning slots.

The [branch cases](../formal/lean/audit/S1/dispatch_inputs.py) cover
284/284 obligations across five programs with 55, 59, 57, 38 and 75 goals.
Six edits each reopen one row for a guard read, slice, invariant or
postcondition. [DispatchRelease](../formal/lean/audit/S1/DispatchRelease.lean)
checks calls and countdowns in either arm and after the join. A guard
loads a byte at the current index plus a constant and compares it with
a threshold. [DispatchReach](../formal/lean/audit/S1/DispatchReach.lean)
constructs both outcomes on independent roots. A join releases the guard
root and a loop gives each written root a fresh value at the cut.
[DispatchRun](../formal/lean/audit/S1/DispatchRun.lean) reads the actual
bytes after earlier writes and proves the selected allocation schedule,
including calls skipped when the first allocation fails.

The [signed slice cases](../formal/lean/audit/S1/signed_slice.py) cover
42/42 obligations across three programs. Eight edits leave thirteen false
rows for overflow, invalid casts, bounds, slice order, helper behavior
and specification reads. [SignedSliceRelease](../formal/lean/audit/S1/SignedSliceRelease.lean)
connects `lo = start + step * delta` and `hi = lo + width` to checked
`i64` arithmetic, both conversions to `usize` and a mutable slice call.
The [execution proof](../formal/lean/audit/S1/SignedSliceRun.lean)
establishes the byte stored at `lo`, the unchanged length and preservation
of every other byte.

The [independent endpoints](../formal/lean/audit/S1/dual_slice.py) cover
30/30 obligations for two stores. The [mixed call](../formal/lean/audit/S1/dual_mix.py)
adds 24/24 obligations on three arrays. Nine edits leave thirteen false
rows, including a product that overflows before the sum cancels it.
Five malformed Core controls check the decoder. The
[corner proof](../formal/lean/audit/S1/DualSliceCorners.lean) establishes
attainable extrema for `start + step * delta` and `finish + stride * shift`
over six independent signed inputs. [DualMix](../formal/lean/audit/S1/DualMixRelease.lean)
derives the common window, grant and refusal effects, and cleanup of
the owning slots from valid rows.

[SplitMix](../formal/lean/audit/S1/SplitMixRelease.lean) uses six independently
bounded signed offsets, converted before two nested countdowns. Each
loan has its own lower and upper offset from the sum of the decremented
counters. The [finite criterion](../formal/lean/audit/S1/SplitMixValid.lean)
is equivalent to validity, including when either loop cannot run.
The [two programs](../formal/lean/audit/S1/split_mix.py) passed 66/66
obligations. Three edits reopen seven rows, covering each empty or
oversized range and a negative cast on a skipped traversal. Five Core
edits test the conversions, counter sum, endpoint operands and range alias.

The [signed call trees](../formal/lean/audit/S1/blend_inputs.py) cover
461/461 obligations across eleven programs. Twin (56) uses two independent
`i64` coefficients. It calls the helper, reads the resulting array twice
and enters a second countdown when the byte is in `[17,20)`. Repeated (61)
reads one cell on either side of a call that writes two other roots.
Edge (27) checks arithmetic even when the loop body makes no call.
Shift (31) changes the index inside a countdown. At the only possible
overrun, the two guard addresses coincide. Side and After (37 each)
read a byte just before the write or at its exclusive upper bound.
Then (39), Else (39), Both (54), Nested (41) and Near (39) preserve
a guard across joins that write elsewhere on its root. Fourteen edits
leave fifteen false rows, including distinct bytes at two addresses and
an actual change of the tested byte on a granted write.
The [decoder](../formal/lean/audit/S1/BlendDecode.lean) checks each factor
slot, cast and data dependency. The [guard proof](../formal/lean/audit/S1/BlendFeasible.lean)
characterizes the possible outcomes of another comparison of the same
cell. [BlendJoin](../formal/lean/audit/S1/BlendJoin.lean) follows the selected
root version when both arms preserve that cell. [BlendDerive](../formal/lean/audit/S1/BlendDerive.lean)
builds valuations from actual inputs, current bytes and allocation
choices. It derives safety of reached arithmetic, reads and calls from
valid rows at every depth. All eleven programs use the resulting
[execution and length theorem](../formal/lean/audit/S1/BlendActualRelease.lean).
Eight refute both `Safe` and `Apart` while passing the
[pointwise check](../formal/lean/audit/S1/BlendPath.lean). Only the
separate [interval equivalence](../formal/lean/audit/S1/BlendNested.lean)
needs address separation to realize both extrema.

The [joined read rule](../crates/kamotsu/src/native_proof/linear4/joined_reads.rs)
uses a separate prepared certificate profile, `makoto-linear/4-joined-reads/1`.
It preserves an observed cell across both a declined allocation and a
granted nonoverlapping splice. [BlendCells](../formal/lean/audit/S1/BlendCells.lean)
proves the equation under the matched hypotheses. Rust matching remains
trusted. The verifier rejected all four rehashed changes to After's
certificate for `main::fill#s26.bounds.2`. The new
[branch read rule](../crates/kamotsu/src/native_proof/linear4/branch_reads.rs)
uses `makoto-linear/4-branch-reads/1`. It requires both arms of each
disjunction to preserve the read through all intervening joins and
splices. [ReadPath.sound](../formal/lean/audit/S1/BlendReadProof.lean)
proves the resulting equation. The verifier refused four rehashed
certificate changes at Both's `main::fill#s43.bounds.2`. The independent
typed readers agreed on 929 controls and read all 54 Both certificates.

A separate [four-call regression](../crates/kamotsu/src/native_proof/replay_tests/linear4.rs)
exercises native proof search on the first and third output lengths.
The earlier search exhausted its branch budget on both. The
[producer](../crates/kamotsu/src/native_proof/derivation/length_joins.rs)
selects the disjunction for the returned array, then tries option
constructors in a fixed order. Both certificates replay with the existing
tree and bounds rules. Removing a leaf or rebinding a certificate to a
false length fails verification. A separate native release check of this
call sequence went from 40/42 to 42/42 receipts and reproduced the locked
release without Lean. Changing the third length from six to seven left
only `main::fill#s26.postcondition.3` open. These measurements are
separate from the Lean fixture counts.

The [boxed word cases](../formal/lean/audit/S1/linear_cases.py) cover
7/7 obligations across an early return, a loop that swaps two boxes
and a recursive call followed by cleanup in the base case. Six edits
reopen one obligation each. The compiler rejects three uses after
move with `E0650` and a repeated argument with `E0652`. The
[ownership proof](../formal/lean/audit/S1/LinearFlow.lean) checks that
each return consumes all owned slots, separately from the payload
proof. The `s1-proofs` CI job runs the full audit with controls.

Ukehi now intersects normal completion and all targeted continues for
loop cuts, propagates outer jumps through nested loops, and consumes a
moved switch input before processing the arms. [Masks](../formal/lean/audit/S1/Masks.lean)
proves the per-root transfer and [Binders](../formal/lean/audit/S1/Binders.lean)
connects sorted, deduplicated identities to the join proof. The 228 Ukehi
tests and all 38 native proof regressions passed, including the seven
acceptance fixtures and both signed Norito revisions. The separate pinned
library replayed 2,804/2,804. The ignored tests require the historical
Git objects in the three library repositories.

**First open proof families.** Supply and justify frame facts at loop
cuts to preserve unaffected cells of written roots. Make the finite
guard check account for correlations between reachable indices,
coefficients and earlier tests. Combine per-loan endpoint arithmetic
with arbitrary signed call trees, including distinct counter expressions
and signed arithmetic evaluated in the loop body. Cover
comparisons of computed values and predicates on other types.
Extend mixed calls beyond three distinct roots per site.
Cover same-root disjoint loans with other roots, nested places,
additional helper bodies, arbitrary argument orders and multiple moved
owners per call.
Cover partial moves, aggregate drops, allocator behavior and public
contract cases.
Interpret the remaining decoded Core and specification forms. Prove how
Rust obtains each guard, version, edge effect and ordered goal used in
the join and loop models. Discharge the remaining
ownership, task-handle, host and intrinsic adapter premises. Connect accepted
evidence to those proofs for arbitrary releases. The installed verifier
continues to trust Ukehi at S0. The [independent audit](native-proof-soundness.md#core-02-and-rules-2)
and [ARM64 inventory](arm64-qualification-inventory.md) track different claims.

### Ordered 0.1 source assumptions on 2026-12-20

The [ordered inventory](../formal/lean/audit/NativeProof/SourceSites.lean)
and [syntax projection](../formal/lean/audit/NativeProof/ParsedAssumptions.lean)
prove that each modeled source occurrence survives lowering in ledger order.
The result holds for arbitrary nesting and numbering, including two
functions that reuse the same site number. A validated prefix of
bodyless required records leaves the decision unchanged.

Run the [maintainer driver](../formal/lean/audit/NativeProof/check.sh)
for the full suite. To repeat just this part, use a frozen checkout,
the pinned Lean toolchain and an isolated Cargo target on Apple ARM64.

```sh
set -eu
work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/target" RUST_MIN_STACK=16777216
cargo build --release --locked --offline -p kamotsu --bin kamotsu
cp "$CARGO_TARGET_DIR/release/kamotsu" "$work/kamotsu"
cargo test --locked --offline -p makoto-syntax -p makoto-front -p ukehi --lib
cargo test --release --locked --offline -p kamotsu --test native_proofs -- \
    --include-ignored --test-threads=2 the_compiler_refuses_an_unused_assumption_without_lean \
    release_replays_witnesses_and_enforces_the_artifact_and_policy_gates \
    search_library_releases_ search_executable_releases_ \
    divrem_library_releases_ divrem_executable_releases_ \
    mask_library_releases_ mask_executable_releases_ \
    codec_library_releases_ codec_executable_releases_ \
    fill_library_releases_ fill_executable_releases_ \
    ledger_library_releases_ ledger_executable_releases_
cd formal/lean
lake build --wfail Makoto.V2 Makoto.Proof.Seq
mkdir -p .lake/build/lib/lean/audit/NativeProof
for unit in AxiomCheck AssumptionLedgerSource AssumptionLedger \
            SourceAssumptionRules SourceAssumptions SourceSites ParsedAssumptions
do
    lake env lean -DwarningAsError=true \
        -o ".lake/build/lib/lean/audit/NativeProof/$unit.olean" "audit/NativeProof/$unit.lean"
    lake env leanchecker "audit.NativeProof.$unit"
done
python3 -B audit/NativeProof/assumption_ledger.py --mutations --compiled
python3 -B audit/NativeProof/source_assumptions.py --mutations
python3 -B audit/NativeProof/source_assumption_cases.py --kamotsu "$work/kamotsu"
lake env python3 -B audit/NativeProof/parsed_assumptions.py \
    --kamotsu "$work/kamotsu" --lean-output "$work/ObservedSources.lean"
```

The [observer](../formal/lean/audit/NativeProof/parsed_assumptions.rs)
and [comparison](../formal/lean/audit/NativeProof/parsed_assumptions.py)
checked 61 packages with 92 ordered entries and 15 empty ledgers.
Each package has three replayed results covering file and byte origins,
local site numbers and the gate decision. The fixtures include repeated
propositions, a Unicode comment, operands that return early and
two five-file packages. The latter declare functions in a specification
file and implement them in reverse order. The ledger follows declaration
order. Ten changes to observations failed the comparison. Lean separately
distinguished an exchanged pair, a dropped declaration and shifted numbers.

The [source check](../formal/lean/audit/NativeProof/source_assumptions.py)
covers 29 rules across 115 Rust functions. Five paired controls check
that the 0.1 compiler refuses constant functions, grouped imports and
calls in constant expressions. In the ordinary counterpart of each
program the assumption reaches the ledger.
The [ledger check](../formal/lean/audit/NativeProof/assumption_ledger.py)
also covers register clearing on intrinsic records and distinguishes
the original program from copied and borrowed blocks used for comparison.
Both checks preserve the existing rule values. The source check rejected
24 unexpected edits. The ledger check rejected 22 edits and three new
declarations containing statements. All 29 source and 18 ledger rule changes
broke their respective Lean proofs. The compiled ledger observer distinguished
23 altered implementations, including changes to all four fields and entry order.

On the frozen Apple ARM64 checkout, all 51 source commands and all eight
ARM64 fixture commands from the driver passed. These included replay of
the 13 symbolic statements and rejection of all seven false loop edits.
The unit tests passed (38 syntax, 192 frontend and 120 Ukehi). All seven
acceptance packages passed in both library and executable form. The
compiler also refused the unused assumption with Lean hidden.

Lean and `leanchecker` replayed the seven modules above and the 186
generated theorems from a clean source extraction. Of 355 static audit modules,
352 matched both source and compiled hashes from the December 19 run.
The other three comprise the two new proofs and a documentation change
in `SourceAssumptions`. The [linked release counts](#symbolic-callers-and-the-01-assumption-audit-on-2026-12-18)
belong to the earlier compiler snapshot.

The first open families are the Rust parser and declaration pairing,
the selection of operands after divergence, assignment of Core sites
and preservation of the propositions printed in each entry. See the
[soundness boundary](native-proof-soundness.md#from-projected-01-syntax-to-the-ordered-ledger).
This maintainer check changes no release profile, review signature or
[ARM64 qualification](arm64-qualification-inventory.md).

### Maintainer audit of symbolic callers and legacy assumptions on 2026-12-19

Use the frozen compiler sources from the [linked run](#symbolic-callers-and-the-01-assumption-audit-on-2026-12-18),
the matching audit sources and the pinned Lean toolchain on Apple ARM64.
Keep one Cargo target directory for this checkout. The last three commands
exercise the source witnesses, lowering and embedded arithmetic checker
separately from the [driver](../formal/lean/audit/NativeProof/check.sh).

```sh
set -eu
work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/target"
MAKOTO_AUDIT_JOBS=3 bash formal/lean/audit/NativeProof/check.sh
cargo build --release --locked --offline -p kamotsu --bin kamotsu
cp "$CARGO_TARGET_DIR/release/kamotsu" "$work/kamotsu"
python3 -B formal/lean/audit/NativeProof/source_witness.py --kamotsu "$work/kamotsu"
python3 -B formal/lean/audit/NativeProof/dag_cases.py
python3 -B formal/lean/audit/NativeProof/core_witness.py
```

The driver passed in stages after a restart. The final command lists
account for 51 source checks, 18 case checks, seven ARM64 fixtures and
48 mutation and reader checks. Lean and `leanchecker` replayed all 353
static modules, including the separately built `SymbolicModels` module.
The runner now logs each completed command and each replayed module.

The 17 case commands outside the interrupted store test ran again.
The linked proof covered all 1,617 collection IDs and all 2,031 store
IDs, including all 206 string statements. The store continuation
matched regenerated Core, C, inventory and 630 original goal files to
the checkpoint before repeating the complete transfer stage. Its 47
modules checked 39,136 I/O operations and 8,302 line completions across
three layouts. The remaining controls rejected 16 store, eight text
and 18 collection changes, an omitted ID sharing another goal's digest
and overlapping proof selections.

The [symbolic fixture](../formal/lean/audit/NativeProof/symbolic_receipt.py)
passed both compiler regressions and built and verified a fresh S0 library
with no assumptions. Six goals used ordinary receipts and seven used the
symbolic selector. For all 13 sites Lean and `leanchecker` checked the
original statement, its conclusion against an independent claim, and
witnesses for every admissible input reaching that site. A contradictory
model premise still proved the implication but excluded the zero input.
The inventory audit rejected eight changes to item and model selection
and six changes to traversal or duplicate handling.

The [ledger fixture](../formal/lean/audit/NativeProof/source_assumption_cases.py)
matched each kind and source location, required distinct nonempty IDs,
and matched each K0203 diagnostic across audit, check and release. All
five altered ledgers and four altered diagnostic sets failed. The
[loop-cut fixture](../formal/lean/audit/NativeProof/loop_cut_cases.py)
verified the control and left each of seven false assertions open at
its own source site. The source check covered 41 rules in 64 Rust items
and rejected eight additional edits and all 41 flag changes. The
[axiom checks](../formal/lean/audit/NativeProof/Axioms.lean) now include
source admission and four loop frame and simulation theorems.

Two selector controls now supply both concrete and symbolic facts with
otherwise valid symbolic weights. Removing either concrete precedence
guard admits the corresponding control. The dispatcher checked 805
inputs and 87 replay mutations across 50 selectors. Lean reproduced
156 encodings. Both typed readers agreed on 817 controls and all 13
archived symbolic certificates.

The three separate witness audits passed. Both released arithmetic
examples rejected their stricter false edits. Five direct, contextual
and recursive cases replayed six matrices. Independent decoding matched
the 53,016 pinned Core bytes and four typed function bodies. Execution
agreed on 47 verdicts, mutable values and step counts. The audit checked
ten symbolic paths, rejected two serialized changes, distinguished four
well-typed program changes and refused a fifth callee.

The first open proof families are the mapping from parsed syntax to
modeled items, general path simulation and freshness for Rust calls,
and semantics preservation of Core normalization. These checks add
no review signatures or machine-code qualification. See the
[soundness audit](native-proof-soundness.md#pure-contract-models-under-profile-4)
and [ARM64 inventory](arm64-qualification-inventory.md).

### Symbolic callers and the 0.1 assumption audit on 2026-12-18

[Symbolic application](../kotowari/A3-native-linear.md#symbolic-callers)
extends the checked pure models to ordinary functions. The caller keeps
its entry arguments, and each returning path relates the result and all
mutable outputs together. The new `makoto-linear/4-symbolic-models/1`
selector checks the original claim with the regenerated facts. Ordinary
selectors must still work without those facts. A separate budget for
equal-input calls keeps a large first expansion from suppressing later
comparisons.

The [supplemental exports](../libraries/studies/host-callers/contracts/README.md#symbolic-callers)
add two calls and a joint result and write comparison for every imported
model. The 361 callers cover 182 distinct definitions. Of these, 173 have
parameters and nine have none. The reports include 361 new assertions
and 42 new precondition checks. All 403 replayed. Of the assertions,
311 used the symbolic selector and 50 followed from ordinary facts.

| Root | Unmodified linked goals | Changed goal digests | Additional callers | Symbolic assertions | Augmented replay |
| --- | ---: | ---: | ---: | ---: | ---: |
| `iroha` | 22,227/22,227 | 848 | 144 | 124 | 22,387/22,387 |
| `iroha_p2p` | 26,303/26,303 | 1,132 | 166 | 146 | 26,493/26,493 |
| `iroha_config` | 12,559/12,559 | 163 | 51 | 41 | 12,612/12,612 |
| Total including dependencies | 61,089/61,089 | 2,143 | 361 | 311 | 61,492/61,492 |

The unmodified roots kept every ordered ID, class and selector from the
[previous model run](#linked-contract-models-on-2026-12-18). Regenerating
caller premises changed 2,143 goal digests. All existing proofs succeeded
without the extra facts, including 555 concrete model applications.
The symbolic selector was exercised in the separate caller and release
fixtures. None of the original 344 gaps reopened. Both readers agreed on
817 controls and all 61,089 certificates. All 2,646 cases passed in each
of the interpreter and native modes. Independent verification accepted
all three unreviewed S0 releases with Lean and the evidence cache disabled,
before and after locked rebuilds that reproduced 61,098 files. No release
declared assumptions or axioms. The review subjects remain unsigned.

The three augmented exports also passed release and independent
verification with an empty ledger. Their clean locked rebuilds matched
all 61,501 files. Removing the caller rows from the augmented reports
recovered every original coverage row, including the digest and proof
method. The new selector therefore has linked release and verifier
coverage without modifying any shipped catalog source.

The first limits beyond these callers are general symbolic evaluation of
large and recursive bodies, an independent proof of the Core graph
erasure and a proof that the Rust executor satisfies the path simulation
and freshness hypotheses. Equal inputs imply equal outputs for the pinned
program. A separate specification is needed to prove compliance with an
external standard. See also the [ARM64 inventory](arm64-qualification-inventory.md).

The [compiler fixtures](../crates/kamotsu/tests/native_proofs.rs) cover
guarded returns, a helper with no postcondition, a guarded call, repeated
writes and a caller's own postconditions. The same 13 obligations reached
6/13 without a pin and 13/13 with it. Seven false edits reopened their
target obligations. Replacing a helper, changing the selector or preparation
flag, or zeroing a required witness failed. In the 17-exit control a claim
about a partial expansion stayed open and equal-input congruence still
worked. See the [conditional Lean argument](../formal/lean/audit/NativeProof/SymbolicModels.lean)
and [trusted steps](native-proof-soundness.md#pure-contract-models-under-profile-4).

The [0.1 audit](../formal/lean/audit/NativeProof/source_assumptions.py)
originally checked 29 rules across 92 Rust functions and rejected 11
unrecognized source changes. All 29 modeled rule changes failed the Lean check. The
frontend now rejects an unreachable index after a diverging base and
checks the constant array length even if the repeated element diverges.
Seven of the ten regression cases failed before the fix. All ten passed
afterward. The [executable audit](../formal/lean/audit/NativeProof/source_assumption_cases.py)
accounted for 25 source assumptions and one axiom, individually and
together. Check and release rejected all 27 variants. All 22 restricted
positions, 16 further executable programs and two clean controls had
the expected outcomes. This is a binding to selected source constructs.
A proof from the parsed AST to the modeled item list is still open.

The same frozen sources passed 189 frontend tests, 120 Ukehi tests,
15 direct lowering tests and all 38 native proof integration tests.
These include the seven acceptance fixtures and both signed Norito
regressions with 2,747 and 2,804 obligations. The current catalog pin
separately replayed 2,804/2,804 in coverage mode. Its unpatched SHA-2
example limitation is recorded [below](#current-norito-library-pin).

Use the [linked build prerequisites](../libraries/README.md#exporting-a-services-library)
and the two [historical signed Norito revisions](#source-proofs-for-the-signed-norito-revision).
Freeze the source before building and keep the compiler fixed through
each verification and locked rebuild. The optional maintainer audit uses
the Lean toolchain pinned under `formal/lean`.

```sh
set -eu
work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/target"
cargo build --release --locked --offline -p kamotsu -p makotoc
cp "$CARGO_TARGET_DIR/release/kamotsu" "$work/kamotsu"
bash formal/lean/audit/NativeProof/check.sh
# To repeat the assumption checks once the audit modules have been built
python3 -B formal/lean/audit/NativeProof/source_assumptions.py --mutations
python3 -B formal/lean/audit/NativeProof/source_assumption_cases.py --kamotsu "$work/kamotsu"
cargo test --release --locked --offline -p kamotsu --lib native_proof::lower::tests
cargo test --release --locked --offline -p kamotsu --test native_proofs -- --include-ignored
python3 -B -m unittest discover -s libraries/studies/host-callers/contracts
for name in iroha_config iroha iroha_p2p
do
    python3 -B scripts/check-services-libraries.py \
        --kamotsu "$work/kamotsu" --package "$name" --native
    python3 -B libraries/checkout.py --export-services "$name" "$work/$name"
    python3 -B libraries/studies/host-callers/contracts/symbolic.py \
        "$work/$name" "$name" --kamotsu "$work/kamotsu" \
        --report "$work/$name.symbolic.json" --release "$work/$name.symbolic"
done
```

### Linked contract models on 2026-12-18

The [three linked exports](../libraries/studies/host-callers/README.md#modular-contract-verification)
use [182 fixed pure models](../libraries/studies/host-callers/contracts/models.tsv).
The earlier 4,095 equations remain available as regression vectors. No
catalog declaration selects an input tuple. The client imports 144 models,
the peer 166 and configuration 51. Every shared function has one pin.
The canonical graphs regenerated from the three December 17 releases
matched all 182 new graphs byte for byte.

The [model contract](../kotowari/A3-native-linear.md#pure-contract-models)
commits to a function's result and mutable post-state on every admissible
input by fixing the whole pure executable definition. The new evidence
selector is `makoto-linear/4-contract-models/1`. A pure 0.1 dependency
can supply a model to a 0.2 root. A rules-1 proof root rejects the
declaration. Ordinary safety, termination, specification and loop proofs
still apply. The [soundness note](native-proof-soundness.md#pure-contract-models-under-profile-4)
describes the additional trusted translation. This first run covered
concrete calls in eligible tests. The [subsequent run](#symbolic-callers-and-the-01-assumption-audit-on-2026-12-18)
also exercises symbolic callers. An independent proof of graph erasure
remains open.
The [ARM64 qualification inventory](arm64-qualification-inventory.md)
separately describes machine-code coverage.

Use an immutable release build, Python 3.11 or later, the catalog Git
objects and a host with the TLS and static blst prerequisites described
in the [library guide](../libraries/README.md#exporting-a-services-library).
Run the following from the workspace root.

```sh
set -eu
work=$(mktemp -d)
cargo build --release --locked --offline -p kamotsu -p makotoc
cp target/release/kamotsu "$work/kamotsu"
for name in iroha_config iroha iroha_p2p
do
    python3 -B scripts/check-services-libraries.py \
        --kamotsu "$work/kamotsu" --package "$name" --native
done
python3 -B scripts/check-services-libraries.py \
    --kamotsu "$work/kamotsu" --standalone --native
cargo test --release --locked --offline -p kamotsu --test native_proofs -- --include-ignored
```

On Apple ARM64 the cold reports retain every previous ordered obligation
ID and class. Each of the 472 former finite proofs now uses a model.
An additional 83 assertions that used the base profile also use models.
Those 83 are the only goals whose digests changed relative to the earlier
strengthened catalog. The [receipt check](../libraries/studies/host-callers/contracts/receipt.py)
pins the ordered IDs of the model proofs and rejects finite selectors
and closed-test reductions.

| Root | Cold replay | Model proofs | New model applications at assertions | Tests | Examples |
| --- | ---: | ---: | ---: | ---: | ---: |
| `iroha` | 22,227/22,227 | 227 | 29 | 222 | 843 |
| `iroha_p2p` | 26,303/26,303 | 266 | 34 | 244 | 891 |
| `iroha_config` | 12,559/12,559 | 62 | 20 | 98 | 348 |
| Total including linked dependencies | 61,089/61,089 | 555 | 83 | 564 | 2,082 |

Compared with the original modular trial, all 197 formerly open IDs
passed at all 344 occurrences, including all 115 shared client and peer
IDs. The 564 test functions are byte-identical. No linked source proof
family remains open in this inventory. The model comparison uses the
actual proof profile of each assertion. The original source comparison
is separate from the independent verification of each new certificate.

Two complete linked runs used fresh exports and one frozen compiler.
All 2,646 cases passed in each execution mode. The coverage reports,
unsigned review subjects and 61,098 files including locks matched byte
for byte. Independent S0 verification accepted all three releases without
Lean or the proof cache. The Rust and Lean readers agreed on every
released certificate. All three ledgers had zero assumptions and zero
axioms. The review subjects remain unsigned.

The 22 standalone exports passed 18,637/18,637 obligations and 751
cases per mode. Across all 25 exports the totals were 79,726/79,726
obligations, 3,397 cases per mode and 79,801 files reproduced on locked
rebuild. These totals count dependencies once per export. The separate
configuration-base `source_vectors` driver replayed 6,687/6,687 goals.
The [historical vector exports](../libraries/studies/host-callers/contracts/README.md#historical-regression-vectors)
also passed declaration checks for the 4,095 equations during item runs
for `operator_profile::initial` and `blake3::push`.

The [client policy](../libraries/studies/host-callers/diagnostics/client-policy.toml)
and the two package policies charge bounded scratch memory to `alloc`.
The 0.1 rule still charges `io`. A scratch-only 0.2 release passed all
14 obligations with only `alloc` and reproduced every artifact. The
tempfile probe passed 160/160. The configuration controls removed the
`initial` model and reopened exactly four assertions. Editing only the
timeout reopened one. A changed backend literal failed generation with
`U0009`. Both transfer probes passed 1,524,084 dynamic checks apiece.

All 36 native proof regressions passed, including the seven acceptance
fixtures and the two signed Norito releases with 2,747 and 2,804 goals.
Separately, `git archive` at each Norito, SHA-2 and simdutf8 revision
from `libraries/sources.toml` gave 2,804/2,804 on the pinned library.
The [independent reader](../formal/lean/audit/NativeProof/evidence_read.py)
matched 724 controls. The decoder checked 712 inputs and 79 replay
mutations. The wire audit checked 550 controls and 133 encodings.
Identity checks rejected 215 mutations and independent Lean replay
accepted eight modules. The model-specific Lean routing proof assumes
the regenerated contract predicate. The arithmetic kernel is unchanged.

### Linked services catalog on 2026-12-17

The [services catalog](../libraries/README.md#exporting-a-services-library)
now includes the client, peer and configuration closures that passed the
[modular check](#linked-modular-contracts-on-2026-12-17). To reproduce
the export and the full unreviewed release sequence, use a single
frozen release compiler and the pinned library repositories.

```sh
work=$(mktemp -d)
cp target/release/kamotsu "$work/kamotsu"
for name in iroha_config iroha iroha_p2p
do
    python3 -B libraries/checkout.py --export-services "$name" "$work/$name"
    python3 -B scripts/check-services-libraries.py --kamotsu "$work/kamotsu" --package "$name"
done
```

The first command in the loop retains a clean source export. The second
creates its own temporary copy. It checks each release and its locked
rebuild with the same executable. Coverage and verification run with Lean
hidden and the witness cache disabled. The compiler commands between them
can reuse that root's own checked evidence. Use `--standalone` in place of
`--package NAME` to check the other 22 exports. Omit both to check all 25.

The [catalog pins](../libraries/sources.toml) include paths, file modes
and bytes across 38 client packages, 46 peer packages and 12 configuration
packages. The union contains 54 packages. Every shared package has one
digest. The [checkout tests](../libraries/test_checkout.py) reject a
changed closure before publishing the directory. All nine source trees
from the catalog, original and closed-test exports reproduced their
respective archives. All three versions of the study remain available.

The [ledger](../libraries/studies/host-callers/contracts/ledger_reference.py)
and [framing](../libraries/studies/host-callers/contracts/frame_reference.py)
references now reconstruct 195 equations on 23 functions. The full union
is byte-identical. Generators produce 3,720 equations and 375 are explicit
regression vectors. All are guarantees at the stated inputs. These changes
leave the compiler, proof profiles and verifier unchanged.

On Apple ARM64, adding `--native` to each of the three commands ran every
case in both modes. The network callers used the eight deterministic
bytes in `../getrandom/conformance/world.json`. The peer used a local
static blst build from version 0.3.17 via `MAKOTO_BLST_PREFIX`. No live
client or peer connection was part of this run.

| Root | Cold replay | Finite proofs | Tests | Examples | Native agreements |
| --- | ---: | ---: | ---: | ---: | ---: |
| `iroha` | 22,227/22,227 | 198 | 222 | 843 | 1,065/1,065 |
| `iroha_p2p` | 26,303/26,303 | 232 | 244 | 891 | 1,135/1,135 |
| `iroha_config` | 12,559/12,559 | 42 | 98 | 348 | 446/446 |

Every coverage report matched the previous strengthened run byte for byte,
including the ordered IDs, classes, goal digests and evidence profiles.
The finite counts include assertions that were already proved. The
[diagnostic](../libraries/studies/host-callers/diagnostics/check.py)
found paired examples for all 417, 439 and 171 public functions respectively.
The [configuration controls](../libraries/studies/host-callers/contracts/controls.py)
reopened exactly four assertions on deleting the initial settings equation
and one on changing the expected timeout. The wrong buffer was refused at
the declaration with `U0009`.

All three independent verifications accepted the initial and locked
releases. The client reproduced 22,230 files, the peer 26,306 and
configuration 12,562, including the locks. Every file also matched the
earlier linked archive. All assumption ledgers and per-goal axiom lists
were empty. With the client policy omitted, the verifier refused precisely
`net`, `rand` and `time` with `O0916`. The unsigned `review --write` subjects
matched the checked programs and the 86, 98 and 27 released interfaces.
These are candidates for [specification review](specification-review.md).

The 22 earlier exports passed interpreter, native, release, verification
and locked file comparisons in a separate batch. All 25 catalog entries
together verified 79,726 obligations, ran 3,397 cases in each mode and
reproduced 79,801 files including locks. These totals count shared
dependencies once per export. The runner also refused the altered source
and arithmetic evidence controls. This qualification used Apple ARM64.

**Remaining scope.** No open source proof families in the three closures.
The finite cases leave unlisted inputs to the general contracts. Under
[D-180](../kotowari/DECISIONS.md), host operations now use the specific
file, socket, clock and random effects. The current front end also charges
`io` for `scratch_bytes`, so these libraries still require that capability.
The checked native comparison is an S0 execution test. See the
[independent proof audit](native-proof-soundness.md) and the
[ARM64 inventory](arm64-qualification-inventory.md) for the trust boundary.

### Linked modular contracts on 2026-12-17

The [strengthened trial exports](../libraries/studies/host-callers/README.md#modular-contract-verification)
use `makoto-linear/4` and Ukehi rules 2. Reproduce the linked check from
the workspace root with the commands there, using `export.py --modular-contracts`
(the default), cold `proof-coverage`, `diagnostics/check.py --modular-contracts
--require-complete`, release, independent verification and a locked
rebuild. Use `export.py --original` for the earlier rules-2 baseline.
The [catalog export](#linked-services-catalog-on-2026-12-17) reproduces these sources.

| Root | General contracts only | Final linked replay | Final root replay | Prior gaps replayed | Of these, finite |
| --- | ---: | ---: | ---: | ---: | ---: |
| `iroha` | 22,101/22,227 | 22,227/22,227 | 973/973 | 144/144 | 127 |
| `iroha_p2p` | 26,144/26,303 | 26,303/26,303 | 1,116/1,116 | 168/168 | 160 |
| `iroha_config` | 12,527/12,559 | 12,559/12,559 | 879/879 | 32/32 | 32 |

**All 115 shared client and peer IDs passed in both applications.**
Across the three overlapping closures, all 344 occurrences of the 197
distinct previously open assertion IDs replayed. The 222, 244 and 98 test
functions stayed byte-identical to their respective originals. Their
3,947 ordered obligation IDs and classes are unchanged. New definitions
and stronger premises changed the goal digests. The helper refactoring
added 3,636 non-test IDs and retired 621. No previously open ID was
retired and no proof reopened.

General contracts for HTTP, Bech32, operator helpers and transfers
closed 18 client and nine peer gaps before adding finite cases.
The [finite declaration layer](../libraries/studies/host-callers/contracts/README.md)
adds 4,095 distinct equations on 182 functions, shared between exports.
The [finite selector](../kotowari/A3-native-linear.md#finite-function-contracts)
accounted for 319 of the 344 previously open occurrences, including two
already provable with the general changes alone. It also replayed 153
previously accepted assertions. The other 25 former gaps use the ordinary
portfolio. Counting each assertion ID once gives 180 using finite
contracts and 17 using ordinary proof methods. No `closed_test` receipt
participates in this run.

The three local S0 releases passed `kamotsu check`, verification without
search or cache, byte-identical locked builds and a second verification
on Apple ARM64. Each assumption ledger was empty. Every receipt agreed
with the cold source tree, ordered obligations, evidence and lock.
The client used the [explicit rehearsal policy](../libraries/studies/host-callers/diagnostics/client-policy.toml).
The default ceiling separately refused `net`, `rand` and `time` with
`O0916`. The [independent typed readers](../formal/lean/audit/NativeProof/evidence_read.py)
agreed on 667 controls and all 61,089 certificate encodings. This checks
the evidence format and binding. It leaves the semantic judgment to
the checker. The diagnostic covered all 417, 439 and 171 public functions and the
configuration suite ran 98 tests and 348 examples with 8,056,773 checks
held. Both transfer probes matched 71,535 cases each. The isolated
operator probe replayed 6,218 goals and matched 545 overlays.
Deleting the initial settings equation reopened four caller assertions.
A false lease timeout reopened one. A changed settings buffer was rejected
at the declaration with `U0009`.

All 34 native release regressions passed, including the seven acceptance
fixtures and both signed Norito revisions. The separately pinned
`libraries/norito` export replayed 2,804/2,804.

**First open families.** No source goals remain open in these three
trials. Generalizing the finite stream, curve, record and settings
equations to arbitrary inputs remains separate work. Their replay relies
on the [trusted interpreter and translation](native-proof-soundness.md#finite-contracts-under-profile-4).
The [ARM64 qualification inventory](arm64-qualification-inventory.md)
tracks machine-level evidence. These are unreviewed library rehearsals
and do not establish specification approval.

### Linked closed tests on 2026-12-17

All 115 assertion IDs formerly open in both the client and peer replayed
in each application under the explicitly selected `makoto-linear/5` profile.
They span 59 tests in 32 modules. The complete reductions recorded 143
true visits to these assertions per application. Two `assert false` sites
were never entered. The verifier checked normal return in both cases.
Configuration contains 19 of these IDs and replayed all 19.

| Root | Linked replay | Root replay | Prior modular proofs preserved | New reductions | Zero visits |
| --- | ---: | ---: | ---: | ---: | ---: |
| `iroha` | 21,051/21,051 | 973/973 | 20,907 | 144 | 7 |
| `iroha_p2p` | 24,957/24,957 | 1,116/1,116 | 24,789 | 168 | 2 |
| `iroha_config` | 12,066/12,066 | 389/389 | 12,034 | 32 | 0 |

Across the three exports, the 344 reductions cover 197 distinct
assertion IDs in 95 tests. The source comparison covered 2,704 files.
Only the three root profile declarations changed. Two independent compiler
builds reproduced the same ordered coverage rows. The comparison against
the [prior trial](#linked-arithmetic-and-blake2-on-2026-12-16) checked each
original ID, class, modular digest and previously accepted proof method.
No goal was retired or reopened. Rules 3 give 625 client, 693 peer and
341 configuration test assertions a new canonical statement. The new
[proof rule](../kotowari/A3-native-linear.md#6-closed-test-assertions)
proves either the modular implication or the assertion on every visit
during the exact closed test. A reduction establishes the latter for the
linked implementation only. The [rules-2 counts](#remaining-library-migrations)
remain the baseline for modular substitution.

Reproduce the [full linked run](../libraries/studies/host-callers/README.md#closed-test-verification)
in disposable exports. Run `kamotsu --package "$work/$name/$name" check`
for ordinary compiler admission. The cold coverage runs had no witness
cache. Ordinary checking and locked rebuilds replayed cached witnesses.
All three releases passed independent verification before and after the
locked rebuilds, without proof search or a witness cache. Each rebuild
reproduced the lock, library, Ofuda and every evidence file byte for byte.
All three assumption ledgers were empty. The client needs the
explicit local capability policy in the study. Without it the verifier
accepts all proofs and refuses three capabilities with `O0916`. These
unreviewed local library releases leave the published catalog and
specification approvals unchanged.

The strict check covers every linked source goal and both example
polarities at all 417, 439 and 171 public functions respectively.
Configuration also passed 98 tests, 348 examples and 8,013,433 dynamic
checks. A disposable change of the first expected byte of the 8,193-byte
BLAKE3 vector from 186 to 187 reopened `blake3::rust_prefixes#s44.assert.1`.
The release regression rejects changed steps, counts, mixed evidence,
profile substitutions and a changed callee with the same contract.

```sh
cargo test --release --locked --offline -p kamotsu --test native_proofs -- --include-ignored
cargo test --release --locked --offline -p kamotsu --test manifest_profile --test compat closed_test_
python3 -B formal/lean/audit/NativeProof/closed_test_receipt.py --controls --ofuda "$artifact.ofuda"
```

All 33 native release regressions passed on Apple ARM64, including the
seven acceptance fixtures and both signed Norito revisions. The separate
pinned library export replayed 2,804/2,804. The first open formal work
for this profile is relating strict interpreter evaluation and ghost
erasure to the specified Core transitions. The [soundness audit](native-proof-soundness.md)
and [machine inventory](arm64-qualification-inventory.md) track the separate
proof boundaries. The original trial left vector contents, byte preservation
and encodings open under rules 2. See the [strengthened contracts](#linked-modular-contracts-on-2026-12-17)
for the subsequent modular run.

### Wide division and paired timing checks on 2026-12-16

The [C backend](../crates/makoto-cgen/src/int128.rs) computes signed
and unsigned 128-bit quotients with word-sized divides. The
[arithmetic audit](../formal/lean/audit/WideDivision.lean) covers the
unsigned dispatch, both prefix lengths, casts, wrapped products and
corrections, signed magnitudes and truncating quotient and remainder.
`checkedSigned_correct` rejects exactly zero divisors and the minimum
signed integer divided by −1. Two clean builds passed Lean and leanchecker
with identical objects and 21 dependency reports. The only dependencies
reported were `propext`, `Classical.choice` and `Quot.sound`.

The [compiler audit](../formal/lean/audit/NativeProof/wide_division.py)
compares 16 complete emitted units in checked and release modes, rejects
50 altered units and checks 20 definitional equalities and six theorem
applications against the model. It checks the signed width directly and
rejects a colliding `mk_s128` alias. The first open proof is that executing
the C statements implements the Lean definitions. Statement correspondence
is checked structurally. The C compiler and linked instructions remain
outside this proof. No source proof rule or certificate profile changed.

Division remains variable-time. For packages that disallow integer
division and remainder, [Harae](../kotowari/05-toolchain.md#9-harae-and-misogi)
checks executable Core including linked helpers with `kamotsu --package
PATH lint --deny-division`. The rule also flags constant divisors. A
clean lint result cannot establish constant-time behavior.

The runtime tests cover 455 operand pairs, both signs and the two fault
conditions. The separate sanitizer run checked 5,652,480 pairs against C
division and remainder with explicit fault handling. Seven deliberately
incorrect implementations each disagreed on at least one boundary input.

On Apple M1 Ultra, two runs of the [unsigned helper benchmark](../crates/makoto-cgen/benchmarks/wide_division.py)
each favored Makoto on all seven paired medians for both clocks. Makoto
won 209/252 elapsed pairs and 237/252 thread CPU pairs against optimized
Rust. The mixed-input median paired CPU ratios (Rust/Makoto) were 1.291
and 1.265. Each timed sample performed 65,536 quotient/remainder pairs.
Heavy load affected wall time. These measurements cover the helpers at a
shared C ABI, without the rest of an application.

The [frozen NiuePay run](../crates/makoto-cgen/benchmarks/reconciliation/delta.md#matched-rust-rerun-on-16-december-2026)
passed 7/9 elapsed comparisons. Maintenance and full-width carries remain
open. Replays now reject reused timing blocks across workloads and Rust
controls. The 30 timing tests and 49 archived grouped comparisons passed.

Use Lean 4.30.0 and a checkout containing the benchmark's baseline commit.

```sh
cargo test --locked --offline -p makoto-cgen --lib -- wide_ int128::tests
cargo test --locked --offline -p harae --lib
cargo test --locked --offline -p kamotsu --bin kamotsu -- deny_division
python3.12 -OB formal/lean/audit/NativeProof/wide_division.py --mutations
bench=crates/makoto-cgen/benchmarks
python3.12 -OB "$bench/wide_division.py" --check
python3.12 -OB "$bench/wide_division.py" > division.json
python3.12 -OB "$bench/wide_division.py" --report division.json
for suite in paired_stats projection_stats seed_timing; do
  python3.12 -OB "$bench/reconciliation/${suite}_test.py"
done
(
  cd formal/lean
  export LEAN_PATH="$PWD"
  lean -DwarningAsError=true -DautoImplicit=false -o audit/WideDivision.olean audit/WideDivision.lean
  leanchecker audit.WideDivision
)
```

### ARM64 instruction bodies on 2026-12-20

The [body replay](../formal/native/reconciliation/decode-bodies.md)
extends the fixed retail trajectory below. Set `bundle` to the unpacked
correspondence evidence directory and use the pinned Lean 4.30.0 binaries.

```sh
d=formal/native/reconciliation
python3.12 -OB "$d/decode_bodies.py" --bundle "$bundle/trajectory.json" \
  --bodies "$bundle/bodies.json" --effects "$bundle/effects.json" \
  --lean-bin "$LEAN_BIN" --jobs 3
LEAN_BIN="$LEAN_BIN" MAKOTO_TEST_CORRESPONDENCE="$bundle" \
  python3.12 -OB "$d/decode_tests.py" -v
```

A staged clean run checked 809 Lean modules and 4,726 assumption
reports. Each module was compiled and replayed with `leanchecker`.
The final source closure and all report hashes matched. Both groups
of eight tests passed. A fresh observation reproduced all three files
`bodies.json`, `effects.json` and `arm64/observations.json` byte for byte.

Both projected decoders reach the same live invocation at all 971 sites.
The normal execution audit covers 62 decoder pairs, 35 execution pairs,
808 distinct requests and 1,455 paths. It rejects 22 body edits and
39 changes to the storage types in `ConditionHolds`. Lean
checks 15 families of differing argument computations, all 256 flag-test
inputs, six altered flag programs and the [adder](../formal/native/reconciliation/carry-body.md).
It recovers the next PC and link writes at every covered branch and
matches read and write byte counts at each of the 20,069,979 steps.
The [register proof and C probe](../formal/native/reconciliation/register-body.md)
cover five helper pairs and 704 combinations of register, width and part.
The [scratch audit](../formal/native/reconciliation/body-scratch.md)
checks 1,683 named cells, 2,397 in-place updates and 11 altered histories.

[Prefix.arbitrary](../formal/native/reconciliation/ConditionPrefix.lean)
allows arbitrary flat initial states and budgets through the first
unsupported fetch or unsuccessful modeled instruction. The
[successor census](../formal/native/reconciliation/ConditionCensus.lean)
finds 71 possible exits to 15 additional addresses and five
register-dependent returns. The [execution proof](../formal/native/reconciliation/ConditionCoverage.lean)
relates each step to its event tree and proves that an outside PC after
a nonempty prefix is among the 15 addresses or came from the link
register on a return. The next proofs must close that boundary,
relate the readers and helper calls to the full Sail and C semantics,
and establish exact memory addresses, values and all hidden effects.
Physical storage, faults and the uninstrumented observer remain open.

### ARM64 retail trajectory on 2026-12-20

[Reproduction and source identities](../formal/native/reconciliation/retail-trajectory.md)
describe the self-contained Lean 4.30.0 run. Set `bundle` to the
unpacked evidence directory.

```sh
d=formal/native/reconciliation
python3.12 -OB "$d/trajectory.py" --bundle "$bundle/trajectory.json" \
  --lean-bin "$LEAN_BIN" --jobs 3 --handlers
LEAN_BIN="$LEAN_BIN" MAKOTO_TEST_TRAJECTORY="$bundle/trajectory.json" \
  python3.12 -OB "$d/trajectory_tests.py"
```

Lean and leanchecker replayed 754 modules with 4,580 dependency reports.
A fresh export from the guarded run reproduced all 141,285,442 source
bytes. The eight archive and refusal tests include changed code, data,
claims and a rejected false reflexivity proof. The fixed input has
one million rows across 16 vector calls. The 20,068,507 vector steps
and 1,472 caller steps give the full 20,069,979-step run. The kernel
now derives the branches, all row predicates, seven totals, return PC
and 96 published bytes from the loaded state. It does not need a native
trajectory verdict, a row-validity premise or a checkpoint hypothesis.

[Flat.everyStep and Flat.retail](../formal/native/reconciliation/TrajectoryLoaded.lean)
also use one writable memory for code, inputs, stack and result.
The flat step has no PC-dependent access restrictions or publication
schedule. The proof confines stores at every step to the stack and,
in the last 34 instructions, the publication buffer. Each decoder
choice and every surrounding memory give the same reached effects.

The [direct handler proof](../formal/native/reconciliation/retail-trajectory.md#direct-handlers-for-every-reached-site)
adds 12 modules and 60 dependency reports. A clean run with ten workers
rebuilt all 766 modules and matched all 4,640 reports. Exactly one projected
handler group applies at each of the 971 sites. These comprise 116
branches, 181 integer additions and subtractions, 185 other scalar
operations, 166 SIMD instructions and 323 load/store instructions.
Both decoder projections use positional operands directly. The proof
also confines every data load, byte by byte, to a source column,
pointer, header or the stack. The shared effect bodies are manual
specializations.
Proving the extraction and execution of
the full Sail and C handlers, all hidden effects and the wire observer
remains open. The boot state is pinned. The loader, external calls,
failures, interrupts and other inputs require further proofs.

### ARM64 entry lifetimes on 2026-12-20

Use the [entry and sampler commands](../formal/native/reconciliation/heap-prefix.md#reproduction)
after preparing the step build and the boot request. To replay archived
captures, use new output directories and pass only the run, output
and Lean binary paths.

```sh
d=formal/native/reconciliation
"$py" -OB "$d/sail_heap_prefix.py" --run "$bundle/heap/live" \
  --output "$work/entry-proof" --lean-bin "$LEAN_BIN"
"$py" -OB "$d/sail_heap_bank.py" --run "$bundle/heap/bank" \
  --output "$work/bank-proof" --lean-bin "$LEAN_BIN"
```

The separate 96-step run covered 442,036 events, 12,483 lifetime
records, 113 resizes, 28 borrowed stack headers and 1,888 persistent
register reservations. The 13 modules produced 116 dependency reports.
After revising proof composition, the audit retained 11 byte-identical
checked modules, replayed the other two and rechecked all source hashes
and logs. The sampler audit checked 10 modules and 99 dependency reports.
All 3,072 observed vector samples took the zero-used-limb path. The
reader rejected 1,568 single-bit changes to the two executable slices.
All 12 controls passed. The remaining 20,069,883 instructions still
need transient coverage. The C hooks, monitor identities, acquisition,
other GMP routines and allocator internals remain trusted.

### ARM64 decoder and path checks on 2026-12-20

Use the [grouped environment](../formal/native/reconciliation/grouped-arm64.md#reproduction)
and the same pinned snapshot and source pair as the [guarded replay](#guarded-arm64-retail-replay-on-2026-12-20).
The [reader tests](../formal/native/reconciliation/sail_correspondence_tests.py)
require the two environment variables below.

```sh
d=formal/native/reconciliation
e=target/services-02
guarded="$e/niuepay-machine/retail-steps"
"$py" -OB "$d/step_replay.py" --evidence "$e" --snapshot "$work/armv9.c.gz" \
  --sail-source "$sail" --archive "$guarded/run" --lean-bin "$LEAN_BIN" \
  --jobs 5 --correspondence --output "$work/branch-check"
MAKOTO_TEST_SAIL_SOURCE="$sail" MAKOTO_TEST_SAIL_SNAPSHOT="$work/armv9.c.gz" \
  "$py" -OB "$d/sail_correspondence_tests.py"
MAKOTO_TEST_STEP_RUNNER="$work/branch-check/retail/lean/check-steps" \
  MAKOTO_TEST_STEP_RUN="$guarded/run" "$py" -OB "$d/step_replay_tests.py"
```

The [extended qualification](../formal/native/reconciliation/grouped-arm64.md#decoder-arguments-branch-paths-and-the-observer)
adds 129 theorem reports across 31 modules checked by Lean 4.30.0 and
leanchecker. The readers passed eight tests and the step harness passed
twelve. The independent baseline reproduced the previous archive report
byte for byte. The combined run covers 123 modules and 802 theorem
reports including the seed qualification. The six ordinary A64 groups
contain 1,036 projected handlers with
5,761 positional fields. All 971 retail sites select ordinary clauses.
Seventeen have overlapping masks. At 116 branch sites the projected
normal effects agree for arbitrary register files and memory. The kernel
verified 183,729 branch occurrences, legal control transfers and balanced
returns along the 20,069,979-step path, without expanding its repeated
pieces into a native run.

For all 17 even pieces the [caller proof](../formal/native/reconciliation/SailEntry.lean)
computes the data-dependent trajectory in the kernel. It matched
1,472 instructions, 107,714 packet bytes, 826 register changes,
2,488 data bytes read and 2,992 written. Each ending PC, all 97 slots,
4,096 stack bytes and 96 publication bytes agreed with the recording.
The first 96 steps use the boot request. Each later piece assumes
the previous vector-processing piece's recorded exit. The final
34 instructions include all 96 published bytes and the return to the
sentinel. Each piece has a theorem removing the observations and PC
list from its computation. The 37 controls include missing and altered
records, a zero capture pointer or header and an early publication.
The [reader](../formal/native/reconciliation/sail_entry.py) supplying the
literals remains trusted.

[SailReplay](../formal/native/reconciliation/SailReplay.lean) preserves
the trace and 96 output bytes under branch replacement given a configured
bank, successful replay and the [reference record](../formal/native/reconciliation/RetailEnd.lean)
with the opening, complete PC schedule and 33 checkpoints.
[SailObserver](../formal/native/reconciliation/SailObserver.lean)
recovers the ordered callbacks and 97 register slots under the stated
sampling and serialization premises. This packet-by-packet comparison
uses native replay. The [full execution](#arm64-retail-trajectory-on-2026-12-20)
independently computes the trajectory in the kernel. Proving the readers,
C execution, remaining handlers, hidden effects and complete
instrumentation remains open.

### ARM64 transient storage on 2026-12-20

[Capture commands and assumptions](../formal/native/reconciliation/grouped-arm64.md#allocation-lifetimes-within-one-instruction)
for the two separate first-instruction runs are in the grouped study.
Recheck retained inputs as data with fresh proof directories.

```sh
d=formal/native/reconciliation
a=target/services-02/niuepay-machine/retail-correspondence
"$py" -OB "$d/sail_heap_transient.py" --run "$a/transient" \
  --output "$work/transient-proof" --lean-bin "$LEAN_BIN"
MAKOTO_TEST_TRANSIENT_RUN="$a/transient" MAKOTO_TEST_TRANSIENT_LEAN="$work/transient-proof/lean" \
  MAKOTO_TEST_LEAN_BIN="$LEAN_BIN" "$py" -OB "$d/sail_heap_transient_tests.py"
"$py" -OB "$d/sail_heap_gmp.py" --run "$a/gmp-resize" \
  --output "$work/gmp-proof" --lean-bin "$LEAN_BIN" --mutations
```

The two transient captures reproduced the same 3,890-event schedule.
The reader compared 73,016 live blocks before and 73,647 after the SUB.
The projection includes 928 touched IDs, 689 fresh allocations, 58 frees,
63 resizes (62 in place), 185 vector checks, 22 initializations and
2,810 header checks including 156 zero-capacity cases. There were 120
lifetimes absent from both boundary snapshots. Lean and leanchecker
accepted 117 reports across 15 modules including the earlier 12 modules.
All five transient tests passed. [The GMP audit](../formal/native/reconciliation/HeapGmp.lean)
added four reports from two modules for the reached 22 of 36 helper words.
The reader rejected 12 metadata changes and all 1,152 helper bit flips.
The body digest is an input check. The model interprets four reads, a
normally returning allocation callback and two header stores for the
resize from eight to sixteen bytes.

First open families include C provenance through allocation and address
reuse, proof of the instrumentation, the allocator implementation, the
GMP caller, stack and other helpers, failure paths and later instructions.
The monitored identifiers are external to raw C pointers.

### Standalone kernel replay on 2026-12-20

The [kernel replay tool](../formal/native/reconciliation/retail_kernel.py)
checks the generated and handwritten Lean sources without a Sail binary,
native step runner, solver, recorded instruction stream or archived
`.olean` files. It uses Python 3.12 and the pinned Lean 4.30.0 tools.
Use the three fresh output directories from the caller and heap commands
above for the export. When the source bundle is available, only the
second invocation is needed.

```sh
d=formal/native/reconciliation
python3.12 -B "$d/retail_kernel.py" --lean-bin "$LEAN_BIN" --jobs 3 \
  --retail "$work/branch-check/retail/lean" --transient "$work/transient-proof/lean" \
  --gmp "$work/gmp-proof/lean" --bundle "$work/retail-kernel.json"
python3.12 -B "$d/retail_kernel.py" --lean-bin "$LEAN_BIN" --jobs 3 \
  --bundle "$work/retail-kernel.json"
MAKOTO_TEST_RETAIL_KERNEL="$work/retail-kernel.json" python3.12 -B "$d/retail_kernel_tests.py"
```

The tool checks the entire source bundle against SHA-256
`fd3f1dc1c66d1b9e78b9d2f092abcb8e0c69861298815e92f0203690be9f8fe2`
before parsing or compiling it. The three reader tests reject malformed
files and six changes to the pinned sources, including substitution of
two similarly named modules from another capture. The three independent
directories cover 123, 15 and two
modules respectively. Their 802, 117 and four dependency reports include
overlap. Two captures have distinct data for the same module names.
The replay checks the transitive dependencies against a second pin after
Lean and leanchecker finish. It preserves all original hypotheses.
Evidence extraction and the open proof families in the two audits above
remain separate.

### Guarded ARM64 retail replay on 2026-12-20

Use the [grouped environment](../formal/native/reconciliation/grouped-arm64.md#reproduction).
The [guarded replay instructions](../formal/native/reconciliation/grouped-arm64.md#guarded-instruction-replay)
include the live build, heap transition probe and mutation tests. For
the locally retained capture use a fresh output directory.

```sh
d=formal/native/reconciliation
e=target/services-02
guarded="$e/niuepay-machine/retail-steps"
"$py" -OB "$d/step_replay.py" --evidence "$e" --snapshot "$work/armv9.c.gz" \
  --sail-source "$sail" --archive "$guarded/run" --lean-bin "$LEAN_BIN" \
  --jobs 5 --output "$work/rechecked"
cmp "$guarded/report.json" "$work/rechecked/report.json"
"$py" -OB "$d/sail_heap_epoch.py" --output "$guarded/epoch" --mutations
"$py" -OB "$d/heap_certificate.py" --heap "$guarded/epoch/heap.bin" \
  --samples 2 --epoch --lean-bin "$LEAN_BIN" --output "$work/epoch-proof"
```

The guarded model ran 20,069,979 instructions without resetting the
machine. The original 102 files matched the earlier continuous capture.
The added 1,303,714,456-byte instruction file has SHA-256
`365bb50d3349777e42fa3f2c55e4c2510e9e90604680e1ef13b5c2563db6fd27`.
Comparing individual steps caught a condition-flag error at instruction
1,315,349 in the new independent decoder. It had survived comparison of
all 34 checkpoints. [RetailImmediates](../formal/native/reconciliation/RetailImmediates.lean)
checks all six affected caller words and the flag-setting test.

The corrected interpreter matched all 20,069,979 steps, 18,993,364
changed register slots, 50,923,864 data reads, 418,392 writes and
217,952,040 descriptor observations counted in bytes. All 96 result
bytes agreed. The fresh seed qualification reproduced 387 theorem
reports across 57 modules and 1,954 kernel reductions. The step and heap
qualification added 286 reports across 35 modules. Lean and leanchecker
accepted all 92 modules. Twenty damaged instruction records failed at
the selected step.

[RetailEnd](../formal/native/reconciliation/RetailEnd.lean) connects
the executable replay to the output bytes and [modeled event trace](../formal/native/reconciliation/OperationalTrace.lean).
The [indirect storage proof](../formal/native/reconciliation/OperationalHeap.lean)
checks accesses against the active allocation table.
The monitor sampled 1,391 roots at 20,069,980 boundaries. The two layouts
contained 68 vectors, 364 GMP headers and 64 then 65 limb arrays.
It executed 6,014,708,509 vector checks and 83,309,045,052 header checks.
The isolated [first-step proof](../formal/native/reconciliation/HeapWatch.lean)
replayed 76 events across an in-place resize. The old allocation identity
cannot authorize a new access. The 12 modules produced 93 theorem reports.
All 645 isolated mutations, 44 heap-record changes and 13 live storage
corruptions were rejected.

Both [fresh timing studies](../crates/makoto-cgen/benchmarks/reconciliation/blocked.md#guarded-replay-follow-up-on-2026-12-20)
passed 36/36 at 120 pairs per block. Median order-balanced ratios were
1.921× elapsed and 1.920× CPU across the 72 blocks. The opt-in path won
8,632 of 8,640 elapsed pairs. This compares two implementations of
reconciliation on prepared columns on one Apple M1 Ultra.

The first open families are a checked translation from the pinned Sail
implementation to the guarded interpreter, authentication of observations
and proof of host pointer provenance through transient allocations and
GMP internals. Seed, boot and wire identity extraction and the native Lean
compiler remain trusted. The kernel checks the conditional replay theorem.
It does not reduce the entire execution. See the [ARM64 inventory](arm64-qualification-inventory.md#niuepay-reconciliation-benchmark)
and [source proof audit](native-proof-soundness.md). The release gate is
unchanged.

### Uninterrupted ARM64 retail execution on 2026-12-19

Use the [grouped environment](../formal/native/reconciliation/grouped-arm64.md#reproduction)
with the pinned Armv9.4-A snapshot, decoder sources, Sail 0.17.1 runtime,
GMP and Lean 4.30.0. The [uninterrupted run](../formal/native/reconciliation/grouped-arm64.md#uninterrupted-retail-execution)
describes the boot image, direct-reference checks, negative controls
and the limits of archive replay. Use a fresh output directory per command.

```sh
d=formal/native/reconciliation
e=target/services-02
whole="$e/niuepay-machine/continuous"
"$py" -OB "$d/vector_continuous.py" --evidence "$e" --lean-bin "$LEAN_BIN" \
  --snapshot "$work/armv9.c.gz" --sail-source "$sail" --runtime "$work/runtime/lib" \
  --gmp "$(brew --prefix gmp)" --output "$work/continuous"
cmp "$whole/checked.json" "$work/continuous/checked.json"
"$py" -OB "$d/retail_seed_audit.py" --evidence "$e" --lean-bin "$LEAN_BIN" \
  --snapshot "$work/armv9.c.gz" --sail-source "$sail" --archive "$work/continuous/run" \
  --jobs 5 --output "$work/certified"
cmp "$work/continuous/checked.json" "$work/certified/checked.json"
cmp "$whole/certified/report.json" "$work/certified/report.json"
"$py" -OB "$d/vector_replicas.py" --evidence "$e" --output "$work/replicas"
```

One Sail process ran all 20,069,979 instructions from the seeded entry
to the return address. No state was supplied after boot. All 34 visible
checkpoints matched Unicorn. All 33 files of PC offsets, their memory
observations and the boundary packets matched the earlier segmented run.
The 16 calls covered 3,891 groups and 3,904 scalar rows. The 44 monitored
fields had zero deviations across 20,069,980 samples. The PC stream SHA-256
is `e45c62c5aa623a6dc734502082919ff19d0f523e3aa8950922a346ef53d03288`.

[SeededRetail](../formal/native/reconciliation/SeededRetail.lean)
derives the validity and ledger premises for one million receipts
and all 17 prefixes from the seed in 1,954 kernel reductions.
[RetailExecution](../formal/native/reconciliation/RetailExecution.lean)
uses the reference trajectory, loaded bytes, complete observation and
write records. It relates the reached calls and 96 output bytes to the
source. The [monitor proof](../formal/native/reconciliation/RetailMonitor.lean)
checks the boot layout and counter arithmetic. The [fetch proof](../formal/native/reconciliation/RetailFetch.lean)
ties the PC stream to 971 sites and five code pages.

Lean 4.30.0 and `leanchecker` passed 387 dependency reports in 57
modules. This includes the 273 reports in the independent 28-module
machine replay. Both replays produced the same `checked.json` and
`support.json`. The combined report SHA-256 is
`40d0c9dd3f3aeddfa48f47eee684fd622150f6ecf70fb2981977f048cddb1402`.
The SHA-256 of the 200-file `SHA256SUMS` under `$whole` is
`4c74dda2caf47db7d5de8e3da91f6632a91aaddc9e9acac8f52cd4680f03e283`.
The 96 regression tests include six edits to the actual recording,
changed source inputs and false seed claims. The two model links each
rejected five storage or relocation changes. All 79,832 scalar and
grouped differential cases agreed under the address and undefined
behavior sanitizers.

The [decoder check](../formal/native/reconciliation/HiddenDispatch.lean)
rules out 2,747 A64 clauses and three other encoding calls for these
fetches. The [graph proof](../formal/native/reconciliation/HiddenClosure.lean)
covers 99,659 edges and 19,392 register references. On that projection
the same visible entry with arbitrary changes confined to 861 of 1,391
register objects gives the same visible outcomes. The unfiltered graph
allows 38. [Both linked models](../formal/native/reconciliation/vector_storage.py)
had separate named register objects and every direct register and
generated call edge was covered. An actual debug halt outside the
selected profile stopped the first instruction despite identical visible
entry registers. Arbitrary hidden controls cannot be ignored.

Two new [grouped studies](../crates/makoto-cgen/benchmarks/reconciliation/blocked.md)
and two retained studies passed 36/36 each on the Apple M1 Ultra,
including both execution orders on both clocks. Across 17,280 pairs,
Makoto won 13,290 elapsed comparisons against the optimized safe Rust
column reference. Median order-balanced block ratios were 1.957× elapsed
and 1.880× CPU. Intervals cleared parity for 70/144 elapsed and 144/144
CPU blocks. The result applies to this opt-in handwritten NEON specialization.

The first open families are faithful step semantics and complete
attribution of effects on the reference path, including indirect memory
and dynamic storage. The bridge from actual loaded bytes, observations
and generated C to the Lean machine remains trusted. General equivalence
across revisions, live loading and external calls, concurrency, faults and
timing leakage remain open. See the [ARM64 inventory](arm64-qualification-inventory.md#niuepay-reconciliation-benchmark)
and [source soundness audit](native-proof-soundness.md). No native
certificate rules or release gate changed.

### Segmented ARM64 retail execution on 2026-12-18

Use the [grouped environment](../formal/native/reconciliation/grouped-arm64.md#reproduction)
with the pinned C snapshot, Sail 0.17.1 runtime and Lean 4.30.0.
The [replay instructions](../formal/native/reconciliation/grouped-arm64.md#segmented-retail-run)
distinguish a new model run from consistency checks on archived responses.
The retained files are under `target/services-02/niuepay-machine/segmented`.

```sh
d=formal/native/reconciliation
e=target/services-02
saved="$e/niuepay-machine/segmented"
"$py" -OB "$d/vector_segmented.py" --evidence "$e" --lean-bin "$LEAN_BIN" \
  --snapshot "$work/armv9.c.gz" --runtime "$work/runtime/lib" \
  --gmp "$(brew --prefix gmp)" --jobs 16 --output "$work/segmented"
"$py" -OB "$d/vector_segmented.py" --evidence "$e" --lean-bin "$LEAN_BIN" \
  --archive "$saved/segments" --output "$work/from-archive"
cmp "$saved/checked.json" "$work/from-archive/checked.json"
MAKOTO_SAIL_SEGMENTS="$saved/segments" "$py" -OB "$d/vector_segmented_tests.py"
"$py" -OB "$d/vector_schedule_tests.py"
"$py" -OB "$d/vector_studies.py" --evidence "$e" --output "$work/strict-timing"
```

All 20,069,979 successful-path instructions ran in Sail across 33
separately initialized segments. This includes 20,068,507 steps in the
16 batch calls and 1,472 in the caller. All 34 checkpoints agreed with
one continuous Unicorn execution on 66 visible registers, the 4 KiB
stack and the 96-byte result. The independently predicted instruction
stream, load and store volumes, page-table read count and input byte sets
matched. The model read 49,987,728 of 50,000,000 column bytes. The scalar
suffixes skipped both assessment fields on 767 maintenance rows.

[BlockedChain](../formal/native/reconciliation/BlockedChain.lean) proves
the million-row result or first refusal on arbitrary typed inputs.
[BlockedColumns](../formal/native/reconciliation/BlockedColumns.lean)
derives the same report from initialized columns and descriptor snapshots.
[RetailPrefixes](../formal/native/reconciliation/RetailPrefixes.lean)
ties the measured entry bytes, 17 sums, every reached call and returned
ledger to the checked result under the segment execution premises.
Lean and `leanchecker` passed 206 dependency reports in 21 modules.
All 22 changes to a recorded batch and six changes to its projection
or prefix sums failed. The grouped timing check now requires both orders
on both clocks as well as the original joint score. The retained
120-pair studies each passed 36/36 again, using the original clocks.

Separate runs still require [local simulation](../formal/native/reconciliation/SegmentReplay.lean)
for hidden Sail state and omitted column backing. The
[uninterrupted qualification](#uninterrupted-arm64-retail-execution-on-2026-12-19)
above avoids that premise for this input and checks the seeded rows
and sums in Lean. Open work includes runtime-to-Lean correspondence,
agreement between the two architecture revisions, a general loaded-code
theorem, loader and external calls, concurrency, faults and timing leakage.
See the [qualification inventory](arm64-qualification-inventory.md#niuepay-reconciliation-benchmark)
and [source proof audit](native-proof-soundness.md). No receipt rules
or release stage changed.

### Grouped ARM64 reconciliation and assertion handoff on 2026-12-18

Use the [grouped qualification environment](../formal/native/reconciliation/grouped-arm64.md#reproduction).
The two Sail sources must be siblings. Reproduce the instruction, clock
and sanitizer checks from a new output directory with these commands.

```sh
d=formal/native/reconciliation
e=target/services-02
b=crates/makoto-cgen/benchmarks/reconciliation
work=$(mktemp -d)
"$py" -OB "$d/vector_verify.py" --evidence "$e" --output "$work/linked" \
  --lean-bin "$LEAN_BIN" --sail "$sail" --proofs "$e/niuepay-machine/vector/proofs"
"$py" -OB "$d/vector_relink.py" --evidence "$e"
"$py" -OB "$d/vector_studies.py" --evidence "$e" --output "$work/timing"
"$py" -OB "$b/blocked.py" --evidence "$e" --sanitize
```

The original native receipt covers 1,756 obligations on the collected-first
source. The [opt-in backend](../crates/makoto-cgen/benchmarks/reconciliation/blocked.md)
changes the generated C. Keep the two machine inventories separate.
The [source bridge](../formal/native/reconciliation/BlockedSource.lean)
reuses 147 checked Core sites and derives the accepted prefix, status and
all twelve ledger words from the reference loop. Thirteen Lean modules
passed 119 dependency checks. Two fresh links each matched all 16
sections of both corresponding timed builds. The combined address
and undefined-behavior sanitizer run matched 79,832 scalar cases.

The [timing study](../crates/makoto-cgen/benchmarks/reconciliation/blocked.md)
passed 36/36 twice on the Apple M1 Ultra. In all 72 blocks of 120
pairs, the geometric means of the position estimates exceeded one on
both clocks in each order. The grouped code won 6,503 of 8,640 elapsed pairs
against the optimized safe Rust column loop. Median order-balanced
speedups were 2.012× elapsed and 1.878× CPU. The per-block 95%
intervals excluded parity in 30/72 elapsed and 72/72 CPU comparisons.

The chain covers 2,428 distinct words, 14,471 p-code operations, 2,710
local paths and 79 RUP certificates. The slice driver has its own 62
certificates for 1,949 batch and fallback words. Of 1,527 scalar words,
472 are unreachable by twelve length proofs. The access and arithmetic
replays cover all 1,055 others. Each driver passed 246 complete batch
trials and 31,184 single steps. A relocated million-row retail run
returned the expected tuple. Refusal runs executed both counter exits.
The high-word cases observed 35 ledgers through the real nested calls.
The [helper proof](../formal/native/reconciliation/BlockedHelpers.lean)
decodes 21 projected words shared by all four measured links. It
checks each scalar EXT against the byte order and the shift formula.
Changing the BSL destination or EXT offset stopped the Lean proof.
See the [ARM64 inventory](arm64-qualification-inventory.md#niuepay-reconciliation-benchmark).

Use the [snapshot and runtime setup](../formal/native/reconciliation/grouped-arm64.md#reproduction)
to run the independent Sail machine. Set `snapshot` to the compressed
C snapshot and `runtime` to the Sail 0.17.1 `lib` directory.

```sh
"$py" -OB "$d/vector_sail.py" --evidence "$e" --snapshot "$snapshot" \
  --runtime "$runtime" --gmp "$(brew --prefix gmp)" --extended-steps --retail
```

All 70,032 individual Sail steps matched. Both branch destinations
were reached at 141/141 sites per driver and 45/45 additional caller
sites. The snapshot ran 24 whole calls in 71,466 steps covering all
eight status values. Two refusals from the relocated thunk took 12,236
steps through the atomic increment, including wraparound. They stopped
at the two outbound calls. The decoder pin has the same A64 instruction
bodies as the earlier snapshot source. Other files differ.
The [retail caller](../formal/native/reconciliation/grouped-arm64.md#successful-retail-caller)
ran 1,472 steps in Sail alongside Unicorn. The 16 batch entries and
final return agreed on all 66 visible registers and the caller stack.
Unicorn supplied the linked batch execution and returned state.

On the earlier 989-word link, rerun the relocation commands below.
[HandlerClosed](../formal/native/reconciliation/HandlerClosed.lean)
now supplies the counter's register premises from three closure words
and 91 private handler words under the frame-pointer and memory
contract. Eight modules passed 33 dependency reports. The same 48
certificates replayed and 34 controls rejected. The archived extension
is in `niuepay-machine/collected/handoff`. This supersedes the private
register gap recorded in the earlier milestone.

The [segmented run](#segmented-arm64-retail-execution-on-2026-12-18)
above now includes the successful batch bodies in Sail. Open families
include agreement of the complete model revisions, a single machine theorem joining the
typed-row and instruction proofs, the dynamic loader and
external callees, concurrent memory, resource faults and side channels.
Three grouped instructions require an explicit upper-register rule
beyond the pinned SLEIGH translation. The [source soundness
audit](native-proof-soundness.md) and S0 limitations continue to apply.

### ARM64 relocation and shared counter on 2026-12-18

The [same-binary retest](../crates/makoto-cgen/benchmarks/reconciliation/order.md#retesting-the-same-binaries)
passed 26/36 pooled, 19/36 order-balanced, 18/36 jointly and 29/36
on order-balanced CPU time. The four 120-pair studies together pass
123/144 jointly. The 600-pair study stays separate. Reproduce the
cross-study result with the following command. Exit 2 reports an
observed miss and preserves the failed block names.

```sh
python3.12 -OB formal/native/reconciliation/consistency.py --evidence target/services-02
```

Use the [external replay environment](../formal/native/reconciliation/README.md#reproduce-the-independent-checks).
The combined command in the next milestone now includes the relocation
and counter proofs when supplied the pinned Sail file. To check just
the linked extension against the retained certificates, run

```sh
e=target/services-02
d=formal/native/reconciliation
a="$e/niuepay-machine/collected"
image="$e/niuepay-collected/chain/measure"
sail="$a/architecture/instrs64.sail"
work=$(mktemp -d)
"$py" -OB "$d/isa_sleigh.py" --image "$image" --mutations --sail "$sail" \
  --proof "$a/architecture/arch-proofs"
"$py" -OB "$d/isa_relocated.py" --image "$image" --mutations --sail "$sail" \
  --lean-bin "$LEAN_BIN" --proof "$a/relocated/counter-proof" --output "$work/lean"
```

The [extension](../formal/native/reconciliation/README.md#relocation-and-the-first-shared-access)
checks 1,468 linked sites at a variable aligned base, including 20
new instructions from the first relaxed LDADD to the two calls.
All 47 prefix certificates replayed unchanged. The additional certificate
covers the 20 comparisons and the branch decision. Together they cover
9,100 p-code operations and 1,596 local paths. Lean and leanchecker
checked 18 dependency reports across the slide and counter modules.
The stronger object contract checks 33 separations. The local record
in `collected/relocated/checked.json` binds this run to the previous
qualification for the same executable. It records six rejected report
edits in addition to the 28 instruction and runtime controls.

First open families include connecting the private register premises
to the linked counter theorem entirely within Lean, executing the full
Arm model, proving dynamic resolver binding and following the calls
to the resolver and the local routine at `0x445c0`. The event theorem
assumes relaxed atomicity. Concurrency, faults, actual permissions
and timing leakage remain open. The [inventory](arm64-qualification-inventory.md#niuepay-reconciliation-benchmark)
and [source audit](native-proof-soundness.md) retain the trust boundaries.

### External ARM64 checks and the 120-pair replay on 2026-12-18

Two new builds of the same collected-first kernel passed **36/36**
on both elapsed tests with 120 pairs per block. Across 4,320 pairs,
Makoto won 2,915. The median order-balanced speedup was 1.00777.
The closest mismatch block won 61 pairs and had a speedup of 1.000554.
The [full table](../crates/makoto-cgen/benchmarks/reconciliation/order.md)
keeps the previous 35/36 order results and the distinct 600-pair run.
All 16 executables have pinned file identities and checked code pages.

Use the [external replay environment](../formal/native/reconciliation/README.md#reproduce-the-independent-checks)
with the pinned Sail source, pypcode model, eight retained builds and
frozen tools. A fresh run includes the 102 Lean modules and all previous
caller, release, path and timing checks.

```sh
work=$(mktemp -d)
"$py" -OB formal/native/reconciliation/qualify_collected.py \
  --evidence target/services-02 --tools "$TOOLS" --lean-bin "$LEAN_BIN" \
  --sail "$sail" --output "$work/run"
```

The [SLEIGH comparison](../formal/native/reconciliation/isa_sleigh.py)
checks 1,448 distinct instruction addresses, 9,023 p-code operations,
1,575 local paths and 47 grouped RUP proofs. The [Sail comparison](../formal/native/reconciliation/isa_sail.py)
checks the encoding patterns and fields, including the 16 EXT operations
that require an explicit definition. The [runtime check](../formal/native/reconciliation/isa_runtime.py)
adds ten caller instructions and 91 instructions of the assertion path.
The [layout](../formal/native/reconciliation/isa_layout.py) accounts for
912 stack bytes, all 16 calls and the 23 required object separations.
The external check does not change the source profile or the proof kernel.

The local record in `target/services-02/niuepay-machine/collected/architecture`
reuses the previously checked `independent` release, Lean and path
reports for the same bytes. Their digests are in `prior_reports_sha256.json`.
The new run checks all four timing studies, the access proofs, external
instruction semantics and grouped certificates. Replay those certificates
directly from the repository root with the solver environment above.

```sh
e=target/services-02
a="$e/niuepay-machine/collected/architecture"
"$py" -OB formal/native/reconciliation/isa_sleigh.py \
  --image "$e/niuepay-collected/chain/measure" --mutations \
  --sail "$a/instrs64.sail" --proof "$a/arch-proofs"
```

**First open proof families.** Mechanize the mapping from the complete
Arm semantics to these effects and the full execution trace, including
exceptions and relocation. The current Sail parser checks fields and
instruction families. The shared atomic at offset `0x214c8`, subsequent
panic hooks, runtime memory permissions, actual storage validity,
concurrency and side channels remain open. See the [qualification
inventory](arm64-qualification-inventory.md#niuepay-reconciliation-benchmark)
and [source soundness audit](native-proof-soundness.md).

### Independent ARM64 checks and paired execution order on 2026-12-18

The [independent qualification](../formal/native/reconciliation/README.md#independent-arm64-qualification)
retains the collected-first release with 1,756 native obligations. Its
[600-pair confirmation](../crates/makoto-cgen/benchmarks/reconciliation/order.md)
passed the pooled and position-balanced elapsed gates in 36/36 blocks.
The order diagnostic scored 35/36 in each 120-pair study. All clocks
remain in their original order. The joint gate checks the exact tuples
used by the manifest and pins every block to its build and workload.

Use the tool versions and trusted compiler pair from the qualification
instructions. The initial run used six builds. The command now checks
all eight builds under `target/services-02` and requires a new output path.

```sh
work=$(mktemp -d)
"$py" -OB formal/native/reconciliation/qualify_collected.py \
  --evidence target/services-02 --tools "$TOOLS" --lean-bin "$LEAN_BIN" \
  --output "$work/run"
```

The independent file reader checks every page literal, all six chain
and six slice signatures and the static chain fixups. The execution
check covers 1,347 instructions, 21,552 single steps and 1,242
symbolic batch contexts.
The independent decoder checks all 60 control paths against the
same row contracts. It generates and replays 60 new RUP certificates
in addition to the original 60. A direct Z3 pass timed out on a regular
return. The certified pass retains that path. The [memory proof](../formal/native/reconciliation/isa_safety.py)
checks each loop entry and backedge, uninitialized reads, private
addresses, publication order, the 16 calls and all 32 failure edges.
All 15 loop edges and 41 of the 45 returns have consistent local
assumptions in the access model. All 60 paths remain in the proof.
[The first refusal](../formal/native/reconciliation/LinkedAssertionService.lean)
now reaches the assertion handler with both argument pointers, exact
comparison bytes and preserved prefix. The full replay checks 102 Lean
modules and 316 dependency reports plus 22 caller reports.

The retained local `target/services-02/niuepay-machine/collected/independent`
directory holds the summary, detailed measurements, generated Lean
sources and independent path certificates. Replay those certificates
with the [individual path command](../formal/native/reconciliation/README.md#reproduce-the-independent-checks).
Both verification paths use [private copies](../formal/native/reconciliation/path_evidence.py)
of the regenerated clauses and bounded certificate bytes. Changing
the archive after the read cannot substitute a different proof for
the one whose digest is reported.

**First open proof families.** Prove the instruction decoders and
summaries against an external architecture model, including a complete
architectural trace. Mechanize the file and Core projections and remove
the remaining trust in the symbolic checkers. Runtime loader and panic
behavior, faults, concurrent observers and side channels remain outside
the proof. The signatures are ad hoc. See the [ARM64 inventory](arm64-qualification-inventory.md#niuepay-reconciliation-benchmark)
and [source soundness audit](native-proof-soundness.md).

### Collected-first fees and the linked million-row proof on 2026-12-18

The [collected-first release](../crates/makoto-cgen/benchmarks/reconciliation/collected.md)
moves both fees ahead of the count. The new path checks the collected
fee, credits it and uses it to reconstruct a refusal. The equality
guard justifies the change from the scheduled operand. The two complete
instruction sections each changed in ten words of `record_batch`.
The matched Rust loop remained identical in each driver.

The frozen, unreviewed S0 release replayed 1,756/1,756 native proofs.
All kind-first obligation IDs survived. Of those, 1,622 kept the same
class and goal. No obligation reopened. A clean locked rebuild matched
1,759 files. Neither the checker profile nor the translation rules changed.

The gate passed **36/36** over 4,320 paired measurements. Retail,
mismatch and both chained workloads each passed 4/4. The median of
block medians was 0.99036 and the closest pass was 0.99920. The earlier
kind-first confirmation and two scheduled-first experiments each
passed 35/36. Keep those archives and the original 34/36 separate.
Weighting each execution position equally as a separate diagnostic
favored Makoto in 35/36 elapsed blocks. One balanced block reversed.
The results apply to these synthetic workloads and this M1 Ultra.

The integrated command below checked 98 Lean modules with 303 dependency
reports and 22 further caller reports. [Fetch](../formal/native/reconciliation/LinkedFlow.lean)
ties four scalar entry functions and the SIMD span to bytes in the same
[linked image](../formal/native/reconciliation/LinkedMachProof.lean).
[The execution proof](../formal/native/reconciliation/LinkedExecution.lean)
connects the batch to typed Core and its ordered ledger stores.
[The service theorem](../formal/native/reconciliation/LinkedService.lean)
starts at the caller prologue with a captured header for eight vectors.
The [adapter](../formal/native/reconciliation/LinkedAdapterChain.lean)
derives all eight descriptors, including the pointer passed on the stack.
[Consecutive calls](../formal/native/reconciliation/LinkedSeries.lean)
execute from the preceding call's memory and feed the returned count
and status to the decoded closure tests. The theorem gives the exact
accepted prefix and ledger. Success after 16 calls delivers the Rust
tuple and restores the stack, saved registers and return PC. A first
refusal stops at the assertion path at word 278.

The audit checked all 989 batch instructions, replayed 60 RUP
certificates and discharged 70 Z3 queries.
It compared all 16 mapped sections on both fresh relinks and both timed
repeat executables. The new register allocation required three new
path certificates. All 57 others matched the regenerated input formulas.

Use the [tool pins and full instructions](../formal/native/reconciliation/README.md#run-the-collected-checks).
The last two commands require the separate Unicorn environment.

```sh
e=target/services-02
d=formal/native/reconciliation
run="$e/niuepay-collected"
work=$(mktemp -d)
"$py" -OB "$d/payment_verify.py" --collected "$e/niuepay-leading" \
  --machine "$e/niuepay-machine" --study "$e/niuepay-range-checks" \
  --previous "$e/niuepay-valid-first-rust" --candidate "$run" \
  --repeat-archive "$run-rebuild" --delta-archive "$e/7f2d9dfc-delta-arm/validation" \
  --tools "$TOOLS" --lean-bin "$LEAN_BIN" --direct "$work/proof" \
  --solver-timeout 600 --require-faster > "$work/checks.json"
"$py" -OB "$d/linked_controls.py" --image "$run/chain/measure" \
  --proof "$work/proof" --lean-bin "$LEAN_BIN"
python3.12 -OB "$d/adaptive_emulator.py" --evidence "$e" --mutations
python3.12 -OB "$d/closure_emulator.py" --evidence "$e" --mutations
```

All 16 fetch, driver and handoff mutations failed at the intended checks.
These include stale memory, an incorrect stacked pointer, reading the
status from X0, a short stack adjustment and a misordered result.
Unicorn exercised 622 batches on each of six images, then ran the
complete closure and adapter on the leading and collected builds.
Each completed one million rows and stopped correctly on refusals
at indices 0, 65,535 and 999,999. All twelve closure controls failed.

**First open proof families.** Refine the specialized ARM64 semantics
and register and private scratch summaries to an independent ISA model
with a complete access trace. Check the assertion handler beyond word
278. Verify Core deserialization, projection and conversion from the
input file to page literals. The theorem assumes valid, separated
storage, the calling convention and sequential execution. It leaves
loader behavior, faults and concurrency outside the proof.
See the [inventory](arm64-qualification-inventory.md#niuepay-reconciliation-benchmark)
and [native proof audit](native-proof-soundness.md).

### Kind-first loads and ARM64 call verification on 2026-12-18

The [kind-first study](../crates/makoto-cgen/benchmarks/reconciliation/leading.md)
moves the kind byte ahead of the count word in the regular loop. Both
timed instruction sections changed only at words 761–762. Both Rust
loops stayed identical. The unreviewed S0 release proves 1,756/1,756
with no assumptions or open goals. All previous obligation IDs remain.
1,621 retain the same class and goal. The reordered bound loads change
the other 135. The locked package matched the ordinary release.

Makoto passed 34/36 elapsed blocks against the same safe Rust control,
up from 20/36 for residual credit in a separate study. Both builds
passed 17/18. Mismatch passed 4/4, retail 3/4, chained first 3/4 and
chained repeat 4/4. All 36 median thread CPU ratios were below one.
In 2,326 of 4,320 pairs at least one arm took more than twice its CPU
time. The strict gate still fails on the retail repeat and the 60–60
chained block. Keep all samples and repeat on an idle host before
promoting this schedule.

The [linked proof](../formal/native/reconciliation/README.md#kind-first-loads-and-byte-level-calls)
combines 411 scalar and frame instructions with the 578-word SIMD
block. The sample runs in Lean from the raw words. The addressed
interpreter verifies live registers, cursor and stack slots at each
cut. A separate instruction trace checks all ledger stores. The
[call](../formal/native/reconciliation/ResidualCall.lean) starts with
the register file and caller-visible bytes. It establishes the typed
Core result, exact publication, preservation of descriptors and
readable backing, and the first refusal. The
[chain](../formal/native/reconciliation/ResidualChain.lean) uses the
published bytes for the next call. It covers arbitrary lists of valid
chunks, including empty ones and early termination.

Lean and leanchecker passed 65 modules with 186 dependency reports,
including nine selector controls. The measured caller produced 22
more reports. Both relinks matched all 16 mapped sections and the call
targets. Whole executable hashes differed. All 70 Z3 queries passed
with a 600-second wall limit after one mixed exit exceeded the default
60 seconds. The symbolic checker rejected 15 semantic mutations and
five malformed sequences. These checks ran in stages against the
same frozen release. The combined command below runs them together.

The 60 path formulas match those for residual credit. The independent
reader regenerated each formula from the kind-first link and replayed
all 60 RUP certificates. After a solver timeout on the mixed exit,
the last four certificates came from the prior archive. The full replay
against that archive also passed. All five malformed-evidence controls
were rejected. Unicorn checked 622 batches on each of five kernels.
It also exercised four chains on each of the two latest kernels and
caught a write on shape refusal even when it stored the existing value.

Use the [frozen tools](../formal/native/reconciliation/README.md#run-the-residual-checks)
and a fresh output directory. The first command includes the direct
Lean checks. For the Lean checks alone use `linked_verify.py` as shown
in the [reproduction guide](../formal/native/reconciliation/README.md#reproduction).
The last command prints both timing archives and exits 2 on any miss.

```sh
e=target/services-02
d=formal/native/reconciliation
run="$e/niuepay-leading"
work=$(mktemp -d)
"$py" -OB "$d/payment_verify.py" --leading "$e/niuepay-residual" \
  --machine "$e/niuepay-machine" --study "$e/niuepay-range-checks" \
  --previous "$e/niuepay-valid-first-rust" --candidate "$run" \
  --delta-archive "$e/7f2d9dfc-delta-arm/validation" --tools "$TOOLS" \
  --lean-bin "$LEAN_BIN" --direct "$work/linked" --solver-timeout 600
python3.12 -OB "$d/adaptive_emulator.py" --evidence "$e" --mutations
python3.12 -OB crates/makoto-cgen/benchmarks/reconciliation/leading.py \
  --replay "$run" --repeat-archive "$run-rebuild" --require-faster
```

**First open proof families.** Connect the specialized instruction rules
and the separate observation of stores to an independent ARM64 model
with a single byte-memory trace, including the private stack. Verify
the extraction of executable Core, Mach-O control flow and relocation
data. Connect the actual outer driver’s fixed-width chain counters and
descriptor construction to the chain theorem. Faults, concurrent
observation, loader behavior and whole-language security comparisons
remain outside the claim. See the [inventory](arm64-qualification-inventory.md#niuepay-reconciliation-benchmark)
and the [source proof audit](native-proof-soundness.md).

### Residual credit and compiled batch agreement on 2026-12-17

The [residual experiment](../crates/makoto-cgen/benchmarks/reconciliation/residual.md)
replaces the second conditional credit in the mixed loop with checked
subtraction. The scalar source verifier accepted 1,756/1,756 without
assumptions or open goals. Compared with payment-first, 1,736 IDs survived,
1,733 retained their class and goal, 19 retired and 20 were added.
No retained obligation reopened. The locked rebuild matched 1,759 files.
These remain unreviewed S0 builds.

Makoto passed 20/36 elapsed comparisons with the matched Rust loop,
including 4/4 each for balanced and carry data. Mismatch and both
chained workloads still missed 4/4 each. The host was busy and 1,707
of 4,320 pairs exceeded twice thread CPU time for at least one arm.
The speed gate remains open. Reproduce the joint comparison with
`python3.12 -OB crates/makoto-cgen/benchmarks/reconciliation/residual.py --replay target/services-02/niuepay-residual --repeat-archive target/services-02/niuepay-residual-rebuild`.

The [batch driver](../formal/native/reconciliation/adaptive_batch.py)
checks all four released Core programs. Each has 196 executable batch
sites, 16 bounds checks and 75 rejected batch mutations. Lean checks
the fast-row law for the projected expressions and derives the required
headroom at every reached call. The separate residual Core refutation
covers 183 statements across five helpers. The selector audit checks
the 257 sampled kind bytes, 256 adjacent comparisons, 255 additions,
and both selection thresholds. It rejects seven Core edits and three
instruction edits per image.

The fresh proof directory passed 41 Lean modules and 142 dependency
reports. The [combined theorem](../formal/native/reconciliation/ResidualLinked.lean)
instantiates all four local equations for the residual image. It connects
execution of the projected ARM64 cuts to the typed Core result for
arbitrary opening totals and lengths. The proof includes agreement on
the first failure and retry. It covers 378 distinct scalar words and
578 sample words. The separate frame projection accounts for the other
33 instructions. The independent scalar path checker covers all 989
words including 26 entry, 20 checked, nine regular and five mixed paths.
Both relinks matched all 16 mapped sections. The 22 caller dependency
reports passed, as did all 70 solver cases and 60 independently
replayed unsplit LRAT refutations. The machine checks rejected 15
semantic mutations and five malformed instruction sequences.
The separate emulator checked 622 batches per image across four images,
covering all eight statuses, and rejected 20 mutations.

Use the [frozen tool and archive instructions](../formal/native/reconciliation/README.md#residual-credit)
and a fresh directory. To check the four typed Core programs alone,
replace `residual_verify.py` with `adaptive_batch.py` and omit `--image`.
The second command checks the full selector inventory. The third
rebuilds and replays the release, links, caller and path certificates.

```sh
e=target/services-02
d=formal/native/reconciliation
machine="$e/niuepay-machine"
archive="$e/7f2d9dfc-delta-arm/validation"
run="$e/niuepay-residual"
work=$(mktemp -d)
"$py" -OB "$d/residual_verify.py" --machine "$machine" --archive "$archive" \
  --image "$run/chain/measure" --lean-bin "$LEAN_BIN" --output "$work/proof"
"$py" -OB "$d/adaptive_selector.py" --machine "$machine" --lean-bin "$LEAN_BIN" --mutations
"$py" -OB "$d/payment_verify.py" --residual --machine "$machine" \
  --previous "$e/niuepay-valid-first-rust" --study "$e/niuepay-range-checks" \
  --candidate "$run" --payment-first "$e/niuepay-payment-first" \
  --delta-archive "$archive" --tools "$TOOLS" --lean-bin "$LEAN_BIN"
```

**First open families.** The extraction from Core, linked words and
packed lanes, and the representation of live registers and frames at
each cut are trusted. A single formal semantics connecting the addressed
memory, frame and register steps to the projections is still open.
The byte theorem assumes initialized backing and separation of writes.
The earlier adaptive images have the new typed source proof, with the
ARM64 equations still conditional there. See the [inventory](arm64-qualification-inventory.md#niuepay-reconciliation-benchmark)
and the [source soundness audit](native-proof-soundness.md).

### Payment-first reconciliation on 2026-12-17

The [payment-first follow-up](../crates/makoto-cgen/benchmarks/reconciliation/payment_first.md)
checks payment equality before reading both assessment columns on the
regular path. The mixed path selects a single predicate. Both builds
passed 7/18 comparisons against the Rust control with the same selector,
for 14/36 overall. The largest paired elapsed deficit fell from 9.95%
to 2.39%. Both skewed inputs and overflow passed four times each.
Balanced, carry, mismatch and chained-first missed four times each.
Retail and chained-repeat passed once each. The speed gate remains open.

The native verifier replayed 1,755/1,755 with no assumptions. The
locked rebuild matched 1,758 files. Of 1,570 retained IDs, 1,532 have
unchanged classes and goals. There were 185 new and 168 retired IDs
and no reopened proofs. The [machine driver](../formal/native/reconciliation/payment_verify.py)
recompiled both timing links, checked 16 sections per link and
compared the Rust control, including all eight changed call offsets.
The 989 batch words use a 544-byte frame. Entry has 26 local paths,
the checked loop 20, regular 9 and mixed 5. All 70 solver cases,
60 unsplit LRAT refutations and one additional 186-statement Core row
refutation passed. The 77-word adapter and 281-word closure have 22 Lean
dependency reports. Both callers rejected every single-bit change to
the canonical code. The conditional induction reproduced all 17 modules
and 88 reports. The first open proof remains direct execution of the
enclosing Core loop and its bounds, and kernel checking the translation
from ARM64 into all four Lean hypotheses. The release remains unreviewed
S0 with canonical Core evidence.

Use the [same tools and archives](../formal/native/reconciliation/README.md#adaptive-and-valid-first).
Set `py` to the Python 3.12 environment with the pinned Z3 package. The
machine directory contains the frozen `payment-first` release snapshots,
its `lrat` directory and its `core-rows` directory. For fresh evidence,
use `--produce NEW_DIRECTORY --cadical "$LEAN_BIN/cadical"` in place of
`--replay DIRECTORY` in the two proof commands. The last command replays
the first study, the original matched control and all saved proofs. Add
`--require-faster` to see exit status 2 for the elapsed misses.

```sh
e=target/services-02
d=formal/native/reconciliation
machine="$e/niuepay-machine"
run="$e/niuepay-payment-first"
"$py" -OB crates/makoto-cgen/benchmarks/reconciliation/payment_first.py \
  --replay "$run" --repeat-archive "$run-rebuild"
"$py" -OB "$d/adaptive_lrat.py" --image "$run/chain/measure" --mutations \
  --replay "$machine/payment-first/lrat"
"$py" -OB "$d/adaptive_core.py" --machine "$machine" --payment-first --mutations \
  --replay "$machine/payment-first/core-rows"
"$py" -OB "$d/payment_verify.py" --machine "$machine" --study "$e/niuepay-range-checks" \
  --previous "$e/niuepay-valid-first-rust" --candidate "$run" \
  --delta-archive "$e/7f2d9dfc-delta-arm/validation" --tools "$TOOLS" --lean-bin "$LEAN_BIN"
```

### NiuePay adaptive kernels and wide division on 2026-12-17

The [valid-first variant](../crates/makoto-cgen/benchmarks/reconciliation/valid_first.md)
checks the successful row before classifying a failure. It preserves the
order of refusal codes, the accepted prefix, the checked fallback and the
public specification. The two 95% mixes that lost on December 16 now have
elapsed Makoto/Rust ratios of 0.9504–0.9548 for payments and 0.9743–0.9837
for maintenance. Both builds ran all nine workloads twice. All 36 blocks
passed against the deferred Rust columns implementation, with 4,320
paired samples and elapsed medians from 0.9103 to 0.9837. Thread CPU
medians ranged from 0.9123 to 0.9906. These are synthetic workloads on
one busy M1 Ultra, screened during development. The variant is opt-in.

The [algorithm-matched Rust control](../crates/makoto-cgen/benchmarks/reconciliation/valid_first.md#rust-with-the-same-algorithm)
also implements sampling and the new row order. Against this control
Makoto passed 4/18, winning on maintenance and overflow in both runs.
The largest deficit was 9.95% on balanced input. Both sets of timings
use the same Makoto object. A performance lead across the suite remains
open. The matched reader reports the misses even when its replay passes.

The [combined audit](../formal/native/reconciliation/adaptive_verify.py)
uses one frozen `6f6c74ec` tool pair for both unreviewed S0 releases.
The independent verifier regenerated and replayed 1,959 and 1,738 proofs
respectively with no assumptions. Of the 1,667 common IDs, 1,586 have the
same class and goal digest. The change retired 292 IDs and added 71.
No retained obligation reopened. The locked rebuilds matched 1,962 and
1,741 files including the lock. Re-emission matched both C files, both
objects and all 16 mapped sections in each of four fresh links. Link
metadata can differ. The Ofuda evidence remains `canonical-core-rebuild`.

| Linked batch | ARM64 words | Frame | Entry | Checked | Regular | Mixed | Scalar LRAT proofs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Guarded adaptive | 1,001 | 560 B | 26 | 20 | 15 | 6 | 67 |
| Valid-first | 1,008 | 544 B | 26 | 20 | 6 | 6 | 58 |

The [machine audit](../formal/native/reconciliation/README.md#adaptive-and-valid-first)
counts syntactic paths between cuts, including infeasible paths. Both
bodies passed the vector comparison check and 149 scalar solver queries
in total. A separate translation regenerated and checked all 125 LRAT
refutations without solver search. Per body the controls produced 14
counterexamples and rejected five malformed instruction changes and five
evidence changes. The caller check covers 77 adapter words, 281 timing
words and all 16 call sites. It rejects 34,368 single-bit edits to three
pinned callers. The Lean caller replay has 24 dependency reports.
The [conditional induction](../formal/native/reconciliation/AdaptiveInduction.lean)
uses the Delta Core reference, 17 modules and 88 dependency reports.

The [Core row audit](../formal/native/reconciliation/adaptive_core.py)
replays two additional LRAT refutations. It translates 216 executable
statements for the guarded version and 183 for valid-first across the
two row functions, both validators and the carry helper. Both selector
decisions agree with the machine audit's fast-row equation for all rows
under the five one-addition bounds of `DeltaRow.checked`. This includes
fault freedom, status and every output limb. Ten changed Core operations
failed on concrete inputs. Loop entry and the derivation of headroom
from the new caller still require a direct Core proof.

The first open proof is the connection from the actual adaptive Core
bodies and ARM64 interpreter to the four Lean path equations. The
current check trusts the Python lift, circuit translation, mapping to
the Lean hypotheses and disjoint memory model. The comparison checks
shared contracts and names the changed bodies. Further work includes
byte-addressed descriptors, stack and writeback, the complete host
process and independent workloads. See the [qualification inventory](arm64-qualification-inventory.md#niuepay-reconciliation-benchmark)
and [source soundness audit](native-proof-soundness.md).

Run on the retained local archives with Python 3.12, `z3-solver==5.5.0.0`,
Apple Clang 21.0.0, rustc 1.97.1 and Lean 4.30.0. Set `LEAN_BIN` to the
trusted Lean bin directory and `TOOLS` to the trusted frozen compiler
directory. The [audit instructions](../formal/native/reconciliation/README.md#adaptive-and-valid-first)
also give the independent LRAT generation and replay commands.

```sh
e=target/services-02
d=formal/native/reconciliation
python3.12 -OB "$d/adaptive_tests.py"
python3.12 -OB crates/makoto-cgen/benchmarks/reconciliation/valid_first_rust.py \
  --replay "$e/niuepay-valid-first-rust"
python3.12 -OB "$d/adaptive_verify.py" --machine "$e/niuepay-machine" \
  --study "$e/niuepay-range-checks" --candidate "$e/niuepay-valid-first" \
  --repeat-archive "$e/niuepay-valid-first-rebuild" --replay-lrat \
  --delta-archive "$e/7f2d9dfc-delta-arm/validation" --lean-bin "$LEAN_BIN" \
  --tools "$TOOLS" --mutations --require-faster
python3.12 -OB formal/native/wide_division_arm.py --lean-bin "$LEAN_BIN" --mutations
```

The separate [wide helper audit](../formal/native/wide_division_arm.py)
links two fresh Darwin ARM64 test libraries from the emitted helper
source. The unsigned pair has 38 wrapper and 164 callee instructions.
The signed pair has 38 and 180. Each has three wrapper paths and five
quotient paths. Lean and leanchecker checked 21 arithmetic reports, ten
[dispatch and result theorems](../formal/lean/audit/WideDivisionArm.lean),
18 lifted trace equalities including two sign blocks, four branch tables
and two final results. For every input exactly one trace matches each
table. Both results use the actual lifted expressions and branch
directions. The 16 controls include four changed arithmetic instructions
and two reversed branch decisions that fail in Lean. First open work includes
the instruction decoder and ABI simulation in Lean, the caller's actual
fault tests and inlined code at other sites. Division is variable-time.

### NiuePay column bounds on 2026-12-16

The [adaptive experiment and reproduction commands](../crates/makoto-cgen/benchmarks/reconciliation/adaptive.md)
cover a loop with helper calls in the refusal path. The frozen S0 release
proved and replayed 1,959/1,959 goals with no assumptions. A clean locked
rebuild matched 1,962 files. All four incorrect source changes were rejected.
The two-loop variant is excluded with seven open recursive sum obligations.

The updated emitter hoists eight stable bounds and preserves the checked
fallback. Both objects passed 1,960 selector cases and 2,406 ledger snapshots.
On the loaded Apple M1 Ultra, the adaptive package passed 1/9 elapsed tests
before the change and 7/9 after. Both 95% mixes still lost. The original
algorithm retained the same object and passed 8/9 on a separate run,
missing full-width carries. The first open proof is correspondence between
the checked Core and the guarded C loop, followed by linked execution.
The frozen certificate does not qualify the new object.

```sh
cargo test --locked --offline -p makoto-cgen --lib emission_tests::window_guards
b=crates/makoto-cgen/benchmarks/reconciliation
python3.12 -OB "$b/adaptive_checks.py" "$study/adaptive-run" --replay "$study"
```

### Linked arithmetic and BLAKE2 on 2026-12-16

The [three exports](#remaining-library-migrations) each prove the same
ten additional test assertions. The distinct open count falls from
207 to 197. All three still fail the strict release check. The 29 tests
in the four affected modules keep their 75 original executable assertions.

| Module | Previous | Current | Assertions recovered | First remaining proof |
| --- | ---: | ---: | ---: | --- |
| [Quantity](../libraries/studies/host-callers/README.md#arithmetic-checks) | 961/964 | 998/998 | 3 | None |
| [RS16](../libraries/studies/host-callers/rs16/) | 593/601 | 617/624 | 1 | Recover a one-byte payload and reject inconsistent data and padding |
| [Edwards](../libraries/studies/host-callers/fields/edwards/) | 784/790 | 983/987 | 2 | Group and small-order checks |
| [BLAKE2](../libraries/studies/host-callers/fields/blake2/) | 872/877 | 1,109/1,110 | 4 | Match split range updates to successive byte pushes |

The decimal proof determines the amount from the original byte scan,
then checks the scale, output length and every byte written. The RS16
proof rules out marker 2 in the first stripe of a successful recovery.
The two Edwards assertions cover wraparound, subtraction, multiplication
and doubling at the field boundaries. The BLAKE2 proof follows each byte
through the pending block. It covers the 14 selected prefix lengths,
a fork after 385 bytes, a 512-bit digest across a block boundary and a
personalized 256-bit digest resumed after a full block.

The new proof steps moved seven original assertions. The decimal checks
moved from `s9, s13, s18` to `s14, s25, s30`. The BLAKE2 prefix and fork checks
moved from `s31, s52` to `s37, s67`, the 512-bit check from `s20` to `s28`
and the personalized check from `s27` to `s30`. The [checkout test](../libraries/test_checkout.py)
compares executable statements with the original sources. Reversing
the ten recovered assertions at their current positions reopened the
corresponding checks. Four reversals ran against the configuration
export. The Edwards and BLAKE2 checks used wide library consumers.

Use the [export commands](../libraries/studies/host-callers/README.md#reproduce-the-trials)
first. Keep the same `work` directory and compiler builds for these
checks. The configuration controls command below includes the four new
reversals and the 22 earlier controls. Run on Apple ARM64 with the native profile, Lean and elan
outside the tool path and the evidence cache disabled.

```sh
cargo build --release --locked --offline -p makotoc
study=libraries/studies/host-callers
export KAMOTSU_EVIDENCE_CACHE=off
python3 -B "$study/diagnostics/check.py" --all-regressions \
    --open-goals "$work/open.tsv" "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/diagnostics/remaining.py" --open-goals "$work/open.tsv" \
    --output "$work/remaining.md" "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/check_primitives.py" "$work/iroha_config"
python3 -B "$study/diagnostics/controls.py" "$work/iroha_config"
python3 -B "$study/rs16/check.py" --controls --sanitize
python3 -B "$study/fields/check.py" --package curve25519_dalek --controls
python3 -B "$study/fields/check.py" --package blake2 --controls --sanitize
```

Repeat the first diagnostic with `--require-complete` and a fresh
output path. It must refuse all three exports and report exactly the
same open goals. The linked comparison includes all three packages'
dependencies. It also checks the ordered goal IDs, classes, digests
and public example pairs.

Two isolated, unreviewed releases passed in the interpreter, native,
ASan and TSan modes. Independent verification accepted both with empty
assumption and capability ledgers and rejected readdressed zero weights.
The locked rebuild counts include the lock, artifact, Ofuda and witnesses.

| Isolated scope | Verified goals | Cases per mode | Identical files |
| --- | ---: | ---: | ---: |
| RS16 without the six linked tests | 600/600 | 14 | 603 |
| BLAKE2 with three output adapters and nine original tests | 1,168/1,168 | 41 | 1,171 |

The separate BLAKE2 probe evaluated all 27 original assertion sites
946 times in total. The generated C matched `hashlib` for 17,344
digests. The range comparison passed at runtime for all eleven splits
and remains open in the source proofs.

### Committee certificates and streamed blocks on 2026-12-16

The [client and peer](#remaining-library-migrations) both use the same
committee, JSON and compact-record code. The trial now proves 16 more
original assertions in each linked program. Five cover signer and
certificate rules, five cover the genesis reader and six cover streamed
blocks. The public APIs and executable test inputs are unchanged.

| Module | Previous replay | Current replay | First open proofs |
| --- | ---: | ---: | --- |
| `sumeragi` | 289/298 | 431/435 | Canonical keys, production width and bounded roster |
| `genesis_consensus` | 560/567 | 730/732 | Escaped JSON string and nested value consumption |
| `compact_record` | 82/82 | 94/94 | None in this module |
| `fee_receipt` | 70/71 | 71/72 | Widened fee schedule and gas overflow |
| `stream_block` | 51/58 | 158/159 | Successful conversion followed by an independent signed-block read |

For 1,024 seats the bitmap proof counts 85 full bytes, 42 empty
bytes and three set bits in the last byte. The certificate contract
checks the full context, exact signer set size and aggregate width.
The timeout contract also checks column lengths, increasing seat
numbers and the largest reported view. Its specification uses zero for
absence and a mathematical successor for each present report. This
distinguishes a reported zero from absence and still represents the
largest unsigned 64-bit view. Signatures require separate authentication.

The genesis reader now proves acceptance of the decimal form of
`u64::MAX`, overflow rejection, refusal of an orphan high surrogate and
refusal of a trailing array comma. The election example distinguishes
the basic and active policies. The block proof uses the four nonempty
fields to establish a minimum output of 49 bytes. At that minimum every
field has a one-byte length and one body byte. A successful conversion
with unchanged extent preserves the bytes from offset 41 onward.

The first linked run exposed a regression in `fee_receipt::present`.
The stronger field contract contributed a new premise at each of twelve
reads. The checker reached its recursive equation limit at the final
return. An explicit proof now establishes the original receipt bounds
immediately after the input guard, before any fields are read. The
same postcondition replays at `s160`. The source control relaxes the
limit by one byte and reopens the new assertion at `s23`. The
`--committee` controls reverse all 16 recovered assertions and change
14 implementation expressions in separate client copies. These 30 edits
reopened 32 distinct obligations. The two older JSON controls now
reopen five obligations across the escape and nesting checks.

Reproduce the [three reports](../libraries/studies/host-callers/README.md#reproduce-the-trials)
and run the [committee checks](../libraries/studies/host-callers/diagnostics/README.md#signers-account-membership-and-row-selection).
The [interpreter comparison](../libraries/studies/host-callers/diagnostics/README.md#committee-and-epoch-readers)
checked 615 certificate shapes and 1,131 timeouts in **each** linked
program. The [compiled comparison](../libraries/studies/host-callers/diagnostics/certificate_compare.c)
checked 4,688 certificate inputs and 979,776 timeout inputs. From the workspace
root, with the trial exports in `$work`, run

```sh
study=libraries/studies/host-callers
python3 -B "$study/diagnostics/signer_compare.py" --certificates \
    --makotoc target/release/makotoc --kamotsu target/release/kamotsu --sanitize
python3 -B "$study/check_records.py" --kamotsu target/release/kamotsu --controls --sanitize
python3 -B "$study/diagnostics/controls.py" --committee --kamotsu target/release/kamotsu "$work/iroha"
```

These local unreviewed releases used separate frozen source trees and
an immutable verifier with Lean hidden. All cases passed in the
interpreter, native, ASan and TSan modes on Apple ARM64. Omit
`--sanitize` elsewhere. The locked rebuilds reproduced the lock, artifact,
Ofuda and evidence bytes. Readdressed zero weights failed arithmetic
replay in both packages.

| Isolated scope | Verified goals | Cases | Reproduced files |
| --- | ---: | ---: | ---: |
| Signer, QC and timeout checks | 328/328 | 21 | 331 |
| Compact records and version dispatch with dependencies | 2,980/2,980 | 234 | 2,983 |

### Client requests and long HTTP headers on 2026-12-16

The [client trial](#remaining-library-migrations) replays five more
original assertions. They establish the length and refusal behavior
of a single-row lookup, the signed POST message and header lengths,
and the complete subscription frame at height one. The seven open
assertions in the client root cover a signed payload hash, row bytes,
batch acceptance and the maximum height path.

| Module | Previous replay | Current replay | First open proofs |
| --- | ---: | ---: | --- |
| `state_rows_query` | 190/195 | 226/229 | JSON contents and two-row acceptance |
| `canonical_get` | 217/224 | 270/275 | Account literal and exact GET and POST bytes |
| `torii_http` | 440/442 | 544/545 | Maximum height path bytes |
| `httparse` | 309/318 | 323/332 | Fixed responses, chunked acceptance and entity policy |

The single-row encoder validates the table name, key extent and
destination before writing. It reads both slices directly, removing
a 4,352-byte temporary array. Its exact size is `36 + table_len +
2 * key_len`, at most 8,484 bytes. The signed GET and POST contracts
now count the timestamp digits and establish success at exact capacity
for well-formed inputs. Every successful subscription carries the
requested nonzero height in the compact frame. The genesis proof
also checks each checksum byte.

The HTTP contract now rules out earlier delimiters with a bounded
range of positions. It establishes that the decimal framing digit
occurs inside a fixed-length header at every supported size.
The 1,071-byte case that previously recorded 1,137 unknown and 137
dropped checks now holds 10,858 checks at the default depth, with
zero unknown or dropped records. The parser's executable code and
limits are unchanged.

Reproduce the [three reports](../libraries/studies/host-callers/README.md#reproduce-the-trials)
and run the [client checks](../libraries/studies/host-callers/diagnostics/README.md#client-requests-and-header-boundaries).
The interpreter checked 700 single-row requests, 831 batches, 480
signed messages and headers, 363 subscription frames, 318 height paths,
685 delimiter windows and 338 HTTP responses. The [source controls](../libraries/studies/host-callers/diagnostics/controls.py)
change 21 expressions and reopen 29 distinct obligations.

The isolated row comparison checked 35,834 cases against independent
JSON bytes. It links the pinned packing logic to the trial batch
writer. Its eight examples passed in the interpreter and three native
modes. The unreviewed local release verified 263 obligations and
reproduced 266 files. The verifier rejected readdressed zero weights
for `state_rows_query::write_row#s22.bounds.1`. This rehearsal excludes
the network code and application tests. This step left the full client with 170
open assertions. The [row](../libraries/studies/host-callers/diagnostics/SingleRow.lean)
and [header](../libraries/studies/host-callers/diagnostics/HeaderEnd.lean)
models assume correspondence with the implementation and leave the
[trusted base](native-proof-soundness.md) and [ARM64 qualification](arm64-qualification-inventory.md)
unchanged.

### Version diagnostics, peer IDs and block readers on 2026-12-16

The [client and peer trials](#remaining-library-migrations) now prove
the original diagnostic round trip, peer key tests, empty block entry
count, minimum digest and exact option span. The client also proves two
HTTP assertions. The executable test assertions are unchanged. The
count loop gained invariants. The four peer tests gained proof steps,
so their final assertion numbers moved. Keep those moves separate from
the [comparison by ID](../libraries/studies/host-callers/report.py).

| Module | Previous replay | Current replay | First open proofs |
| --- | ---: | ---: | --- |
| `version_diagnostic` | 80/84 | 242/242 | None in this module |
| `peer_id` | 212/216 | 413/413 | None in this module |
| `block_entries` | 45/49 | 100/102 | Truncated signature and permanent failure |
| `block_header` | 65/67 | 114/115 | Genesis boundary |
| `block_wire` | 87/91 | 155/158 | Truncation and refusal after a failed read |
| `httparse` | 284/295 | 309/318 | Fixed responses, chunked acceptance and entity policy |

The version reader and writer share the 16-byte header when the outer
length occupies one byte. The short writer establishes the copied
payload, the returned position and refusal without modification. The
longer path keeps the generic compact encoding. The private peer reader
checks the framed byte count, every marker and every returned byte at
all three supported widths. The block readers specialize the one- and
two-digit option lengths and the minimum five-field digest.

The two HTTP assertions now establish chunked mode after a successful
parse of the HTTP/1.1 fixture and refusal of a chunked HTTP/1.0 response.
The decimal digit fact is conditional on a header of at most 512 bytes.
All 337 response cases passed, including 65,536-byte bodies with headers
of 51, 512 and 513 bytes. The parser's size policy is unchanged.

A separate 1,071-byte header returned status 200 in both revisions.
At the default specification depth of 1,000 each recorded 1,137 unknown
checks, starting at `header_end#s14.invariant_entry.2`, and 137 dropped
records. At depth 1,200 the original held 8,711 checks and the revised
reader held 8,716, with no unknown or dropped checks. The longer case
remains outside the passing default suite.

The [comparison drivers](../libraries/studies/host-callers/diagnostics/README.md#version-diagnostics-block-framing-and-peer-ids)
checked generated C against the pinned routines and independent byte
calculations. They covered 32,592 diagnostic reads and 1,939 writes,
74,040 peer records and 407,144 block cases. The 17 client edits reopened
exactly 22 distinct obligations. Reversing the peer test assertions
individually reopened the expected final assertion at each new site.

The complete four-package `iroha_version` trial, with only its root
toolchain changed to Makoto 0.2, verified all 3,128 obligations with an
empty assumption ledger. It passed 226 cases in the interpreter, native,
ASan and TSan modes. A cold locked build reproduced all 3,131 files.
The verifier rejected a readdressed zero-weight witness for
`version_diagnostic::read_unsupported#s50.bounds.1`. This was a local
`--unreviewed` rehearsal. Neither caller has passed its release check.

**Reproduction.** [Export the three trials](../libraries/studies/host-callers/README.md#reproduce-the-trials)
and keep `work` set to the parent directory. Use the same compiler build
throughout with Lean and elan outside the native tool path. Omit
`--sanitize` outside Apple ARM64. Run the last command separately with
the pinned Lean tools to check the independent byte models.

```sh
cargo build --release --locked --offline -p kamotsu -p makotoc
diag=libraries/studies/host-callers/diagnostics
bin=$PWD/target/release
python3 -B "$diag/check.py" --all-regressions --open-goals "$work/open.tsv" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
python3 -B "$diag/remaining.py" --open-goals "$work/open.tsv" --output "$work/remaining.md" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
for root in iroha iroha_p2p
do
    python3 -B "$diag/blocks.py" "$work/$root"
    python3 -B "$diag/boundaries.py" "$work/$root"
done
python3 -B "$diag/shared.py" "$work/iroha"
python3 -B "$diag/controls.py" --framing --kamotsu "$bin/kamotsu" "$work/iroha"
python3 -B "$diag/block_compare.py" "$work/iroha_p2p" --makotoc "$bin/makotoc"
python3 -B "$diag/peer_compare.py" "$work/iroha_p2p" --makotoc "$bin/makotoc"
python3 -B "$diag/version_compare.py" "$work/iroha" \
    --makotoc "$bin/makotoc" --kamotsu "$bin/kamotsu" --sanitize
python3 -B "$diag/wire_models.py" --controls
```

### Committee signers, lookup ranges and relay copies on 2026-12-16

The [linked trials](#remaining-library-migrations) recovered 13 original
test assertions since the [reader and writer trial](#split-buffers-compact-signatures-and-peer-records-on-2026-12-16).
The client and peer share eleven of them. Two are specific to the peer.
All original test bodies in the six affected modules are byte-identical.
The changes are confined to contracts, loop invariants and proof steps.

| Module | Previous replay | Current replay | First open proofs |
| --- | ---: | ---: | --- |
| `sumeragi` | 214/227 | 289/298 | Roster keys, the global bitmap, QC fields and timeouts |
| `compact_record` | 78/78 | 82/82 | None in this module |
| `certified_outputs` | 89/98 | 147/152 | Row positions, families and invocation counts |
| `keyed_lookup` | 229/236 | 279/283 | Empty tree, positive selection and duplicate or reversed rows |
| `state_rows_query` | 182/187 | 190/195 | Single request refusal and exact batch bytes |
| `soranet_session` | 239/245 | 263/267 | Identity preimage and the provider's two nonzero decisions |

The [committee contract](../libraries/studies/host-callers/diagnostics/README.md#signers-account-membership-and-row-selection)
counts the low bits of each byte and checks the spare bits separately.
Eligibility as a global committee is a distinct size check. The
certificate reader now specifies membership in the declared account
prefix and preservation of the destination for truncated headers.
The commitment predicate constrains the returned root's marker and the
encoded extent. Equality of every root byte with the wire still needs
a separate proof.

The lookup contract checks the framed radix bit and establishes the
alphabet, bounds and complete extent of all accepted rows. Strict ordering
remains open. On the first full client run the stronger postcondition
exceeded the branch limit for `state_rows_query::selection_batch#s42.invariant_preserved.3`.
The new [`next_row` lemma](../libraries/studies/host-callers/patches/iroha-5205a260-services.patch)
unfolds one step of `rows_fit` before each write. All six lemma goals and
all 30 writer obligations replayed, including the original invariant.
The [peer contract](../libraries/studies/host-callers/patches/iroha_p2p-28192e81-services.patch)
establishes the last copied byte and refusal at length 1,301. The
provider's Boolean decisions still count against release.

**Reproduction.** [Export the three programs and measure coverage](../libraries/studies/host-callers/README.md#reproduce-the-trials).
Keep `work` set to that directory. Run the native commands with Lean and
elan off the tool path. Omit `--sanitize` outside Apple ARM64. The final
command uses the separate pinned Lean tools.

```sh
cargo build --release --locked --offline -p kamotsu -p makotoc
study=libraries/studies/host-callers
diag=$study/diagnostics
bin=$PWD/target/release
python3 -B "$diag/check.py" --all-regressions --open-goals "$work/open.tsv" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
python3 -B "$diag/remaining.py" --open-goals "$work/open.tsv" --output "$work/remaining.md" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
for root in iroha iroha_p2p
do
    for suite in consensus transactions membership selection
    do
        python3 -B "$diag/$suite.py" "$work/$root"
    done
    python3 -B "$diag/controls.py" --selectors --kamotsu "$bin/kamotsu" "$work/$root"
done
python3 -B "$diag/relay.py" "$work/iroha_p2p"
python3 -B "$diag/shared.py" "$work/iroha_p2p"
python3 -B "$study/check_records.py" --kamotsu "$bin/kamotsu" --controls --sanitize
python3 -B "$diag/signer_compare.py" "$work/iroha" \
    --makotoc "$bin/makotoc" --kamotsu "$bin/kamotsu" --sanitize
python3 -B "$diag/wire_models.py" --controls
```

**Independent checks.** The [linked probes](../libraries/studies/host-callers/diagnostics/README.md#signers-account-membership-and-row-selection)
compared 169 membership calls and 4,739 bit positions per caller.
The client also checked 831 complete batch results including 65,534,
65,536 and 65,538 encoded bytes. The peer checked 1,107 relay frames.
Sixteen client edits and two peer edits reopened their specified
obligations. The independent Lean models cover the arithmetic of counting
votes, membership and a nonzero byte in the copied interval. They assume
the indicated source operations and do not change the verifier.

| Isolated local rehearsal | Native proofs | Cases per execution mode | Files reproduced with lock |
| --- | ---: | ---: | ---: |
| Committee arithmetic and signer operations | 148/148 | 13 | 151 |
| Version dispatch and compact records with dependencies | 2,968/2,968 | 234 | 2,971 |

Both `--unreviewed` rehearsals ran in the interpreter, checked native
code, ASan and TSan. Independent verification accepted the original
evidence and rejected readdressed zero weights. The generated signer
code matched 13,150,768 comparisons. These isolated runs cover their
listed modules and leave the linked applications outside the catalog.

### Split buffers, compact signatures and peer records on 2026-12-16

The [linked callers](../libraries/studies/host-callers/) recovered
12 original assertions, one subtraction overflow check and one loop
invariant since the [preceding measurement](#numeric-frames-chunk-ranges-and-tag-comparisons-on-2026-12-16).
The same Apple ARM64 compiler, interpreter limits and native rules were
used throughout. The [full inventories](#remaining-library-migrations)
include every dependency and still block release.

| Module | Previous replay | Current replay | First open proofs |
| --- | ---: | ---: | --- |
| `signed_payload` | 72/74 | 186/186 | None in this module |
| `transaction` | 140/150 | 198/203 | Field count, payload spans and entry point bytes |
| `resource_names` | 124/135 | 180/188 | Challenged envelope fields, split views and wrong inputs |
| `canonical_get` | 139/147 | 217/224 | Account literal and GET and POST bytes |
| `credit_record` | 150/158 | 164/169 | Commitment digests, encoded header and decode results |

The [signature and nonce readers](../libraries/studies/host-callers/diagnostics/README.md#compact-signatures-and-transaction-nonces)
specialize two private paths. The signature contract covers the entire
compact encoding and all 64 result bytes. The nonce contract gives the
four little-endian weights and rejects a present zero. The test still
builds the same signature bytes, tries both malformed inputs and checks
the same three results. Its loop invariant replays at `s8`. Four proof
blocks move its assertion from `s25` to `s34`. The [checkout test](../libraries/test_checkout.py)
removes the extra annotations and compares the restored test with its
pinned source. Changing the expected signature reopens `s34.assert.1`.

The [split writer](../libraries/studies/host-callers/README.md#reader-boundaries-and-genesis)
specifies every copied byte across the join. The World writers prove
the exact capacity test and unchanged output on refusal. A loop invariant
in the original envelope test establishes that subtracting the join
cannot underflow. The signed request writers bound sizes and constrain
path and account characters. The [peer writer](../libraries/studies/host-callers/README.md#shared-readers-and-peer-credit)
proves the two authority sizes, peer inequality and the exact validity
conditions for header encoding. Those three modules retain their
executable bodies.

**Reproduction.** [Export the three programs and measure coverage](../libraries/studies/host-callers/README.md#reproduce-the-trials).
Keep `work` set to the export directory. Use matching frozen binaries
and keep Lean and elan outside the native proof path. The last command
uses the pinned Lean tools for the separate mathematical models.

```sh
cargo build --release --locked --offline -p kamotsu -p makotoc
diag=libraries/studies/host-callers/diagnostics
bin=$PWD/target/release
python3 -B "$diag/check.py" --all-regressions --open-goals "$work/open.tsv" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
python3 -B "$diag/remaining.py" --open-goals "$work/open.tsv" --output "$work/remaining.md" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
for root in iroha iroha_p2p
do
    for suite in boundaries transactions signature nonce
    do
        python3 -B "$diag/$suite.py" "$work/$root"
    done
done
python3 -B "$diag/authority.py" "$work/iroha_p2p"
python3 -B "$diag/shared.py" "$work/iroha_p2p"
python3 -B "$diag/controls.py" --boundaries --kamotsu "$bin/kamotsu" "$work/iroha"
python3 -B "$diag/controls.py" --shared --kamotsu "$bin/kamotsu" "$work/iroha_p2p"
python3 -B "$diag/wire_compare.py" "$work/iroha" --makotoc "$bin/makotoc" \
    --kamotsu "$bin/kamotsu" --sanitize
python3 -B "$diag/wire_models.py" --controls
```

**Execution and verification.** The interpreter compared 67 contiguous
and 349 split World writes, 480 requests and headers, 112 peer authority
calls, and 491 signature and 3,318 transaction option calls per linked
reader. The [changed sources](../libraries/studies/host-callers/diagnostics/controls.py)
reopened the expected IDs in 29 client and seven peer edits. Two client
edits had to preserve eight other open assertions in the same test.

The isolated `wire` library in the local `--unreviewed` rehearsal
contains both generations of the two readers,
their comparison wrappers and the two original tests. All 3,009 obligations
replayed with no assumptions. All 215 tests and examples agreed in the
interpreter, checked native code, ASan and TSan. Independent verification
accepted the release and rejected a readdressed proof with zero weights
for `transaction::nonce_word#s30.bounds.1`. A clean locked build matched
all 3,012 files, including the lock. The generated C matched 39,777
signature cases and 40,455 option cases per implementation.

The [signature equivalence](../libraries/studies/host-callers/diagnostics/CompactSignature.lean)
and [nonce model](../libraries/studies/host-callers/diagnostics/Nonce.lean)
cover arbitrary inputs in the mathematical relations. The nonce model
takes the layout reader’s span as input. Four changes broke the intended
theorems. The models do not establish source or machine-code correspondence.
The [soundness audit](native-proof-soundness.md) and [ARM64 qualification inventory](arm64-qualification-inventory.md)
describe the trusted components.

### Numeric frames, chunk ranges and tag comparisons on 2026-12-16

The [host trials](../libraries/studies/host-callers/) now prove 14 more
original test assertions than the [previous trial](#scalar-arithmetic-and-public-examples-on-2026-12-16).
The three programs still have open proofs. These measurements use the
same Apple ARM64 compiler, proof rules and interpreter limits.

| Linked module | Previous replay | Current replay | Original assertions recovered | First remaining proofs |
| --- | ---: | ---: | ---: | --- |
| [Numeric frames](../libraries/studies/host-callers/README.md#arithmetic-checks) | 192/196 | 334/334 | 4 | None in the current contracts and tests |
| [RS16](../libraries/studies/host-callers/rs16/) | 565/574 | 593/601 | 1 | Parity, reconstruction and invalid inputs |
| [BLAKE2](../libraries/studies/host-callers/fields/blake2/) | 799/805 | 872/877 | 1 | Streaming across block boundaries, forks and personalization |
| [SM4-CCM](../libraries/studies/host-callers/diagnostics/README.md#tag-comparisons-and-ccm-lengths) | 125/135 | 208/211 | 7 | Three RFC 8998 Appendix A.2 assertions |
| SM4-GCM | 95/99 | 99/102 | 1 | Three RFC 8998 Appendix A.1 assertions |

**Counting original assertions.** Three proof blocks decompose numeric
frame test conditions. The [checkout regression](../libraries/test_checkout.py)
removes just these blocks and compares the complete restored test bodies
to the pinned sources. The two formerly open nominal and signed-minimum
assertions still occupy `s20` and `s12`. In the signed and unsigned
round-trip test, the maximum moved from `s18` to `s23` and zero from
`s24` to `s34`. The old `s18` disappeared and `s24` now identifies a
proof step. Changing each of the eight original expectations separately
must reopen precisely its current assertion with K0201. The
[ID comparison](#remaining-library-migrations) reports the raw changes
separately. Every original test remains in the linked coverage gate.

**Reproduction.** [Export the three packages and generate coverage](../libraries/studies/host-callers/README.md#reproduce-the-trials)
with the same frozen toolchain, keeping `work` set to the export directory.
Use Python 3.11 or later and run from the repository root.

```sh
study=libraries/studies/host-callers
bin=${CARGO_TARGET_DIR:-target}/release
python3 -B "$study/diagnostics/check.py" --all-regressions --open-goals "$work/open.tsv" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/diagnostics/remaining.py" --open-goals "$work/open.tsv" \
    --output "$work/remaining.md" "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
for name in iroha_config iroha iroha_p2p
do
    python3 -B "$study/diagnostics/numeric_frame.py" "$work/$name"
done
python3 -B "$study/diagnostics/controls.py" --kamotsu "$bin/kamotsu" "$work/iroha_config"
for name in iroha iroha_p2p
do
    python3 -B "$study/diagnostics/streams.py" "$work/$name"
    python3 -B "$study/diagnostics/controls.py" --streams --kamotsu "$bin/kamotsu" "$work/$name"
done
python3 -B "$study/check_primitives.py" "$work/iroha_config" --kamotsu "$bin/kamotsu"
python3 -B "$study/writers/check.py" --makotoc "$bin/makotoc"
python3 -B "$study/rs16/check.py" --controls --sanitize --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc"
python3 -B "$study/fields/check.py" --package blake2 --controls --sanitize \
    --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc"
python3 -B scripts/check-services-libraries.py --package subtle --sanitize --kamotsu "$bin/kamotsu"
```

**Wire checks.** Each program matched 3,288 numeric inputs with 1,488,239
checks held. The parser contracts cover canonical zero-offset integers
and negative decimals. Trials expose two existing Norito specifications
for these proofs. The catalog Norito sources are unchanged. The writer
comparison replayed 860 obligations and matched 24,156 calls. Exact
RS16 chunk bounds now cover the shorter terminal chunk. The separate
BLAKE2 result covers the personalized 512-bit test after a pending block.

**Tag checks.** The [independent model](../libraries/studies/host-callers/diagnostics/TagComparison.lean)
proves exact byte equality in a valid tag range, the CCM payload limit
and unambiguous decoding of the three associated-data length formats.
It assumes correspondence to the source byte operations. The linked
drivers matched 2,002 client and 2,101 peer calls, including 252 new
comparisons per program. Across the three exports, 44 source edits
reopened the expected 54 obligations with K0201. General cipher
correctness and timing properties remain outside the claim.

**Standalone releases.** Subtle exports its difference fold and final
equality bit for use in client specifications. The 0.1 catalog release
verified 66/66 obligations. Separate 0.2 libraries for RS16 and the
BLAKE2 comparison verified 577/577 and 906/906. The interpreter,
native, ASan and TSan runs passed 14, 14 and 38 cases respectively in
each mode. Cold locked rebuilds reproduced 69, 580 and 909 files
including the locks. Both typed certificate readers agreed on 616
controls and accepted every released witness. These local unreviewed
builds qualify only the named packages.

### Scalar arithmetic and public examples on 2026-12-16

The [three host trials](#remaining-library-migrations) now have both
forms of example on every public function. Across the linked programs,
20 distinct previously open test assertions now replay. The programs
keep the original test bodies and expectations, with three additional
loop invariants in the BLAKE3 tests. They still have open proofs and
remain outside the services catalog.

| Module in a 0.2 caller | Previous replay | Current replay | Previously open IDs now proved | First open families |
| --- | ---: | ---: | ---: | --- |
| [Quantity](../libraries/studies/host-callers/README.md#arithmetic-checks) | 575/588 | 961/964 | 10 | Decimal spelling and atomic output |
| [RS16](../libraries/studies/host-callers/rs16/) | 496/510 | 565/574 | 5 | Chunk geometry, parity checks and reconstruction |
| [Edwards](../libraries/studies/host-callers/fields/edwards/) | 444/452 | 784/790 | 2 | Field arithmetic, point operations and encoding |
| [BLAKE3](../libraries/studies/host-callers/diagnostics/README.md#blake3-stream-checks) | 366/381 | 666/678 | 3 | Nonempty prefixes, derived keys and extended output |

To reproduce, first [export all three programs](../libraries/studies/host-callers/README.md#reproduce-the-trials)
and keep `work` set to the directory containing them. With one frozen
compiler build on Apple ARM64, run

```sh
cargo build --release --locked --offline -p kamotsu -p makotoc
study=libraries/studies/host-callers
bin=${CARGO_TARGET_DIR:-target}/release
python3 -B "$study/diagnostics/check.py" --all-regressions \
    --open-goals "$work/open.tsv" "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/diagnostics/remaining.py" --open-goals "$work/open.tsv" \
    --output "$work/remaining.md" "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/diagnostics/quantity.py" "$work/iroha_config"
python3 -B "$study/diagnostics/decimal.py" --kamotsu "$bin/kamotsu" "$work/iroha_config"
python3 -B "$study/diagnostics/controls.py" --kamotsu "$bin/kamotsu" "$work/iroha_config"
python3 -B "$study/diagnostics/blake3.py" --controls --kamotsu "$bin/kamotsu"
python3 -B "$study/fields/check.py" --package curve25519_dalek --controls \
    --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc"
python3 -B "$study/rs16/check.py" --sanitize --controls \
    --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc"
```

**Quantity.** The contracts cover scale alignment, addition, subtraction,
count multiplication and exact rendering with an untouched suffix.
Cancellation at scale 28 exposed 34 undecided checks when the model
recomputed each quotient byte. Carrying the remainder through one pass
keeps all 12 [stress cases](../libraries/studies/host-callers/diagnostics/quantity.rs)
within default limits. All 919,663 checks held. The decimal comparison
matched 6,709 input spans and 4,472 writes. Fourteen configuration edits
reopened exactly 17 obligations.

**RS16.** The separate 0.2 package contains all seven public operations,
their helpers, contracts and 14 examples. Its six test functions stay
in the linked trials. The isolated release verified 550 obligations
with empty assumption and capability ledgers and reproduced all 553
files including the lock. Each example passed in the interpreter,
checked native code, ASan and TSan. The comparison exercised all 256
dimension pairs and 1,279 masks. Nine source edits reopened the expected
proofs. The verifier rejected a zero-weight certificate with a recomputed
address. Both typed readers agreed on 616 controls and accepted all 550
certificates. This leaves the general recovery equation open.

**Edwards.** Reduction uses eight 32-bit limbs and scans all 512 input
bits. The two recovered assertions check the largest 512-bit input and
the group order squared plus two. The fixed-base product scans both
scalar halves in 128 rounds. A private [comparison binary](../libraries/studies/host-callers/fields/edwards/)
matched 1,020 scalar and curve results, 1,530 field results, 102 encoding
boundaries and 255 predicate pairs against the optional Rust reference. Thirteen
false edits reopened the intended obligations. In each linked caller,
the RFC 8032 probe matched the public key, all 64 signature bytes and
both verification results.

**BLAKE3 and public examples.** The contracts relate finalization to
the given stream state. Both original tests and 12 examples ran within
the default limits. The probe matched 48 Rust digest prefixes and 480
extended outputs. Ten edits reopened exactly 17 obligations. The other
new pairs cover Edwards scalar operations and fixed-base encoding,
Ed25519 public keys, manifest verification and epoch succession.
The roster fixture is specification-only. An executable call failed
with E0600 in both callers.

The independent [scalar](../libraries/studies/host-callers/fields/Scalar.lean)
and [field](../libraries/studies/host-callers/rs16/Field.lean) proofs
passed Lean 4.30.0 and `leanchecker`. They establish reduction and
multiply-add modulo the group order, the sign-preserving encoding fold
and the carryless product remainder modulo `0x1100b` under the modeled
digit equations. They assume correspondence with the source operations.
They leave the compiler translation, the group law, general signature
correctness and machine-code timing outside their scope. Native replay
used `makoto-linear/4` with Lean hidden and the evidence cache disabled.
The [source audit](native-proof-soundness.md) and [ARM64 inventory](arm64-qualification-inventory.md)
describe the trust boundary of the stage S0 builds.

### SM3, Keccak, BLAKE2 and transfers on 2026-12-15

Two more [compatibility libraries](../libraries/README.md#compatibility-libraries)
now pass the standalone release checks. Both keep their 0.1 interfaces
and use `makoto-linear/3`. Their 0.2 callers regenerate the same ordered
IDs and classes under `makoto-linear/4`, with different goal digests.

| Library | Replayed | Tests and examples per mode | Files reproduced including lock |
| --- | ---: | ---: | ---: |
| [SM3](../libraries/patches/sm3-20a3d1b6-proofs.patch) | 345/345 | 11 | 348 |
| [Keccak](../libraries/patches/keccak-04772bf5-proofs.patch) | 210/210 | 5 | 213 |

The interpreter, checked native code, ASan and TSan each passed all
16 cases on Apple ARM64. Both unreviewed releases verified with empty
assumption and capability ledgers and reproduced all 561 files on
cold locked rebuilds. Six false edits reopened the intended goals.
Changing a witness and recomputing its address in each release reached
arithmetic rejection. The Rust and Lean [certificate readers](../formal/lean/audit/NativeProof/evidence_read.py)
agreed on 616 controls and accepted all 555 new certificate encodings.
Together with the 18,082 earlier encodings, the [catalog runner](../libraries/studies/qualification.py)
matched **18,637** certificates to the coverage reports and receipts
of 22 exports. Dependencies count once per export.

SM3 specifies the schedule, compression, padding and final bytes after
a range update. The one-shot length bound stays at 2⁶¹ − 1 bytes. Both
execution modes in the [prefix comparison](../libraries/README.md#compatibility-libraries)
matched RustCrypto SM3 0.5.0 and Python `hashlib` at all 258 split-message
lengths. Keccak specifies all 25 lanes after the chosen final rounds.
The [linked probe](../libraries/studies/host-callers/diagnostics/README.md#stream-and-encoding-regressions)
checked all 25 supported counts on five input states in each caller.
Both invalid counts preserved every lane.

The [BLAKE2 trial](../libraries/studies/host-callers/fields/blake2/)
replayed **799/805** under each profile. All 13 entry points now have
paired examples. Both compression functions, output widths, prefix
selection and finalization of a given state have exact specifications.
Fourteen more original assertions replay than in the previous trial.
Six comparisons of streams at forks, splits and block boundaries remain
open. All ten test bodies ran through 946 assertion visits. Generated C
matched `hashlib` on 17,344 digests. The separate comparison library
keeps five fully proved tests and all 26 examples, and adds three
output-buffer adapters with six examples. It verified 833/833 goals,
passed all 37 cases in each mode and reproduced 836 files. All eight
source controls and a readdressed false witness were rejected.

The [transfer reader](../libraries/studies/host-callers/diagnostics/README.md#transfer-instructions)
now replays **518/527** in each caller. Eight more assertions replay
across quantity and fee encoding, public context and typed instruction
rejection. Nine remain open. Each export matched 71,535 probe results,
including 794 new route, context and fee decisions.

Use a frozen compiler and an empty evidence cache. The catalog and
field runners copy the executables and hide Lean and elan. The
[linked commands](../libraries/studies/host-callers/README.md#reproduce-the-trials)
regenerate the [three complete inventories](#remaining-library-migrations).
The release gate includes every original test and every required
example in the linked dependencies.

```sh
kamotsu="$PWD/target/release/kamotsu"
for name in sm3 keccak
do
    python3 -B scripts/check-services-libraries.py --kamotsu "$kamotsu" --package "$name" --sanitize
done
python3 -B libraries/studies/host-callers/fields/check.py --package blake2 --controls --sanitize \
    --kamotsu "$kamotsu" --makotoc "$PWD/target/release/makotoc"
```

This milestone changes library code and contracts, with no new proof
rules. The [source proof audit](native-proof-soundness.md) describes
the bootstrap assumptions. The [ARM64 inventory](arm64-qualification-inventory.md)
tracks machine-code qualification separately.

### Hex, HTTP, ChaCha20 and SM4 on 2026-12-15

Four more 0.1 packages now pass the [compatibility catalog](../libraries/README.md#compatibility-libraries)
checks. All four use `makoto-linear/3`. The same sources link into 0.2
consumers under `makoto-linear/4`. The checker, interpreter and proof
profiles are unchanged in this milestone.

| Package | Standalone proofs | Tests and examples per mode | Files reproduced |
| --- | ---: | ---: | ---: |
| [Hex](../libraries/patches/hex-843b01fb-proofs.patch) | 226/226 | 7 | 229 |
| [HTTP](../libraries/patches/http-9049e8e0-proofs.patch) | 189/189 | 14 | 192 |
| [ChaCha20](../libraries/patches/chacha20-5431c741-proofs.patch) | 322/322 | 8 | 325 |
| [SM4](../libraries/patches/sm4-e7db59fb-proofs.patch) | 284/284 | 6 | 287 |

On Apple ARM64, the interpreter, checked native, ASan and TSan modes
each passed all 35 cases. The verifier accepted the four local unreviewed
releases with empty assumption ledgers and rejected a readdressed false
bounds witness in each. Cold locked builds reproduced all 1,033 files
including locks. These are source proofs with the [bootstrap trust
boundary](native-proof-soundness.md). The [ARM64 inventory](arm64-qualification-inventory.md)
tracks machine-code qualification separately.

```sh
kamotsu="$PWD/target/release/kamotsu"
for name in hex http chacha20 sm4
do
    python3 -B scripts/check-services-libraries.py --kamotsu "$kamotsu" --package "$name" --sanitize
done
```

The [catalog runner](../libraries/studies/qualification.py) now compares
each reported proof rule with the certificate at the address in the
verified receipt. The proof base, ID, goal digest, translation and
rule-specific profile must match. A separate comparison of the saved
reports, receipts and evidence for all 20 entries matched **18,082**
certificates, including 3,231 under the 0.1 package profile and 14,851
under 0.2. These counts include dependencies per export. Omit
`--package` to rebuild and verify the entire catalog.

The Rust and Lean [certificate readers](../formal/lean/audit/NativeProof/evidence_read.py)
agreed on 616 encoding controls and accepted all 18,082 certificate
encodings. This checks the wire format. Source verification still
requires the matching compiler, package and artifact. With the Lean
audit modules built, pass one `--ofuda` per receipt, for example
`python3 -B formal/lean/audit/NativeProof/evidence_read.py --ofuda "$release/hex.ofuda"`.

Hex decoding now specifies the first bad digit and every completed
byte. An error preserves the destination starting at the first incomplete
pair. The proof for the original loop over all 256 bytes uses the inverse
of each digit and a one-byte round trip. HTTP proves the header-name
alphabet, lowercase conversion, value classification and exact three-digit
status parsing. The [comparison commands](../libraries/README.md#compatibility-libraries)
matched Rust on 66,568 HTTP observations in checked native mode and
66,565 with interpreter checks enabled. A separate interpreter run
matched all 66,568 outputs with dynamic contracts disabled. The checked
interpreter comparison still omits name lengths 65,534 through 65,536.

ChaCha20 models 80 quarter rounds, including the column and diagonal
index sets, then specifies either the block sum or the HChaCha20 subkey.
SM4 models the 36-word expansion and reads the round keys in forward or
reverse order. The interpreter and checked native execution each matched
RustCrypto on 320 encryptions and 320 decryptions. The interpreter reported
12,599,424 checks held and none unknown. These checks do not establish timing
properties or a general proof of the enclosing authenticated protocols.

The [client and peer](#remaining-library-migrations) also gained exact
ChainId header and label checks, compact transfer fields and tag checks,
and examples of marked hashes. The [transfer comparison](../libraries/studies/host-callers/diagnostics/README.md#transfer-instructions)
covers 70,741 cases per caller. Short fields and variants use local
transfer contracts, leaving other compact readers unchanged. Longer
length prefixes still go through the shared reader.

Across the [three trials](#remaining-library-migrations), 37 distinct
previously open IDs now replay. Another ID moved when the Hex test gained
two proof calls. The same assertion now replays at its new location.
The first open shared families are BLAKE2 test vectors, transfer input
and BLAKE3 test vectors. To reproduce these results, [export the pinned
trials](../libraries/studies/host-callers/README.md#reproduce-the-trials)
and [regenerate their diagnostic inventories](../libraries/studies/host-callers/README.md#specification-and-interpreter-diagnostics).

### Exact decimal formatting and linked examples on 2026-12-15

The [decimal writer](../libraries/patches/itoa-ff071007-proofs.patch)
now passes the [compatibility catalog](../libraries/README.md#compatibility-libraries)
gate. The same source replayed **420/420** obligations in the standalone
0.1 package under `makoto-linear/3` and in the 0.2 client under
`makoto-linear/4`. The Apple ARM64 compiler ran with Lean and elan off
the tool path and the evidence cache disabled. The interpreter, checked
native, ASan and TSan runs each passed two tests and eight examples.
Independent verification accepted the unreviewed release with an empty
assumption ledger. The cold locked build reproduced all 423 files.

Each recursive call reserves the low digit's byte and formats the
quotient within the remaining space. No byte changes before the most
significant digit fits. The proof relates division of two 64-bit limbs
to division by ten, bounds the magnitude by 39 digits and places the
sign after the digits have succeeded. The exact four public contracts
and the original test assertions remain intact. The test proofs use
decimal uniqueness and check the last digit separately for literals
outside the signed coefficient range.

```sh
kamotsu="$PWD/target/release/kamotsu"
python3 -B scripts/check-services-libraries.py --package itoa --kamotsu "$kamotsu" --sanitize
work=$(mktemp -d)
python3 -B libraries/checkout.py --export-release itoa "$work/export"
(cd "$work/export/itoa/conformance" && cargo fetch --locked)
CARGO_TARGET_DIR="$work/rust" python3 -B "$work/export/itoa/conformance/compare.py" --kamotsu "$kamotsu"
python3 -B libraries/studies/host-callers/diagnostics/arithmetic.py "$work/export"
```

The [six negative controls](../libraries/conformance/itoa/check.py)
reopened the expected goals for a wrong digit, a misplaced write, a
wrong sign, a missing carry, a nondecreasing recursive limit and a
false short-buffer assertion. Altering the weights of a bounds witness
and recomputing its address reached K0207. The two typed readers agreed
on 616 controls and accepted all 420 certificates. Both execution modes
matched all 364 Rust records. The [linked comparison](../libraries/studies/host-callers/diagnostics/boundaries.py)
checked 1,408 additional writes. The final command uses Lean 4.30.0 and
`leanchecker` to check a [separate model](../libraries/studies/host-callers/diagnostics/Decimal.lean).
Its correspondence to the pinned sources is manually reviewed.

The [linked runs](#remaining-library-migrations) compare every previous
open ID and classify each remaining item from the compiled program.
Follow the [export recipe](../libraries/studies/host-callers/README.md#reproduce-the-trials)
and [regression commands](../libraries/studies/host-callers/README.md#specification-and-interpreter-diagnostics).
The client replayed 15,743/16,049, including 818/828 in its own modules.
The configuration library replayed 10,242/10,321, including 376/389
in its own modules. The peer replayed 19,957/20,275 overall and
1,063/1,083 in its own modules. The first open families include signed query hashes,
row encodings, policy source selection and transfer instruction bytes.
All of these test obligations still gate a release.

The new roster and digest examples use pure initial-state constructors.
Each adds one refinement obligation to the configuration program.
The [field checks](../libraries/studies/host-callers/fields/README.md)
replayed 1,035/1,042 in the wide BLS consumer and 542/562 in the
wide BLAKE2 consumer. The seven BLS and 20 BLAKE2 open IDs are still
in tests. The separate BLS library with three tests omitted verified
1,030 obligations and reproduced 1,033 files. The output-buffer
BLAKE2 adapter verified 533 and reproduced 536. Both passed their
four execution modes and refused readdressed zero-weight evidence.
Run the following on Apple ARM64 with a matching compiler build.

```sh
for package in blst blake2
do
    python3 -B libraries/studies/host-callers/fields/check.py --package "$package" \
        --kamotsu "$kamotsu" --makotoc "$PWD/target/release/makotoc" --controls --sanitize
done
```

The [deployment comparison](../libraries/studies/host-callers/diagnostics/domain.py)
checked 1,463 calls, including every initial length byte under three
deployment modes. The [peer comparison](../libraries/studies/host-callers/diagnostics/peer_bytes.py)
checked 392 calls for credit prefixes, shared-secret destinations and
authenticated record bytes. Negative stream handles now fail the credit
open preflight before consuming randomness or attempting a send.
These functional comparisons do not establish constant-time execution.

### Byte libraries and client queries on 2026-12-15

The [compatibility catalog](../libraries/README.md#compatibility-libraries)
now exports four more Makoto 0.1 libraries with `--export-release`.
The frozen Apple ARM64 compiler used `makoto-linear/3`, with Lean and
elan off the tool path and the evidence cache disabled. All six rows
below passed their tests and examples in the interpreter, native, ASan
and TSan modes. Each local unreviewed release verified independently
with no assumptions and reproduced its lock and every release file
in a cold build. The last two rows use trial patches. GHASH counts
include the POLYVAL dependency.

| Export | Replayed | Cases per mode | Reproduced files |
| --- | ---: | ---: | ---: |
| `arrayvec` | 96/96 | 14 | 99 |
| `ctr` | 71/71 | 2 | 74 |
| `ed25519` | 97/97 | 10 | 100 |
| `subtle` | 66/66 | 14 | 69 |
| `polyval` | 183/183 | 12 | 186 |
| `ghash` | 253/253 | 22 | 256 |

Run these commands with a single release compiler and the pinned
libraries available. On hosts without the Apple sanitizer recipe,
omit `--sanitize` to retain interpreter, release and verifier checks.

```sh
kamotsu="$PWD/target/release/kamotsu"
for package in arrayvec ctr ed25519 subtle
do
    python3 -B scripts/check-services-libraries.py --kamotsu "$kamotsu" --package "$package" --sanitize
done
study=libraries/studies/host-callers
python3 -B "$study/check_field_hashes.py" --kamotsu "$kamotsu" --sanitize
python3 -B libraries/test_checkout.py
python3 -B "$study/test_report.py"
```

For each of the six releases the [negative check](../libraries/studies/qualification.py)
replaced one bounds proof's first row of weights with zeros in a copy.
It recomputed the evidence digest and updated the corresponding Ofuda
reference. All six reached the embedded checker and failed with
`K0207` at the selected obligation. The source controls separately
mutate the linked code and contracts. Relaxing the SM3 bound by one
byte reopens `sm3::digest#s4.assert.1`.

The [independent typed reader](../formal/lean/audit/NativeProof/evidence_read.py)
and production Rust schema agreed on 616 controls and accepted the 766
certificate entries across the six archived releases. For this maintainer
check, build the Lean audit modules and run
`python3 -B formal/lean/audit/NativeProof/evidence_read.py` with one
`--ofuda FILE` per archived release. The reader check covers wire
decoding and canonical bytes. The matching verifier checks the proof
against the regenerated source goal.

The [linked trial counts](#remaining-library-migrations) use the same
compiler under the 0.2 profile, `makoto-linear/4`. Reproduce the
[exports and coverage](../libraries/studies/host-callers/README.md#reproduce-the-trials)
first. The [interface checks](../libraries/studies/host-callers/diagnostics/README.md#byte-and-client-interfaces)
then compare byte operations, account identifiers, counter wrap,
field vectors and signed messages. The client ran all 12 local tests
and 60 examples, including failed signing, state row requests and
cleanup of idle subscriptions. The successful and rejected examples
do not exercise a live server.

**What replay establishes.** Byte comparisons specify the combined XOR
differences and the resulting choice bit. Counter contracts specify all
16 bytes. The Ed25519 wire library preserves all bits, including malformed
encodings. In the separate verification library a shifted SHA-512
challenge now propagates failure. Its client refuses a failed hash before
using the group equation. The early high-byte check is a necessary
condition on the signature scalar. The underlying verifier still performs
the remaining checks.

GHASH and POLYVAL establish key preservation, range rejection, unchanged
state on empty input and the output byte order. Their update contracts
do not yet establish the full field product. The independent check
compared 384 RustCrypto rows per library. The [soundness audit](native-proof-soundness.md)
and [ARM64 inventory](arm64-qualification-inventory.md) describe the
remaining trust assumptions. No timing guarantee follows from these runs.

**Input domain.** One-shot `sm3::digest` now requires a message of at
most 2^61 − 1 bytes. This is the largest whole-byte input with a bit
length representable in the 64-bit length field. A wider slice can
reach the original assertion under the 0.2 length model. Callers that
need a checked refusal can use the unchanged incremental API.

**First open proofs at this milestone.** The four exact public decimal
formatting contracts depended on two open helper postconditions.
The [next pass](#exact-decimal-formatting-and-linked-examples-on-2026-12-15)
proved exact digits and refusal on insufficient space, including the
original tests. The [hex lemma](../libraries/studies/host-callers/diagnostics/HexPositions.lean)
proves equivalence of input-pair and output-position indexing. The
native checker independently accepts the hex encoder and the two
decoder suffix guarantees. Six hex test assertions remain open.

### Reader boundaries and genesis on 2026-12-15

These are the earlier measurements. The [next pass](#byte-libraries-and-client-queries-on-2026-12-15)
updated the Ed25519 and decimal proof families and the compatibility catalog.

The [host trials](../libraries/studies/host-callers/) extend the data
model patch and add five dependency patches. The [linked totals](#remaining-library-migrations)
use the same frozen Apple ARM64 compiler, 0.2.0 manifests and
`makoto-linear/4` as the streaming trials. The proof rules and release
catalog are unchanged. The [checkout tests](../libraries/test_checkout.py)
compare public signatures, requirements, test bodies and example coverage
against the pinned packages.

| Modules | Previous | Current | First open work |
| --- | ---: | ---: | --- |
| Assets, block framing, chain and peer IDs | 263/319 | 585/620 | 35 test assertions including compact widths, peer key bytes and block sizes |
| Transfers, receipts, certificates and transactions | 223/289 | 483/515 | 32 test goals including executed bytes and a signature loop invariant |
| Keyed lookup and directory construction | 570/584 | 585/594 | Nine test assertions on selection, presence and storage IDs |
| Ed25519 | 34/41 | 58/61 | SHA-512 output width after the range loop and two test assertions |
| Client request builders and resource responses | 115/145 | 263/282 | 19 test goals on signed requests and response fields |
| Client decimal output | 59/68 | 82/91 | Four exact-format contracts and five test assertions |
| Peer roster, epoch and fee readers | 140/176 | 355/358 | Three test assertions on truncation, epoch geometry and policy text |

The first four rows occur in each caller. The chain label reader checks
the three possible pairs of compact length widths up to 128 bytes.
The split resource reader checks the join and both source spans before
copying. The decimal writer bounds a successful write by 40 bytes and
preserves the destination on refusal. The original recursive digit and
insufficient-capacity formulas remain in force.

The keyed readers now reject a refused BLAKE3 update and discard the
local stream. This retires five assertions that every update succeeds.
A probe sets the stream to its last block and checks refusal both
immediately and after the first byte fits. The bounds and refusal
checks do not prove hash or signature correctness.

[Export and measure all three trials](../libraries/studies/host-callers/README.md#reproduce-the-trials).
Use the same executable for each measurement and source edit. Then run
the [interpreter comparisons and mutation checks](../libraries/studies/host-callers/diagnostics/README.md#reader-boundaries-and-genesis).

```sh
diag=libraries/studies/host-callers/diagnostics
python3 -B "$diag/check.py" --all-regressions --open-goals "$work/open.tsv" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
for name in iroha iroha_p2p
do
    for probe in boundaries blocks transactions
    do
        python3 -B "$diag/$probe.py" "$work/$name"
    done
    python3 -B "$diag/controls.py" --boundaries --kamotsu target/release/kamotsu "$work/$name"
done
python3 -B "$diag/formation.py" "$work/iroha_p2p"
```

The client passed 50 original tests, 96 examples and 3,793 reference
calls. The peer passed 46 tests, 84 examples and 2,593 calls. These
counts include cases shared by both programs. Ten isolated source edits
reopened 13 specific obligations. The largest genesis
case compares the full 7,003-byte epoch frame for 31 members, its digest
and rejection with a buffer one byte short. The genesis probe raises
the maximum specification depth to 8,192 and the step limit per check
to ten million for these comparisons. Compiler defaults are unchanged.

The [independent directory and lookup comparisons](../libraries/studies/host-callers/diagnostics/README.md#record-comparisons)
matched a further 97 directories and 1,232 replies in each caller.
Every case ran with contract checking, including the 32-row batch
and the 65,536-byte initial value. The diagnostic uses higher recursion
and step limits for the CRC specification. Each program recorded
10,589,186 successful lookup checks and 1,818,015 directory checks.

### Streaming hashes and peer arithmetic on 2026-12-14

The [host trials](../libraries/studies/host-callers/) apply eleven more
patches to pinned libraries. Public signatures, public input requirements
and original tests are unchanged. The [linked totals](#remaining-library-migrations)
use the same frozen Apple ARM64 compiler and `makoto-linear/4` as the
preceding trials. The release catalog, interpreter and proof rules are
unchanged.

| Scope | Previous | Current | First open work |
| --- | ---: | ---: | --- |
| Eight modules in both callers | 378/458 | 628/671 | Three hex postconditions and 40 test assertions |
| Argon2id, ChaCha20 and Poly1305 in the peer | 364/460 | 641/647 | Six test assertions on digests, counter exhaustion and tags |
| Polynomial encoding, ML-KEM and ML-DSA in the peer | 456/547 | 641/657 | 16 test assertions on packing, key operations and signatures |
| SoraNet key and ciphertext formats in the peer | 26/40 | 78/79 | One test assertion on malformed encodings |

The SHA-3 contracts give the exact rate and output width for each
algorithm and cover rejection without mutation. The Merkle append
checks the next leaf count before changing the frontier. The SM4
wrappers bound tag access and message lengths. At this milestone the
per-digit formula in `hex::encode` and the two invalid-digit exits
in `hex::decode` were open. The [byte library pass](#byte-libraries-and-client-queries-on-2026-12-15)
closed these proof families.

The peer checks the ChaCha20 counter limit and the untouched output
suffix. The Argon2id code computes the rank using complementary high
words. The reference probe uses the original integer formula. The
lattice contracts bound polynomial offsets, transform indices and
packed widths. They do not establish general cryptographic correctness
or constant-time execution.

[Export and measure the trials](../libraries/studies/host-callers/README.md#reproduce-the-trials),
then run the [linked interpreter and source checks](../libraries/studies/host-callers/diagnostics/README.md#stream-and-encoding-regressions).

```sh
diag=libraries/studies/host-callers/diagnostics
python3 -B "$diag/check.py" --stream-regressions --open-goals "$work/streams.tsv" \
    "$work/iroha" "$work/iroha_p2p"
for name in iroha iroha_p2p
do
    python3 -B "$diag/streams.py" "$work/$name"
    python3 -B "$diag/controls.py" --streams --kamotsu target/release/kamotsu "$work/$name"
done
for probe in indices ciphers lattice
do
    python3 -B "$diag/$probe.py" "$work/iroha_p2p"
done
```

The client matched 1,638 reference calls and passed 19 original tests
and 46 examples. The peer matched 21,289 calls and passed 32 original
tests and 76 examples. The counts overlap across programs. Fourteen
edits, each changing one function, reopened 19 obligations with the
expected IDs.

One peer probe encrypts one byte in a 524,304-byte buffer. The first
byte matched and the entire suffix stayed unchanged. Five quantified
checks exhausted the default two million specification steps per check.
With ten million steps for this call only, all 470 checks held. These
results leave full peer sessions and machine-code qualification open.

### Peer credit and shared readers on 2026-12-14

The [trial overlays](../libraries/studies/host-callers/) preserve the public
signatures of the preceding 0.2 trials and all original tests in the
changed modules. The eight patches apply to pinned Git sources. The
release catalog, language, proof profile and checker are unchanged.
The [linked totals](#remaining-library-migrations) include all dependencies.

| Scope | Previous | Current | First open work |
| --- | ---: | ---: | --- |
| Bech32, I105, SM2, SM3 and secp256k1 in each caller | 439/531 | 805/818 | SM3 input limit and 12 test assertions |
| HTTP fields, status and response parser in the client | 99/141 | 303/322 | 19 test assertions on parsing and framing |
| Seven peer modules | 573/681 | 1,007/1,029 | 22 test assertions on credits, identity and session messages |

The peer offer lists the six class bounds explicitly. The fixed writer
uses four arrays of 55 bytes at the same offsets as the reader. For an
admissible offer the checked word writes fit and the complete frame can
be sealed. Invalid offers return `None`. The successful header checks
bound the class before it indexes a session array. The profile contracts
cover the eight-entry limit, sorted insertion bounds and refusal without
mutation. Exact bytes and ordering are separate runtime comparisons.

Both curve implementations now represent a field element with eight
32-bit limbs. Each multiply-add, including the incoming digit and carry,
fits in a 64-bit word. The SM3 streaming interface checks the cumulative
length before mutation. At this milestone the original assertion in
`sm3::digest` was open in the wide consumer. The [later contract](#byte-libraries-and-client-queries-on-2026-12-15)
requires a representable bit length for one-shot inputs.

To reproduce, [export and measure all three trials](../libraries/studies/host-callers/README.md#reproduce-the-trials).
Use one frozen compiler and its library build for the [interpreter and mutation checks](../libraries/studies/host-callers/diagnostics/README.md#arithmetic-checksum-http-and-peer-regressions).

```sh
diag=libraries/studies/host-callers/diagnostics
python3 -B "$diag/check.py" --shared-regressions "$work/iroha" "$work/iroha_p2p"
for name in iroha iroha_p2p
do
    python3 -B "$diag/shared.py" "$work/$name"
    python3 -B "$diag/controls.py" --shared --kamotsu target/release/kamotsu "$work/$name"
done
```

The client passed 14 original tests, 42 examples and 4,472 reference calls.
The peer passed 19 original tests, 52 examples and 2,273 reference calls.
Both accepted the two synthetic signatures and refused single-bit edits.
The peer also rejected 66 malformed offers with recomputed CRCs. Ten
source mutations reopened twelve obligations in the expected order.
These checks exercised the interpreter with public fixtures. They do
not cover live network sessions, establish machine-code properties or
authorize a release.

### Committee and transfer readers on 2026-12-14

The [host trials](../libraries/studies/host-callers/) use the frozen
[Apple ARM64 compiler](#host-contracts-and-configuration-on-2026-12-13)
and `makoto-linear/4`. Local patches to the data model, Sumeragi and
BLAKE3 preserve the public signatures and original tests. They add no
public preconditions. The release catalog and proof rules are unchanged.
The [linked totals](#remaining-library-migrations) include each caller's
other dependencies.

| Client dependency | Previous | Current | First remaining assertions |
| --- | ---: | ---: | --- |
| `epoch_boundary` | 98/125 | 206/206 | None |
| `genesis_consensus` | 123/174 | 560/567 | JSON scalar boundaries, skipped extensions and election policy |
| `qc_wire` | 131/154 | 267/268 | Full-width vote digest |
| `sumeragi` | 130/152 | 214/227 | Canonical rosters, exact bitmaps, timeout ordering and high certificates |
| `da_manifest` | 131/139 | 169/171 | Maximum layout geometry under epoch limits |
| `transfer_input` | 58/91 | 200/226 | Routes, typed legs, fee limits, quantities and parent certificates |
| `blake3` | 192/235 | 366/381 | Digest prefixes, key derivation and extended output |

Each caller replayed 1,982 of 2,046 obligations across these seven
modules, up from 863 of 1,070. All 64 remaining assertions are in the
original tests. The nine reader mutations and five BLAKE3 mutations
reopened exactly 19 obligations and preserved the ordered IDs in each
affected item.

The reader proofs bound cursor advancement, distinguish successful
field reads from failures, tie global roster lengths to key counts and
bound signer counts through the last partial byte. The BLAKE3 proof
relates the number of stacked chaining values to the population count
of completed chunks. These contracts establish the stated bounds and
postconditions. They leave general cryptographic correctness open.

After [exporting the three trials and running coverage](../libraries/studies/host-callers/README.md#reproduce-the-trials),
run the following from the workspace root.

```sh
study=libraries/studies/host-callers/diagnostics
python3 -B "$study/check.py" --consensus-regressions --open-goals "$work/callers.tsv" \
    "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/check.py" --config-regressions --open-goals "$work/config.tsv" "$work/iroha_config"
python3 -B "$study/controls.py" --consensus --kamotsu target/release/kamotsu "$work/iroha"
python3 -B "$study/blake3.py" --controls --kamotsu target/release/kamotsu
for name in iroha iroha_p2p
do
    for probe in consensus epoch genesis transfer
    do
        python3 -B "$study/$probe.py" "$work/$name"
    done
done
```

The [linked probes](../libraries/studies/host-callers/diagnostics/README.md#consensus-and-transfer-regressions)
matched 2,275 signer bitmaps, 261 roster prefixes, 354 certificates,
55 result spans and 34 framed votes per caller. The private epoch readers
matched the Rust activation, cancellation and retention fixtures. Checks
stop before BLS admission and the public `successor` operation. The same
exports passed 243 genesis JSON cases, 1,160 transfer and cursor cases,
217 amount encodings and all 65,536 UUID version and variant byte pairs.
The [BLAKE3 comparison](../libraries/studies/host-callers/diagnostics/README.md#blake3-stream-checks)
matched 48 digest prefixes and 480 extended outputs. Synthetic states
exercised all 54 carry lengths.

These are local coverage measurements and interpreter comparisons.
The [source proof trust assumptions](native-proof-soundness.md) and
[separate machine-code qualification](arm64-qualification-inventory.md)
still apply. No linked trial has a release certificate.

### Record readers and decimal arithmetic on 2026-12-14

The [host trials](../libraries/studies/host-callers/) use the same
[Apple ARM64 compiler](#host-contracts-and-configuration-on-2026-12-13)
and `makoto-linear/4`. The changes are local library patches. They
preserve the public signatures and upstream tests, add no public
preconditions and leave the release catalog unchanged. At this milestone
the client replayed 11,551 of 12,254 obligations, configuration replayed
10,240 of 10,319 and the peer replayed 15,323 of 16,296. The
[remaining migrations](#remaining-library-migrations) compare later
results against these inventories.

| Client dependency | Previous | Current | First remaining assertions |
| --- | ---: | ---: | --- |
| `version_wire` | 15/20 | 76/76 | None |
| `compact_record` | 15/16 | 78/78 | None |
| `version_diagnostic` | 31/44 | 80/84 | Four diagnostic round-trip and rejection assertions |
| `keyed_schema` | 112/195 | 350/354 | Two BLAKE3 stream updates and two storage definition vectors |
| `keyed_lookup` | 104/140 | 220/230 | Stream updates, path bits, ordered selections and an empty-tree reply |
| `quantity` | 504/519 | 575/588 | Decimal output, exact arithmetic and bare monetary wire vectors |
| `numeric_frame` | 144/149 | 192/196 | Nominal types and integer round trips |
| `edwards` | 316/325 | 444/452 | Field, point, scalar and encoding vectors |

The [reader check](../libraries/studies/host-callers/check_records.py)
assembles the complete `version_wire` and `compact_record` modules with
their original tests in a library targeting Makoto 0.2. In a local
unreviewed release, the verifier regenerated the Core and accepted
all 2,964 witnesses without search. The Ofuda lists no assumptions or
capabilities. The cold locked build reproduced 2,967 files including
the lock. All 34 tests and 200 examples passed in the interpreter and
the checked native, ASan and TSan builds. Replacing the first branch weights
for `compact_record::count#s11.overflow.1` with zeros and recomputing the
evidence address led to K0402. This release excludes the three record
modules with open assertions.

From the repository root, after the [trial exports](../libraries/studies/host-callers/README.md#reproduce-the-trials),
run the following on Apple ARM64.

```sh
study=libraries/studies/host-callers
python3 -B "$study/check_records.py" "$work/iroha" --kamotsu target/release/kamotsu --sanitize --controls
python3 -B "$study/diagnostics/check.py" --record-regressions "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/diagnostics/controls.py" --kamotsu target/release/kamotsu "$work/iroha"
python3 -B "$study/diagnostics/check.py" --config-regressions "$work/iroha_config"
python3 -B "$study/diagnostics/controls.py" --kamotsu target/release/kamotsu "$work/iroha_config"
```

Omit the export argument to `check_records.py` to use just the five
[pinned checkouts](../libraries/studies/host-callers/README.md#version-dispatch-records-and-keyed-directories).
For an archived reader release, set `package` to its `record_reader`
directory with the three dependency directories beside it. With the
Lean audit modules built, run these independent maintainer checks.

```sh
audit=formal/lean/audit/NativeProof
receipt="$package/target/release/record_reader.ofuda"
python3 -B "$audit/evidence_read.py" --ofuda "$receipt"
python3 -B "$audit/evidence_wire.py" --controls --ofuda "$receipt"
python3 -B "$audit/statement_syntax.py" --controls --package "$package" --ofuda "$receipt"
```

The Rust and Lean readers agreed on 616 controls and accepted all 2,964
certificates. The wire audit matched their canonical bytes and checked
532 controls. Reconstructing every original statement matched the
released goal, evidence and base digests. These checks supplement native
verification under the [bootstrap assumptions](native-proof-soundness.md).

The [Rust comparisons](../libraries/studies/host-callers/diagnostics/README.md#record-comparisons)
matched 97 directory cases and 1,232 lookup replies. The probes check
the complete destination, absence versus an empty value, returned
ranges and a 32-row batch. Dynamic contract checks ran on 93 directory
cases and 65 lookup cases. Large frames exceed the recursive CRC
specification's evaluation depth. Runtime comparisons leave the proof
counts unchanged.

The [arithmetic probes](../libraries/studies/host-callers/README.md#arithmetic-checks)
matched 6,709 decimal spans, 130,752 signed residue checks and 24,156
writer calls. The parser folds at most 155 input bytes into a 64-byte
magnitude. The signed frame reader computes the residue from the high
byte and the implicit sign extension. The [Edwards probe](../libraries/studies/host-callers/fields/edwards/)
checked 2,550 arithmetic results against Python integers and all 255
predicate pairs against the Rust reference. These checks do not establish
general cryptographic correctness or constant-time machine code.

The configuration diagnostic ran 98 tests and 336 examples in 26,856,082
steps with 2,708,138 checks held. All 79 open assertions occur in 33
executed test bodies. The [operator comparison](../libraries/studies/host-callers/operator/)
replayed 5,216 obligations in its private probe and matched 545 overlays
in 525 scenarios. The linked operator module retains 13 open assertions.

### Field arithmetic and streaming digests on 2026-12-14

The three [trial patches](../libraries/studies/host-callers/fields/)
use the [host contract build](#host-contracts-and-configuration-on-2026-12-13)
on Apple ARM64. No compiler, proof profile or checker changed. Each small
0.2 consumer observes the host clock to select full-width slices. Its
0.1 dependency retains every original test. These inventories have no
open safety goals. The remaining goals are assertions.

| Dependency under the 0.2 consumer | Before | After | First open families |
| --- | ---: | ---: | --- |
| BLS and SHA-2 | 838/898 | 1,034/1,041 | Seven field, extension and initialized-prefix identities |
| Edwards | 222/259 | 316/325 | Nine field, point, encoding and scalar results |
| BLAKE2 | 462/489 | 541/561 | Twenty digest, block boundary and rollback results |

BLS stores private field digits in 32 bits and keeps the public roster's
64-bit layout. It refuses to narrow a slot with high bits set. Edwards
separates the low and high parts of a full word before adding the carry.
BLAKE2 keeps the executable statements unchanged and tracks consumed
bytes through both update loops. The independent [integer model](../libraries/studies/host-callers/fields/FieldDigits.lean)
passed Lean and standalone replay. It relates the Edwards carry pass
to the ten-lane input and checks the final reduction, convolution
offsets, scalar carry and selected BLS digit operations. It assumes the
stated arithmetic equations and input domains.

Separate checked binaries ran the 24 original test bodies, evaluating
their assertions as runtime conditions. The [BLS comparison](../libraries/studies/host-callers/fields/blst/)
checked 40,762 results. The [Edwards comparison](../libraries/studies/host-callers/fields/edwards/)
matched 2,550 arithmetic results against Python and 255 predicate pairs
against the pinned Rust reference. The [BLAKE2 comparison](../libraries/studies/host-callers/fields/blake2/)
matched 17,088 digests against Python. These observations leave the
original assertions in the proof inventories.

| Isolated local release | Proofs | Cases per mode | Reproduced files |
| --- | ---: | ---: | ---: |
| BLS with SHA-2, profile 3 | 1,029/1,029 | 48 | 1,032 |
| BLAKE2 output-buffer adapter, profile 4 | 532/532 | 26 | 535 |

The BLS release keeps the implementation, four fully replayed tests,
16 examples and 28 dependency cases. The other three tests stay in the
complete trial. The BLAKE2 adapter makes three fixed-array functions
private and adds checked output buffers. It runs 26 examples separately
from the ten original tests. Both unreviewed S0 releases verified with
Lean hidden, no assumptions, axioms or capabilities and identical cold
locked rebuilds. The same cases passed in the interpreter, checked native,
ASan and TSan modes. Nine false source edits reopened the expected IDs.
Replacing a branch's weights with zeros and updating the evidence address
and Ofuda reference failed arithmetic replay for each release.

The independent readers agreed on 616 controls and accepted all 1,561
certificates. The wire audit checked 532 controls and all canonical bytes.
The statement audit matched each original proposition's goal, evidence
and base digests. For each release run `evidence_read.py` and
`evidence_wire.py --controls` with `--ofuda FILE` and
`statement_syntax.py --package PATH --ofuda FILE` in
`formal/lean/audit/NativeProof`.

After [building both tools](#library-host-effects), run the following
from the workspace root. The [study instructions](../libraries/studies/host-callers/fields/)
give the Lean commands and optional Rust comparison. Repeat the
[complete exports](../libraries/studies/host-callers/README.md#reproduce-the-trials)
for the [package release gates](#remaining-library-migrations).

```sh
bin=${CARGO_TARGET_DIR:-target}/release
python3 -B libraries/studies/host-callers/fields/check.py --controls --sanitize \
    --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc"
```

[Source audit scope](native-proof-soundness.md) ·
[ARM64 qualification](arm64-qualification-inventory.md)

### Original configuration tests on 2026-12-14

The [trial diagnostic](../libraries/studies/host-callers/diagnostics/)
regenerated all 10,076 ordered configuration obligations and checked IDs,
classes and digests against the complete report. The latest pass retained
all 9,939 earlier IDs and added 137. All additions replayed. Of the
earlier IDs, 24 changed goal digests. One previously open assertion now
replays and no ID reopened. That assertion is
`quantity::exact_arithmetic_normalizes_before_narrowing#s50.assert.1`.
It checks rejection of an operand with magnitude 10 and decimal scale 1,
which has a redundant trailing zero.

The reference interpreter ran all 98 tests and 330 examples, including
1,115,055 held checks in 9,571,156 steps with the default limits.
There were no unknown, ill-defined or unexplored checks. The 34 test
bodies containing all 83 open assertions accounted for 957,658 held
checks. All 660 goals of class `example` replayed.

The 50 additional examples cover all nine public configuration
functions, six quantity operations and ten BLAKE2 operations. The two
readers now reject malformed lengths before allocating scratch storage.
With a zero-byte budget they returned `None` on 76 malformed lengths
and reached allocation on 36 valid ones. A valid-length request still
needs 8.25 MiB, beyond the interpreter's 2 MiB default. The
[configuration baseline](../libraries/studies/host-callers/diagnostics/configuration.json)
tracks every open assertion and every missing pair. Eight source
controls each reopened the expected postcondition with K0201.

The separate [arithmetic probe](../libraries/studies/host-callers/check_primitives.py)
replayed 4,545/4,545 goals on profile 4. It ran 14 upstream tests with
47 assertion sites as executable conditions. Altering the polynomial,
frame length or monetary byte failed the expected test. This binary
keeps all public quantity functions, adds three case selectors and
retains the production bodies of all five packages.
The 34 open assertions about quantities, numeric frames and RS16
remain open in the complete trials.

The [operator probe](../libraries/studies/host-callers/operator/)
replayed 5,115/5,115 obligations and matched 545 overlays across 525
scenarios covering all 17 issue classes. It rejected 17 changed result
fields and five malformed driver inputs. The probe keeps Edwards and
policy defaults private. It executes all 14 operator conditions as
runtime checks. The 13 open assertions still need a loop invariant and
postcondition connecting the scanned TOML prefix to the changed settings,
duplicate mask and first policy issue.

Start with the [three exports and reports](../libraries/studies/host-callers/README.md#reproduce-the-trials).
Use the same source revision for the compiler and diagnostic.

```sh
study=libraries/studies/host-callers
python3 -B "$study/diagnostics/check.py" "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/diagnostics/check.py" --config-regressions "$work/iroha_config"
python3 -B "$study/diagnostics/controls.py" --kamotsu "${CARGO_TARGET_DIR:-target}/release/kamotsu" \
    "$work/iroha_config"
python3 -B "$study/check_primitives.py" --kamotsu "${CARGO_TARGET_DIR:-target}/release/kamotsu" \
    "$work/iroha_config"
python3 -B "$study/operator/check.py" --kamotsu "${CARGO_TARGET_DIR:-target}/release/kamotsu" \
    "$work/iroha_config"
```

### Signed lengths and erasure coding on 2026-12-13

These Apple ARM64 runs used the [host contract build](#host-contracts-and-configuration-on-2026-12-13),
with Lean and elan outside the release path. The compiler, rules, wire format
and embedded checker were unchanged. The local S0 releases used
`--unreviewed`. Neither receipt carries assumptions, axioms or host capabilities.
Both locked rebuilds reproduced every file including the lock.

| Scope | Native proofs | Cases per mode | Reproduced files |
| --- | ---: | ---: | ---: |
| [Big integers](../libraries/patches/num_bigint-2f05292f-proofs.patch) on profile 3 | 531/531 | 23 | 534 |
| [Isolated RS16](../libraries/studies/host-callers/rs16/) on profile 4 | 486/486 | 14 | 489 |

Cases passed in the interpreter, checked native, ASan and TSan modes.
Both independent typed readers accepted all 1,017 certificates and
agreed on 616 controls. The wire audit matched all canonical bytes and
checked 532 controls. The statement audit reconstructed the original
propositions and matched their goal, evidence and base digests.

**Why the 0.2 consumer matters.** A 0.2 manifest with an empty main
kept the [older slice bound](../crates/ukehi/src/profile.rs). It replayed
518/518, but adding a clock observation selected the full machine-word
domain and reproduced the three open `signed_le::encoded_len` additions
from the configuration trial. A magnitude with `usize::MAX` significant
bytes can need one extra sign byte. The length function now returns zero
if the exact mathematical length is unrepresentable. The value zero
itself still needs one byte. The writer rejects an unrepresentable
length without touching the output. Both profiles now replay the same
531 IDs and classes. The linked harness generates proofs without executing
a clock read.

The [wide slice regression](../libraries/conformance/num_bigint/check.py)
checks two false edits. Assuming every slice is shorter than the maximum
and removing the writer's zero check both pass under the old bound.
Each reopens its expected obligation in the 0.2 consumer. The separate
arithmetic controls rejected eleven source mutations and a readdressed
zero-weight division witness. The generated Rust comparison driver
replayed 609/609 and matched 792 vectors against vendored `num-bigint`
0.5.1. The [writer study](../libraries/studies/host-callers/README.md#arithmetic-checks)
replayed 799/799 and matched 24,156 calls including failures and untouched
buffer bytes across the two revisions.

**RS16 scope.** The isolated release includes the implementation and
the 14 public examples. The three caller trials also keep all six
upstream tests. The first open family in this module is 14 assertions
about codeword recovery, rejection, terminal ranges and field arithmetic.
The independent integer and bit-vector [model](../libraries/studies/host-callers/rs16/Rs16Geometry.lean)
passed Lean and standalone replay. It covers the displayed arithmetic
equations and doubling step. It does not prove the extraction from Core
or the full recovery algorithm. The [comparison](../libraries/studies/host-callers/rs16/README.md)
checked 3,053 shapes, 9,478 ranges, five Rust vectors, 190 compact masks,
320 wide mask cases and 364 surplus-row corruptions. Four incorrect
arithmetic edits reopened their expected goals.

After building both tools with the [release settings](#library-host-effects),
run the following from the workspace root. The [compatibility instructions](../libraries/README.md#compatibility-libraries)
cover the Rust comparison. Use the [three trial commands](../libraries/studies/host-callers/README.md#reproduce-the-trials)
for the [remaining library migrations](#remaining-library-migrations).

```sh
bin=${CARGO_TARGET_DIR:-target}/release
python3 -B scripts/check-services-libraries.py --kamotsu "$bin/kamotsu" --package num_bigint --sanitize
python3 -B libraries/studies/host-callers/writers/check.py --makotoc "$bin/makotoc"
python3 -B libraries/studies/host-callers/rs16/check.py --controls --sanitize \
    --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc"
```

[Source audit scope](native-proof-soundness.md) ·
[ARM64 qualification](arm64-qualification-inventory.md)

### Host contracts and configuration on 2026-12-13

The latest Apple ARM64 run used this frozen compiler build fingerprint
for the [host contract fixture](#deterministic-host-results), both
[configuration releases](#configuration-reader) and the
[remaining host callers](#remaining-library-migrations).

```text
780a5436beb9c1e33cabf25711a80cc35d02149af575c05411e2886474ca17d7
```

All 15 translator regressions and both opt-in signed Norito tests
passed. The 20-package comparison preserved all 9,185 ordered IDs,
classes, digests and replay outcomes, including all 317 obligations
from the seven acceptance fixtures and 2,804 from pinned Norito.
The [release settings](#local-results-on-2026-12-13) and the extra
front-end setting under [library host effects](#library-host-effects)
describe the build. Release and verification ran with Lean hidden.
The warning-denied workspace build and tests passed with **2,124
passed, zero failed and 138 ignored**. The two opt-in Norito results
are separate.

The full `bash formal/lean/check.sh` audit passed with Lean 4.30.0.
It checked 624 theorem declarations across 12 test modules, all nine
opaque host observations and the source token restrictions. Across
16 reference programs, 140 goals closed automatically and the 20
expected open goals stayed open. These are separate from the native
release inventories.

### Long integer buffers on 2026-12-13

The [closed evaluator](../crates/ukehi/src/ground/sparse.rs) can preserve
up to 64 distinct changes to a long integer replicate. A record field's
element guard checks the fill and each change. A literal upper bound must
equal the concrete length. On Apple ARM64 the following frozen S0 build
replayed the six-goal [buffer regression](../crates/kamotsu/tests/native_proofs.rs)
with Lean hidden.

```text
c3180d905c64992086d6de54f2f7b79631cdb2033101af635181a5527c849e77
```

The previous evaluator left the final assertion open (5/6). The goal
digest was unchanged. The updated evaluator used `computed` with the
existing sequence operations and profile. The library verified and
rebuilt under its lock. A changed expected byte and an extra evidence
branch with recomputed digests both failed. All 27 ground tests and
15 translator regressions passed. The 20-package comparison preserved
all 9,185 ordered IDs, classes, digests and replay results, including
317 goals from the seven acceptance fixtures and 2,804 from pinned
Norito. Both signed Norito regressions passed. The warning-denied
workspace run with this build reported **2,121 passed, 138 ignored**.
The opt-in regressions are counted separately.

```bash
cargo test --release --locked --offline -p ukehi --lib ground
cargo test --release --locked --offline -p kamotsu --test native_proofs large_array_writes
cargo test --release --locked --offline -p kamotsu --lib native_proof::lower::tests
cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored
python3 -B formal/lean/audit/NativeProof/ground_source.py --mutations
python3 -B formal/lean/audit/NativeProof/raw_ground.py --cases
cd formal/lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/audit/NativeProof/SparseValues.olean audit/NativeProof/SparseValues.lean
lake env leanchecker audit.NativeProof.SparseValues
```

The standalone Lean commands use built audit dependencies. Both
[SparseValues](../formal/lean/audit/NativeProof/SparseValues.lean) and the
[axiom inventory](../formal/lean/audit/NativeProof/Axioms.lean) compiled
and passed standalone replay. The mathematical proof covers a finite
lookup model under explicit storage conditions. The first open transfer
is from the Rust storage, cache and projection code to that model.
[Audit scope](native-proof-soundness.md) ·
[ARM64 qualification](arm64-qualification-inventory.md)

### Local results on 2026-12-13

The Apple ARM64 build with the parser and release reporting fixes is
`f2d780c0afa66f67348f1f6f8fc82a0ba823057a1536c8d0ca5db2bdbe065017`.
This stage S0 rehearsal used one immutable compiler with Lean hidden.
The seven services matched the table below, **4,220/4,220 verified and
4,241 files reproduced**. The services, standalone text and collections
libraries and history fixture retained every ordered ID, class, goal
digest and replay outcome from `da37eb23…bb8efd20`. Their Core and
artifact bytes matched across builds. The toolchain identity, replay
base and evidence references changed. Adding the separately exported
`zeroize` library brought the independent wire and typed reader checks
to 6,058 certificates across eleven archives. Both typed readers agreed
on 571 controls. The statement observer regenerated all 6,058 goals.
These counts include linked obligations in each package.

The warning-denied workspace build and test run passed **2,110 tests**
with 136 ignored. Two earlier failures are covered by regressions.
The parser now requires a body on an inherent `spec fn view` and
refuses unsupported inherent spec functions. Library verification
refuses an unsigned rehearsal at step 6 unless the operator explicitly
selects it. An opt-in Lean test also distinguished source-only replay
from acceptance. Both signed Norito regressions passed and all 3,672
earlier comparison records matched. The full Lean check passed, with
140 automatic proofs and 20 expected open goals in the 160-goal corpus.
Both preludes, the two host observations present in that build and the token controls passed.

The 42 regular acceptance tests and 18 host tests all passed, including
the 16 seeds, sanitizers and allocation faults. All 19 standard library
checks, 54 source fixtures, ten Core controls and both S2-22 tests
passed. All eight certificate tests passed with a 0.1 reader built
from `ec4600f0cdac72db1893c2773b3d771ed5af1bd9a08be8c5cce2e7dd32fb9b67`.
That reader refused the newer fields at step 1 with O0603. All three
[wording checks](../crates/kamotsu/tests/services_wording.rs) passed.
They check the trusted components, distinguish total and partial entry
points and withhold the acceptance message on a policy refusal.

To reproduce the workspace run, use a fresh target directory and the
same release settings. For the opt-in tests supply the matching native
tools, a separate 0.1 reader in `KAMOTSU_01` and the pinned Git objects.

```bash
export RUSTFLAGS=-Dwarnings RUST_MIN_STACK=16777216 CARGO_PROFILE_RELEASE_CODEGEN_UNITS=64
export CARGO_TARGET_DIR=$(mktemp -d) KAMOTSU_JOBS=5 RUST_TEST_THREADS=4
flags=(--release --locked --offline --config 'profile.release.package.kamotsu.opt-level=1' --config 'profile.release.package.ukehi.opt-level=1')
cargo build "${flags[@]}" --workspace
cargo test "${flags[@]}" --workspace --no-fail-fast
cargo test "${flags[@]}" -p kamotsu --test services_acceptance --test services_std --test services_soundness -- --ignored
cargo test "${flags[@]}" -p kamotsu --test services_gate --test services_wording -- --include-ignored
cargo test "${flags[@]}" -p kamotsu --test native_proofs signed_norito -- --ignored
bash formal/lean/check.sh
```

On Apple ARM64, the [runtime suite](../crates/makoto-cgen/tests/runtime/run.sh)
passed in plain, ASan with UBSan, and TSan builds in both thread and
four-worker task mode. Run `MAKOTO_BLST_PREFIX="$prefix" bash crates/makoto-cgen/tests/runtime/run.sh`
with blst headers under `include` and the archive under `lib`. This run
used blst 0.3.17. The eleven BLS cases include two known answers, repeated
calls, bad lengths, invalid scalars and output windows. Without blst the
suite explicitly reports the omission. Linux compilation with NDK headers
only checks compilation. See [Linux services](#linux-services) for the
remaining release runs.

#### Library host effects

Exporting all 76 revisions from [the catalog](../libraries/sources.toml)
with `libraries/checkout.py`'s `export_package` checked each upstream
digest. A scan of the implementation files under each `src/` found
95 direct `os_*` calls across eight packages. This inventory excludes
conformance drivers. It does not establish transitive effect closure.

All eight direct callers, the pure TOML reader and the intermediate
configuration library have [services exports](../libraries/README.md#exporting-a-services-library).
The [linked services check](#linked-services-catalog-on-2026-12-17) covers
the final two callers and configuration. The earlier seven exports follow.
The 0.1 exports retain their original APIs. The first five libraries in
the table used Apple ARM64 build
`451a982898dace04b88df540c56e66b6ec45e1148f712d54c999bb3b5238c14e`
for **2,772/2,772 obligations**. The [configuration reader](#configuration-reader) and TOML
together contributed **12,079/12,079**.
All seven verified independently with Lean hidden and empty assumption
ledgers. The library check compares the package, source tree, profile,
ordered goals and exact granted and used capabilities. The locked
rebuilds from empty targets reproduced **14,872
files** including locks. These were local `--unreviewed` rehearsals.
Specification approval remains separate.

| Library | Replayed | Cases | Files including lock | Scope |
| --- | ---: | ---: | ---: | --- |
| `zeroize` | 9 | 3 | 12 | Clears the supplied bytes. The Rust comparison covers 16 guarded buffers and a 32-store last-use probe. |
| `getrandom` | 100 | 12 | 103 | Empty buffers, little-endian word assembly and negative OS status propagation. The 0.2 word APIs expose errors via `Result`. |
| `tempfile` | 136 | 11 | 139 | Rejects malformed path and data lengths, embedded NULs and identical path buffers. The library requires only `fs`. |
| `iroha_observer_store` | 919 | 53 | 922 | Covers 25 public functions with paired examples, including inactive records, bounded paths and frames, and decimal height names through `u64::MAX`. |
| `tungstenite` | 1,608 | 46 | 1,611 | TCP stream deadlines, frame lengths, response parsing and the challenge calculation. Includes 579 local obligations and 1,029 from four dependencies. |
| `toml` | 5,405 | 227 | 5,408 | A pure reader for the bounded configuration grammar. Includes 2,595 local obligations and 2,810 from the linked Norito export. |
| `iroha_config_base` | 6,674 | 250 | 6,677 | Includes the TOML closure, 852 address, 283 source graph and 134 tagged literal obligations. The verifier policy grants only `fs`. |

The [pinned compatibility libraries](../libraries/README.md#compatibility-libraries)
also passed standalone verification and a cold locked rebuild under
`makoto-linear/3`. The 0.1 proof totals were 290 for SHA-1, 334 for
Base64, 305 for UTF-8 and 531 for the [big integer library](#signed-lengths-and-erasure-coding-on-2026-12-13).
The WebSocket application rechecks the first three libraries under the
0.2 interpretation. The wide slice harness checks the fourth. Counts across
packages include linked obligations in each program.

Use Python 3.11 or newer with the library pins checked out. To reproduce
the compiler build, use the [release settings](#local-results-on-2026-12-13)
in a fresh target and add the front-end setting below.

```bash
cargo build "${flags[@]}" --config 'profile.release.package.makoto-front.opt-level=1' -p kamotsu
python3 -B libraries/test_checkout.py
python3 -B scripts/check-services-libraries.py --kamotsu "$CARGO_TARGET_DIR/release/kamotsu" --standalone --sanitize
python3 -B libraries/conformance/base64/compare.py --kamotsu "$CARGO_TARGET_DIR/release/kamotsu"
```

The [script](../scripts/check-services-libraries.py) checks the ordered
obligation IDs, classes and goal hashes in each Ofuda against fresh
coverage. It requires every expected case in every requested execution
mode. On Apple ARM64 all 650 cases across the original eleven exports passed in
the interpreter, native, ASan and TSan runs. The [four newer compatibility
libraries](#byte-libraries-and-client-queries-on-2026-12-15) add 40 cases per mode. Use `--native` for the
plain native comparison alone. The two Linux jobs request that mode
and the Base64 comparison. Results on those hosts remain open.
Reversing the observer store's 25
forbidden outcomes in a copy reopened exactly 25 example goals.

The observer store conformance driver replayed 966/966 obligations
including the linked library. Its native run exercised interrupted
publication, replay, writer contention, malformed histories and large
records with 32 MiB of frames and a 16 MiB body. The source proofs
cover the declared contracts. These host scenarios test behavior that
also depends on the OS and filesystem.

The WebSocket loopback driver proved 1,630/1,630 goals and passed 14
native cases. It tests 128 versus 129 fields, a 16,384 versus 16,385
byte handshake, duplicate fields, subprotocol and challenge rejection,
masking, fragmentation, PING and close. The TCP checks do not cover TLS.
Accepting a duplicate header, dropping a required upgrade bit, changing the
challenge GUID or removing the send length guard each reopened a proof.
Reversing the four forbidden examples reopened only those examples.

The [Base64 probes](../libraries/conformance/base64/README.md) compared
306,305 codec calls and 90,214 length results to Python, including short
buffers, malformed padding and overflow. Two Rust SHA-1 versions (0.10.7
and 0.11.0) matched the Makoto interpreter and checked executable on all
11 inputs. To repeat that comparison follow the exported SHA-1 README.
Changing the schedule rotation reopened the compression invariant.
Changing the digest of the empty input reopened a known-answer assertion.

The separate temporary file driver proved 160/160 obligations. All 15
comparisons against Rust tempfile 3.27.0 passed, including a 32 MiB input.
The eight-writer race left one successful publication. The 11 library
cases agreed across the interpreter, native, ASan and TSan runs. Changing
the NUL guard, name check, length check or loop progress reopened a proof.
The default operator policy refused the file grant. The 0.2 random library
was also exercised against Rust getrandom 0.2.17, 0.3.4 and 0.4.4.
Those comparisons check API outcomes and buffer boundaries. They cannot
establish the quality of OS entropy.

#### Host contracts and mixed-profile dependencies

The [embedded declarations](../std/intrinsics.spec.mkt) now cover all 12
file operations, all five TLS operations and the ML-DSA-65 verification
status. These 18 records use the existing H1–H3 interpretation. The
[range and window tests](../crates/kamotsu/tests/fixtures/services_gate/host_contracts.mkt)
replayed 18 obligations. The [file test](../crates/kamotsu/tests/fixtures/services_gate/files.mkt)
replayed eight, independently verified and returned success after writing
and reading a single byte. Three false claims stayed open, covering
guaranteed creation, a full write and the value read. Reproduce with
`cargo test --release --locked --offline -p kamotsu --test services_gate -- --include-ignored --skip a_02_certificate_given_to_a_01_reader`.

Across the original eight libraries and this file example, the independent wire
and typed readers checked 3,709 certificates in nine Ofuda. The typed
readers agreed on 571 controls. Reproduce with `evidence_wire.py` and
`evidence_read.py` in `formal/lean/audit/NativeProof`, repeating
`--ofuda FILE` for each release. The independent statement printer
reconstructed all 3,709 statements and matched the released goal,
evidence and base digests. Run `statement_syntax.py --controls` and
then `statement_syntax.py --package PATH --ofuda FILE` on each package
using the matching Rust observer. The production verifier separately
rejected an altered contract at step 4 and rehashed malformed evidence
at step 5. The 0.1 reader rejected a 0.2 Ofuda at step 1.

The host build matched **9,185** ordered comparison records against the
previous local run (`f2d780c0…be065017`). These cover the seven 0.1 fixtures
(317), pinned upstream Norito (2,804), the seven services (4,220),
settlement (6), history (6), standalone collections (1,617), text (206)
and zeroize (9). Compare `proof-coverage --report FILE` by ID, class,
goal digest and replay result in order. Both signed Norito regressions
passed, including the patched 2,810-goal revision. All 11 certificate
tests, both S2-22 tests, both linked-operation tests and the three
wording checks passed with the frozen compiler.

With the same front-end setting added to the workspace build and test
commands above, the warning-denied build passed and the tests reported
**2,115 passed, 138 ignored**. The separate library-only run reported
1,141 passed and nine ignored. With `--include-ignored`, all 61 tests
in `services_acceptance`, 54 in `services_soundness` and 19 in
`services_std` passed. These counts overlap.

The [world fixture](../crates/kamotsu/tests/fixtures/services_gate/world.mkt)
compares clock, random, argument and environment observations in fresh
native processes. An invalid random request consumes nothing. A short
stream stops the comparison with status 3. The deadline check uses a
fixed scheduler to distinguish a timer expiration from a permit or
cancellation. Run `cargo test --release --locked --offline -p makoto-cgen --lib world_waits`.
Test inputs are only emitted for checked test suites.

The [C runtime test](../crates/makoto-cgen/tests/runtime/world_inputs.c)
uses the actual scheduler and fixed input tables. It checks the clock
after sleep, a permit, a timed park, an already expired deadline and
sticky cancellation. It also checks binary arguments, random-stream
position, short environment buffers and the snapshot size. The focused
Apple ARM64 runs passed plain, ASan with UBSan, and TSan. Both Debian
Linux guests passed with musl and mimalloc. To repeat, run the runtime
suite above on Apple ARM64 or `bash crates/makoto-cgen/tests/runtime/linux-musl.sh`
on Linux. The guest runs used cross-compiled static C harnesses. The
complete compiler runs and the Linux library comparisons remain open.

#### Deterministic host results

The [embedded declarations](../std/intrinsics.spec.mkt) cover 50 of the
51 host operations including both TLS server modes. The built-in wipe rule
covers the last operation.
The seven new H4 records specify successful output sizes and the precise
input tuple for X25519 shared secrets, both ML-KEM operations, both ChaCha
operations, Argon2id and BLS signing. See the [trusted assumptions](native-proof-soundness.md#deterministic-service-results).
Their separate `makoto-linear/4-crypto-equality/1` interpretation checks
the original conditional equations and both full-buffer write guards.

```bash
cargo test --release --locked --offline -p makoto-front --lib intrinsics
cargo test --release --locked --offline -p kamotsu --lib host_equality
cargo test --release --locked --offline -p kamotsu --test native_proofs h4_library
```

The declaration tests reject changed symbols, reordered or missing inputs,
wrong widths and dropped guards. The proof tests exercise each of the
seven operations, changing one input, dropping either success condition
and leaving one byte beyond the end of each write. For the independent
selector and the typed readers run `evidence_decoder.py`,
`evidence_wire.py --controls` and `evidence_read.py` under
`formal/lean/audit/NativeProof`. The [Lean congruence check](../formal/lean/audit/NativeProof/HostCongruence.lean)
proves the tuple argument given the original host equations.

The [portable library](../crates/kamotsu/tests/fixtures/h4_contracts/)
replayed 94/94 obligations. The independent printer matched all 94
statements. The wire and typed readers accepted all 94 certificates,
including nine prepared witnesses. Verification and the locked rebuild
reproduced all 97 files including the lock. The tests refused 21 false
assertions, a missing preparation flag and a rehashed BLS witness with
zero weights. The proof relies on the stated successful host equations.
The C runtime and cryptographic provider remain trusted.

A [linked module test](../crates/kamotsu/tests/linked_operations.rs)
checks 0.1 declarations and recursion under a 0.2 consumer. The linker
uses the owning manifest to resolve legacy names. A service can refer to
`payload::capacity` while `capacity(v)` remains the vector operation.
Run `cargo test --release --locked --offline -p kamotsu --test linked_operations --test services_digests`.

#### Configuration reader

The [configuration study](../libraries/studies/configuration/) uses the
same five pinned repositories and patches as `--export-services iroha_config_base`.
To repeat it with Lean hidden, run

```bash
python3 -B libraries/studies/configuration/check.py --kamotsu target/release/kamotsu --require-complete --controls
python3 -B libraries/studies/configuration/vectors.py --kamotsu target/release/kamotsu
bash libraries/studies/configuration/diagnostics.sh
python3 -B scripts/check-services-libraries.py --package toml --sanitize
python3 -B scripts/check-services-libraries.py --package iroha_config_base --sanitize
```

The checker compares the ordered IDs, classes and goal hashes as well
as admission, replay and the source tree. The [recorded inventory](../libraries/studies/configuration/expected.json)
has **6,674/6,674** and zero open obligations. The independent wire and
typed readers checked all 12,079 certificates in the two releases and
the typed readers agreed on 616 controls. Use `evidence_wire.py` and
`evidence_read.py` with `--ofuda FILE` for each archive. The independent
printer reconstructed all 12,079 original statements and matched their
released goal, evidence and base digests. Repeat with `statement_syntax.py
--package PATH --ofuda FILE` from the same audit directory. The two
packages overlap, so these are certificate counts across the releases.

| Milestone | Replayed | First remaining assertions |
| --- | ---: | --- |
| Earlier reader after cursor and conversion fixes | 3,437/3,476 | Address rendering and TOML cursor behavior |
| Original eight tests after adding contracts | 4,627/4,654 | IPv6, multiline arrays, field paths and namespaces |
| Address normalization and multiline values | 5,721/5,739 | Ten field paths and eight namespace assertions |
| Decoded keys, absolute spans, EOF and errors | 5,959/5,967 | Eight namespace assertions |
| Siblings and inline duplicate refusal | 6,075/6,083 | Ownership across dotted paths and rows |
| Full document traversal and row binding | 6,523/6,523 | None |
| Initial catalog inputs for both 0.2 exports | 6,526/6,526 | Conditional inline key model |
| All inline key components | 6,674/6,674 | None |

All 27 originally open IDs now replay, including all eight assertions
in `namespaces_and_array_tables`. The eight original test bodies stayed
unchanged. Two new tests cover sibling keys and dotted collisions.
Fourteen separate edits to accepted items reopened proofs. They
include retaining a previous row's children, accepting a duplicate,
misclassifying EOF and permitting a collision with a sealed table.
The address probe also matched 24,196 independent renderings.

The TOML conformance executable replayed 5,446/5,446. Its checked
native output matched the Rust TOML parser on 1,403 queries and
the reader's limits and exclusions on another 157. These include 192
cases with inline keys of three to 31 components. Another 456 cases
checked both parsers against their own path limits. Makoto accepted
74 that Rust refused and Rust accepted 36 that Makoto refused. These
were the expected differences between the 512-byte decoded path
boundary and the pinned Rust parser's 80-component boundary.
All 2,016 queries were distinct. The
[vector runner](../libraries/studies/configuration/vectors.py) needs
the locked Rust dependencies in the local Cargo cache.
The source graph conformance executable replayed 6,684/6,684 and
agreed with Iroha's Rust reader on 17 path orders and 17 refusals.
Follow the exported READMEs for the differential drivers. Run them in
disposable exports with their own manifests. A library's effect ceiling
does not include the extra inputs and outputs of these drivers.

The earlier inline specification could leave the outcome unspecified for
keys with more than two components. The scanner now traverses every
component before resuming the enclosing value. Its proof consumes up to
2,049 steps per transition. All 2,595 reader obligations replay, including
2,398 shared IDs and 197 additions. The rewrite retired 49 older IDs.
The separate probe replays four assertions for deep siblings, duplicates,
prefix conflicts and leaf collisions. Reversing the duplicate claim
reopened only `shared_deep_prefixes#s11.assert.1`.

Evaluating the key decoder at ordinary value tokens exhausted the
interpreter's specification budget 41 times. The final contract evaluates
it only when scanning a key. The limit stayed fixed. Diagnostics recorded
139,756 checks held for TOML and 146,625 for the configuration package,
with no failed, unknown or ill-defined checks and no unexplored ghost
branches. The packages overlap. Both runs also matched every case in
checked native, ASan and TSan builds. The [budget regression](../libraries/studies/configuration/diagnostics.rs)
rejected the preceding contract with 41 unknowns on
`multiline_arrays_and_value_spans` at the same two-million-step limit.

#### Remaining library migrations

The [trial exports](../libraries/studies/host-callers/) cover two direct
callers and their intermediate configuration library. The table below
measures the historical `--original` modular obligations under `makoto-linear/4`.
The [strengthened default](#linked-modular-contracts-on-2026-12-17) has
zero open source obligations in all three closures. The
[closed-test qualification](#linked-closed-tests-on-2026-12-17) measures
the new profile separately. The [catalog](#linked-services-catalog-on-2026-12-17)
uses only the strengthened modular closures. The
first column of counts includes every linked module. The second counts
only modules declared by the root.

| Trial | Replayed with dependencies | Replayed in root | First open families in root |
| --- | ---: | ---: | --- |
| `iroha` | 20,907/21,051 | 966/973 | Signed payload hash, row and batch encoding, maximum height path |
| `iroha_config` | 12,034/12,066 | 376/389 | Policy source classification, inline and nested tables, inherited sources and operator controls |
| `iroha_p2p` | 24,789/24,957 | 1,101/1,116 | Credit authority vectors, offer geometry, profiles, session identity and ciphertext decisions |

Use the [export and coverage commands](../libraries/studies/host-callers/README.md#reproduce-the-trials).
The report recomputes each linked source digest. Use `--previous FILE`
and `--open-changes NEW.tsv` to list the IDs entering and leaving the
open set. The [arithmetic and BLAKE2 trial](#linked-arithmetic-and-blake2-on-2026-12-16)
uses the [committee and reader trial](#committee-certificates-and-streamed-blocks-on-2026-12-16)
as its baseline.

| Trial | Open before | Open now | Previously open IDs now replayed | IDs retired while open | New open IDs |
| --- | ---: | ---: | ---: | ---: | ---: |
| `iroha` | 154 | 144 | 5 | 5 | 0 |
| `iroha_config` | 42 | 32 | 5 | 5 | 0 |
| `iroha_p2p` | 178 | 168 | 5 | 5 | 0 |

Each export added 539 IDs and retired 52. No previously proved ID
reopened. All retained IDs kept their class and changed their goal
digest. Five previously open IDs disappeared and two were reused by
intermediate proof steps. Matching the executable statements confirms
that all seven moved assertions replay, along with three that stayed
in place.

The [source report](../libraries/studies/host-callers/README.md#specification-and-interpreter-diagnostics)
classifies every remaining obligation as a test assertion. All count
toward release. The client and peer share 115 open IDs with different
goal digests. All three programs share 19 open IDs. Counting each
ID once leaves **197** open.

Large groups shared by the client and peer include `blake3` (12),
`sha3` (9) and `transfer_input` (9). The checker reports an omitted
premise with an unsupported nested quantifier for 44 client, 53 peer and
2 configuration obligations. An assertion may need several other
facts in addition to that premise.

On Linux x86_64 the [operator probe](../libraries/studies/host-callers/operator/)
replayed 5,217/5,217 obligations with the pinned BLS `initial_roster`
specification. It matched 545 overlays in 525 scenarios. The probe
executes the original test conditions at runtime. The full configuration
trial still has 13 open operator assertions. To reproduce the probe
against a fresh [configuration export](../libraries/studies/host-callers/README.md#reproduce-the-trials), run

```sh
python3 -B libraries/studies/host-callers/operator/check.py \
    --kamotsu target/release/kamotsu "$work/iroha_config"
```

**Public examples.** The [specification diagnostic](../libraries/studies/host-callers/diagnostics/)
found both forms of example for all 417 client, 439 peer and 171
configuration functions. These counts include shared dependencies in
each export. The current and preceding trials both have zero missing pairs.
The regressions pin each public function count and allow no missing
examples.

The [client](../libraries/studies/host-callers/diagnostics/linked-iroha.json)
and [peer](../libraries/studies/host-callers/diagnostics/linked-iroha_p2p.json)
inventories extend the scoped regressions to every linked module.
Run `check.py --all-regressions` on all three exports to check the
ordered ID and class inventories and reject any new proof or example
gap. Use `--require-complete` to reject the remaining ones.

The client uses stream operations after connecting. Each request and
response share a 120-second deadline after connection and any TLS
handshake. The scratch allocation still requires `io`. The earlier
client migration closed three IDs and added 18 obligations with no
retired or reopened IDs. All 10,341 shared goal digests changed.
An isolated parser extracted from that trial matched 32,605 inputs,
replayed 242 obligations, verified and reproduced its locked release.
Selected items in the HTTP, query, authority, state rows and block
stream drivers replayed all 199 obligations in their main modules.
This exercise used no live network.

The peer now separates files from streams. Its trial API takes a
caller-supplied absolute deadline in steady-clock milliseconds as the
first argument to `soranet_session::connect` and
`credit_session::{open, send, receive}`. The intermediate library
uses the 0.2 configuration reader and wipe operation. The BLS signing
contract allows goal generation for the production session.

In the configuration export, `handshake_config` replayed 41/41 and
`nexus_baseline` replayed 126/126.
The [network identity probe](../libraries/studies/host-callers/README.md#network-identity-checks)
replayed 213/213 including nine assertions. Each additional input passes
CRC validation before the network ID parser checks its ASCII digits and
marker bit. The 13 remaining root assertions are in `operator_profile`.
The [configuration diagnostic](../libraries/studies/host-callers/diagnostics/README.md#configuration-execution)
ran 98 tests and 348 examples, including the 17 tests containing the 32
open assertions. The dependencies account for seven in `rs16`, seven
in `bls_min_pk`, four in `edwards` and one in `blake2`.
No arithmetic, bounds or shift checks remain open in this export.
All nine public configuration
functions meet the example requirements.

From the earlier services qualification directory, run
`python3 -B studies/probe.py` for the separate scalar decoder
experiment on Apple ARM64. It uses the existing SHA-2 paired-example
patch and the same copied scalar definitions. It proved 3,422 obligations
and passed 264 cases, including dependencies and 50 additional Unicode
cases, in the interpreter, checked native, ASan and TSan runs. Changing
the byte writer, either of two expected UTF-8 bytes, integer overflow
rejection, the CRLF boundary or the comment control-byte rule each
reopened a proof. This probe excludes the document and address parsers.

#### Earlier Apple ARM64 builds

The [loop inlining build](#niuepay-compatibility)
`7f2d9dfcac9bb5dd8e75f2a4e1e129a19a0c62d6056d9d947ac3ebba24417d4a`
matched all 5,324 ordered goal IDs, classes, digests and replay results
on the seven compatibility fixtures, pinned Norito and seven service
fixtures (`router`, `sorted`, `fees`, `split`, `settlement`, `echo` and
`amount`) against `7e367121…22213633`. On Apple ARM64 this build also
verified the 2,023 store obligations and the revised 844-goal
reconciliation library. Both typed readers accepted all 2,867
certificates and agreed on 571 controls. The store locked rebuild
matched every file, including the lock. The interpreter, native code,
AddressSanitizer and ThreadSanitizer agreed on all 37 cases.
The [writer audit](#owned-values-in-kvstore) rejected 124 individual
changes to early return statements or digests. The workspace library
suite passed 1,140 tests with nine ignored, and all 26 native behavior
tests passed. Reproduce on the frozen source with
`cargo test --release --locked --offline --workspace --lib` and
`cargo test --release --locked --offline -p makoto-cgen --test behavior`.

The frozen Apple ARM64 compiler for the new table examples is stage S0,
build `da37eb23d51d126dffbc0f781e9b6d23677b9bd9209ddcf8837a2dfdbb8efd20`.
With Lean and elan hidden, **all seven services verified**. Each row below
compares the coverage report with the released obligations in order by ID,
class and goal digest, and with the profile and translation in each witness.
The file count includes the lock. A clean locked rebuild reproduced every
file byte for byte.

| Service | Replayed and verified | Files matched |
| --- | ---: | ---: |
| `amount` | 502 | 505 |
| `split` | 394 | 397 |
| `sorted` | 907 | 910 |
| `router` | 101 | 104 |
| `kvstore` | 2,023 | 2,026 |
| `fees` | 151 | 154 |
| `echo` | 142 | 145 |
| **Total** | **4,220** | **4,241** |

All assumption and axiom lists were empty. The `echo` policy permits
its server loop to run indefinitely. Each package counts its own linked
obligations. The two standalone libraries and the six-goal map and
sequence fixture are separate. Across these ten releases the independent
typed readers agreed on 571 controls and accepted all 6,049 certificates.
The statement observer matched each one to its regenerated source goal.

The workspace built with warnings denied and passed 1,137 library
tests, with nine ignored. The services suite passed all 60 tests across
the ordinary and opt-in runs, including every seed and sanitizer test
for all seven packages. The standard library passed all 19 integration
tests, including snapshot and TCP loopback. The [soundness fixtures](#source-soundness-fixtures)
passed all 54 source and ten Core checks. Both S2-22 tests passed.

Lean 4.30.0 built both preludes with warnings denied and `leanchecker`
accepted both. The [source scan](../formal/lean/tests/check_tokens.py)
now requires exactly nine bodyless host observations at the end of the
rules 2 prelude. The [Lean check](../formal/lean/audit/HostObservations.lean)
ensures they are sealed, total and depend on no axioms. Their types
permit equality reasoning on identical inputs without assigning a
concrete result. The countdown audit rejected ten changed Rust walks,
ten altered traversal witnesses and 22 changes to the source or dispatch
shape. To repeat those controls after building the audit dependencies,
run `python3 -B formal/lean/audit/NativeProof/countdown_projection.py --compiled --mutations`.

The seven compatibility fixtures (317 goals), pinned Norito (2,804),
`fees` (151), `split` (394) and `settlement` (6) retained the same 3,672
ordered IDs, classes, goal digests and replay results. Both this build
and `7e367121…22213633` passed the two signed Norito release tests,
including the locked rebuild and mutation controls.

The [table examples](../std/collections/src/collections.spec.mkt) add
25 example obligations and 17 well-formedness checks. All 1,981 prior
store obligations retained their IDs, order, classes, digests and replay
results. The interpreter and native harness ran the same three store
tests and 34 linked examples at every scheduler seed from 0 through 15.
AddressSanitizer and ThreadSanitizer each passed the same 37 cases with
no skips. At each of the 12 allocation failure positions the CLI ran
all 37 cases. Their allocation counts and observed example outcomes
matched direct interpreter runs. Two temporary CLI wrappers dropped
`--alloc-fail-at` or changed index 5 to 6. The regression caught both
in `put_then_get_returns_the_value`, even though the CLI exited zero.
The demo printed `green`, `-`, `green` and returned zero. See the
[store results](#owned-values-in-kvstore) for the preceding source
revisions and negative controls.

The `kvstore` release proved **2,023/2,023** obligations with no axioms
or assumptions. Independent verification regenerated every goal, checked
the evidence without a cache or search and reproduced the executable.
The demo binary printed the same three lines as the interpreter.
The recorded identities are source tree
`sha256:64d43891dd9eba7c484e8226d2b25927bc752850a05dba8cbe92907a75a2f703`,
Ofuda
`sha256:b80da6aff451a502642856a07d1925fe886737e979d682e1879b7503fc3f2771`
and Core
`sha256:31d10b06ded268d08337c2047725ae24a46a712bba03c7f2f9b5070603dc2f13`.
This was a local `--unreviewed` rehearsal. It supplies neither reviewer
approval nor a proof of native code generation. The
[independent source audit](native-proof-soundness.md#key-value-history)
and [ARM64 inventory](arm64-qualification-inventory.md) track those
trust boundaries separately.

The wire reader matched all 2,023 canonical certificates, including
226 prepared witnesses. Four separate copies of the evidence had their
weights set to zero and their references recomputed. Verification failed
with K0402 at the changed obligation in each case. The controls covered
`kvstore::put#s65.postcondition.6`, `kvstore::delete#s54.postcondition.1`,
`collections::insert_commute#d.lemma.1` and
`collections::@example7#d.example.3`. Appending a byte to a copy of the
executable failed verification with K0403.

The standalone `makoto_collections` release replayed **1,617/1,617**.
All 1,575 prior goals retained their IDs, order, classes and digests.
The verifier accepted every witness without a cache or proof search.
The locked rebuild matched the lock, library, Ofuda and all evidence
files. Removing the sole negative `remove` example stopped release at
O0914 and K0303 without publishing a library or Ofuda. The standalone
`makoto_text` release replayed **206/206** and reproduced all 209 files
including its lock. Both local rehearsals used `--unreviewed` and a
verifier policy permitting allocation. The standalone release copies
include this policy in `Kotowari.toml`. The policy changes the source
tree digest. Regenerating both coverage reports in those copies matched
the released source trees and left all 1,823 ordered obligation records
and both replay bases unchanged.

### Local results on 2026-12-12

The baseline qualification used frozen build `c47c8ceb…c8ea469` on Apple ARM64.
The driver version is 0.1.0. The manifest and proof rules identify the language
profile. Each qualification used one immutable executable from its first
release through independent verification and a clean locked rebuild. Earlier
measurements used `1c00b529…69c0eaa` and baseline `d5507daa…0d52ee9`.
On frozen build `318c3868…a656ce`, every ordered obligation ID, class, goal
digest and replay result matched this baseline for the original seven examples (317), the
unpatched Norito catalog (2,804), `fees` (151), `split` (394) and
`settlement` (6). Repeats on `7eaf3295…2a50ae36` and `90f413ad…e41b7706`
matched all 3,672 entries by ordered ID, class, goal digest and replay result,
including 2,804/2,804 in Norito. Build `90f413ad…e41b7706` also replayed
all 142 `echo` goals. Their IDs, classes and goal digests matched the
signed server release `4d031751…f42a7d4` in order.
The catalog release export below has a different source tree.

On build `b9f1a053dec720f45cf1e170f0a53da34fe30df847558af598437a49191ca1b8`
the original fixtures and pinned Norito again matched all 3,121 IDs,
classes, digests and replay results in order. Both S2-22 checks and
all ten Core controls passed. All 53 source fixtures passed, including
the host checks. The warning-denied workspace build and
all 418 enabled Kamotsu library tests passed. Seven maintainer tests
were ignored in that run. The embedded checker regenerated the audited
53,016-byte Core. The interpreter ran the 47 arithmetic and matrix
cases and refused both resource-limit controls. This focused check
does not establish the full independent audit of the combined toolchain.
After the collection traversal change, a separate warning-denied build
`74a5f17bb89775f16db03704061e01a458d64cc347755a29f7e51fa45dd43f46`
again matched all 317 original and 2,804 pinned Norito obligations by
ordered ID, class, goal digest and replay result.
The 48 commands in the first source check group of
[`check.sh`](../formal/lean/audit/NativeProof/check.sh) passed on a
subsequent frozen checkout. This includes the source projection, emitted
countdown and measure checks, the 300-input certificate audit and the
ground evaluation controls. Run `bash formal/lean/audit/NativeProof/check.sh`
for that group and the remaining independent checks. The later Lean and
release stages still need a complete run together on one frozen revision.

| Package | Source obligations replayed | Release evidence or first blocker |
| --- | ---: | --- |
| Original seven 0.1 examples | 317/317 | All ordered IDs and statuses matched the previous compiler. Independent verification and locked executable rebuilds passed. |
| Signed Norito at the revisions in `libraries/sources.toml` | 2,804/2,804 | All ordered IDs and statuses matched. Both historical release suites also passed with their own SHA-2 revisions, covering 2,747 and 2,804 goals respectively. |
| [fees](../examples/0.2/fees) | 151/151 | The expanded per-charge waiver fixture passed interpreted and sanitized native tests. A clean locked rebuild reproduced 154 files including the lock. The earlier 139-goal fixture reproduced 142 files. Computing the product in `u64` reopened the overflow goal. |
| [settlement](../examples/0.2/settlement) | 6/6 | A clean locked rebuild reproduced nine files. An off-by-one assertion blocked release. The verifier rejected zeroed weights even after the certificate and evidence digests were recomputed. |
| [split](../examples/0.2/split) | 394/394 | Previously 235/252. All 170 previously proved obligations among 176 retained IDs still replay. A fresh locked rebuild matched 396 release files and the lock. All 16 seeds, native tests, ASan and TSan passed. Extending the first loan by one reopened the disjointness goal. |
| [echo](../examples/0.2/echo) | 142/142 | Both the local rehearsal and the signed protocol passed on Apple ARM64, including independent verification, loopback and a byte-identical locked rebuild. |
| [router](../examples/0.2/router) | 101/101 | Verified with Lean hidden on Apple ARM64. A locked rebuild reproduced the lock and all release files. Allowing status zero reopened only the handler postcondition. |
| [amount](../examples/0.2/amount) | 502/502 | With Lean hidden, verification replayed every witness independently. The locked rebuild reproduced the lock and all 504 release files. |
| [sorted](../examples/0.2/sorted) | 907/907 | Independent verification replayed the original records and the locked rebuild reproduced the executable, lock, Ofuda and all evidence. |
| [kvstore](../examples/0.2/kvstore) | 1,121/1,132 | This run stopped on eleven write and delete postconditions. The [later rehearsal](#local-results-on-2026-12-13) verified 2,023/2,023. |

Build `002da40acd07a6804d214c6a0b7b8e35acf7070f61f5ed757dcca9c860082bc2`
verified six of the seven 0.2 acceptance packages together on Apple
ARM64. All 2,197 obligations replayed. The extra `settlement` control
raised the total to 2,203. Every release had an empty assumption ledger
and a byte-identical clean locked rebuild including the lock. `echo`
used the threaded `cc-macos-arm64/2` recipe with partial termination for
`main::main`. The others used `cc-macos-arm64/1`. The releases were
local `--unreviewed` rehearsals at S0. They confer no review approval.

In a separate [signed rehearsal](specification-review.md#enforce-signed-review-on-release-and-verification),
the same compiler built all six acceptance packages with Lean hidden.
Temporary Ed25519 keys exercised the protocol without human approval.
Each release passed two independent verifications with the cache disabled,
one before and one after a clean locked rebuild. All 2,215 files matched,
including the locks, executables, Ofudas and 2,197 witnesses. The ledgers
and per-goal axiom lists were empty. Each unsigned build and unsigned
verification failed with O0915. Appending a byte to any executable
failed verification with K0403. The interpreter and sanitized native
runs agreed on 17 tests and 58 examples. The released `echo` binary
also served two overlapping clients in reverse order of completion.
Adding the eight-goal `gate` fixture to this signed set gave 2,205
certificates. The Rust and Lean readers accepted all of them and agreed
on 312 controls. The wire audit matched each certificate to its Ofuda
entry and passed 460 controls.

The cache-disabled coverage reports matched all 2,203 released
obligations by ordered ID, class, statement digest and replay verdict.
Adding the original seven examples and pinned Norito gave 5,324
entries. Every entry matched its previous successful build, including
the 907-goal version of `sorted`. The two typed readers accepted all
2,203 certificates and agreed on 312 controls. The wire audit passed
460 controls. On each of the seven verified packages the verifier
rejected a rehashed all-zero weight vector with K0402 and an edited
executable with K0403. The [record case rule](../kotowari/A3-native-linear.md#5-profile-makoto-linear4-02)
counts each new branch guard against its 96-fact limit before checking
for contradictions. The 22 focused translator and replay tests passed. Both signed Norito
revisions passed release, independent verification, locked rebuild and
mutation tests on the same compiler.

All 29 enabled services acceptance tests passed. The 75 additional
integration checks covered ten Core controls, two compatibility checks,
eight release tests, two native argument checks and 53 soundness tests.
The 0.1 reader was `d5507daa…0d52ee9`. The initial workspace library
run still expected 14 sorting examples. The frontend test now checks
all 16 and requires both a permitted and a forbidden result for
`Key::clone`. Running `cargo test --locked --offline --workspace --lib`
again passed 1,085 tests with nine ignored. The full workspace integration
suite remains a separate gate.

Run the qualification on disposable copies with sibling dependencies
in place. Use an empty evidence cache for the first release, move
`target` aside before the locked build and compare every released file
and the lock. Use the independent readers on the resulting archives.

```sh
cargo test --locked --offline -p kamotsu --lib -- native_proof::lower::tests record_cases constructor_equality record_sequences record_specialization
python3.12 -B scripts/check-services-cache.py --tool target/release/kamotsu --jobs 3
python3.12 -B formal/lean/audit/NativeProof/evidence_wire.py --controls --ofuda "$OFUDA"
python3.12 -B formal/lean/audit/NativeProof/evidence_read.py --ofuda "$OFUDA"
```

The waiver test distinguishes scheduled fees from collected amounts. Charging once collected
seven units, while splitting the same usage collected three. Claiming those
amounts were equal left the assertion open and blocked release.

The split proofs now derive count preservation through updates, swaps,
concatenation and reassembly. For `split::merge`, three preconditions
(`s7.precondition.2`, `s7.precondition.3` and `s8.precondition.2`) used the
[contiguous write-back rule](../kotowari/A3-native-linear.md#5-profile-makoto-linear4-02).
The two `sorted_join` premises and the `counts_joined` premise are proved with
the original slice lengths and cut. A gap, uncovered endpoint or overlap cannot
establish this partition. The focused tests also require rejection of a false
projection, zero weights, a missing preparation flag and a changed profile.
The interpreter checked 175 valid short-array cuts against a sorted multiset oracle.

The [specification review workload](specification-review.md) makes two disposable
transfer edits. The implementation edit alone fails. Editing the contract too
leaves 28/28 proved but changes 24 goal digests. The original pin refuses this
candidate and compatibility reports the differing outcome. Both the original
and the coordinated edit failed ordinary unsigned release and verification
with O0915. Both passed the explicit `--unreviewed` rehearsal. The detached
signatures cover the reviewed subject independently of the Ofuda. The tests use
temporary keys to check signature handling. They confer no human approval.

The [echo trace theorem](../formal/lean/audit/NativeProof/EchoTrace.lean)
proves ordered transmission through the last LF on clean EOF, independence
from read and write segmentation, and a prefix property on partial traces.
The [host decoder](../formal/lean/audit/NativeProof/EchoHost.lean) checks
handles, buffer windows, byte counts and EOF. The [loopback audit](../formal/lean/audit/NativeProof/echo_host.py)
used the real C network runtime and an independent TCP peer. Lean checked two
observed executions and rejected 18 altered records. The [interpreter
tests](../crates/kamotsu/tests/services_acceptance/echo_trace.rs) separately
exercise the package's frame function. The [handler audit](#echo-on-apple-arm64)
also derives the buffer offsets and lengths by interpreting the handler's
Core instructions and compares the peer bytes with a verified executable.
The compiled call audit checks two overlapping connections against the
generated C and runtime component identities in the signed release.
A proof that every compiled server execution supplies such a trace is open.

The [splice selector](../formal/lean/audit/NativeProof/SpliceSelection.lean)
derives the four subrange equations from original facts in the typed model.
Lean and `leanchecker` checked the seven guards lifted from the Rust recognizer.
Run these commands in `formal/lean` after building the audit modules.

```sh
python3 -B audit/NativeProof/splice_selection.py --mutations
lake env python3 -B audit/NativeProof/echo_host.py
```

The [service statement audit](../formal/lean/audit/NativeProof/service_sources.py)
checks the original Ukehi propositions under the definitions of a verified
release. In `split`, Lean proved all 28 bounds-selected statements and all
three adjacent write-back statements. Two statements use both mechanisms,
so these checks cover 29 distinct obligations. They include both `sorted_join`
premises and the `counts_joined` premise. None of the three proofs uses the
Rust rewrite. Lean also proved all 62 bounds-selected statements in `fees`
and the one in `settlement`. On build `318c3868…a656ce` this covered 92
distinct statements across the three fixtures. For the signed `echo` release
on build `0fd83c90…4cad111`, the verifier confirmed review with the test
key. Lean and `leanchecker` proved its six bounds-selected propositions,
including the postcondition of `echo::record`. In total this covers 98
distinct statements. The audit refused 20 altered receipts with recomputed
evidence digests. The remaining proof families
and the translation of Core to the original propositions are separate
obligations.

From `formal/lean`, use the package that produced the release and its matching
verifier and library test executable. For `split`, `fees` and `settlement`
the first invocation uses local verification without a review claim.
The second invocation requires a signed verification receipt. Use it for
`echo` with an operator policy permitting the required capabilities and
partial functions and identifying the reviewer.

```sh
python3.11 -B audit/NativeProof/service_sources.py --mutations \
  --package "$PACKAGE" --ofuda "$OFUDA" --verifier "$KAMOTSU" --harness "$HARNESS"
python3.11 -B audit/NativeProof/service_sources.py --mutations \
  --package "$PACKAGE" --ofuda "$OFUDA" --verifier "$KAMOTSU" --harness "$HARNESS" \
  --policy "$POLICY" --reviews "$REVIEWS"
```

For the source comparison, archive each of `norito`, `sha2` and `simdutf8` at its pinned revision
into sibling directories. Run the two compilers on the same packages and compare
the ordered `(id, replayed)` pairs in the `proof-coverage` records. The historical
tests additionally need Git objects for Norito `5d44e692`, SHA-2 `c73c4b95` and
SHA-2 `cd075577`. Single-revision checkouts may lack them. The current catalog
pin `234a3df9` exports `sha2::compress` without positive and negative examples.
Its 2,804 proof replays passed, but release correctly refused O0913 and O0914.
Both historical SHA-2 combinations passed independent verification, locked
rebuilds and mutation checks. The [independent Lean audit](native-proof-soundness.md#independent-proofs-of-the-signed-bounds-statements)
also proved all 365 and 368 original bounds-selected propositions respectively.
This closes the archive-specific statement checks. The general range inference
and its connection to Core remain trusted.

The [SHA-2 example patch](../libraries/patches/sha2-234a3df9-examples.patch)
adds a known-answer compression of the padded empty input and excludes a
one-bit change. In disposable copies of the three catalog exports, applying
only this patch to SHA-2 gave 661/661 for SHA-2 and 2,810/2,810 for Norito.
Changing either example's expectation separately reopened its proof. Release,
independent verification and a locked rebuild passed on this changed source.
Its Ofuda is distinct from the 2,804-goal pin. The catalog now pins the
patch and resulting SHA-256 separately from the upstream revision. No
external repository was changed. Set `EXPORTS` to a new directory and run
this rehearsal, or provide the [operator policy and signatures](specification-review.md)
for a reviewed release.

```sh
python3.11 -B libraries/checkout.py --export-release norito "$EXPORTS"
pkg="$EXPORTS/norito"
target/release/kamotsu --package "$pkg" proof-coverage
target/release/kamotsu --package "$pkg" build --release --unreviewed --native-proofs
target/release/kamotsu --package "$pkg" verify --unreviewed "$pkg/target/release/norito.ofuda" "$pkg/target/release/norito"
target/release/kamotsu --package "$pkg" build --release --unreviewed --locked
```

On Apple ARM64, frozen build `318c3868…a656ce` also verified the export
under an operator policy with a temporary test key. Both independent
verification runs accepted Ofuda `866978a9…8c35ee`. The clean locked
rebuild reproduced all 2,813 files, including the lock. The test signature
exercises the review protocol and supplies no human approval.
Lean independently proved all 370 bounds-selected statements under this
export's definitions. Seven changed inventories or receipts were refused.
The strengthened quotient claim was false at 128. Use the same
[bounds audit command](native-proof-soundness.md#independent-proofs-of-the-signed-bounds-statements)
as for the historical releases, with this export's own Ofuda and compiler.

All ten Core fixture tests passed. Of the 49 source soundness tests, 30 passed
in the default run and three more passed separately with Apple host tools. These
counts include inventory checks. The 16 pending tests on that build included trait, closure,
fallible collection, locking, host and cryptographic contracts. The Apple release
gate passed all eight tests. Its runtime recipe excludes external TLS, crypto
and BLS archives. For later Linux results see [Linux services](#linux-services).

The frozen workspace run passed 1,821 tests, failed two and skipped 149.
The binary stream test hit its 20-second timeout under load. All seven active
tests in that suite passed when rerun sequentially. A release relocation test
compared `/tmp` with its resolved path `/private/tmp`. Resolving the test's
control directory before comparison fixed it. All 41 tests in that suite
then passed. The X-1 Rust caller linked and ran with both export names.
The old compiler refused to produce the Norito string header under the
example policy for `sha2::compress` (`O0913` and `O0914`).

### Frontend and runtime qualification

On Apple ARM64, 132 frontend tests passed, including the closure and scoped
task cases. Eight additional source tests passed with their original expected
results (S2-08, 13a, 13b, 14, 19, 39, 41 and 42). The `echo` send-under-lock
mutation raised E0702 at the edited line during both checking and release.
A small mutex, spawn and join program replayed 2/2 goals and returned 17
in both the interpreter and the native build.

A later run with the allocation and sharing contracts passed 136 frontend
tests and 39 validator tests. The interpreter exercised successful creation
and both failure positions. The proofs for `Shared<Mutex<u8>>` and
`Shared<Atomic<u8>>` carry unit values and disclose no mutable cell contents.

| Fixture | Measurement | First remaining work |
| --- | --- | --- |
| `amount` | 2 tests and 16 interpreter examples passed. Build `b9f1a053…191ca1b8` replayed all 502 goals. | Local release and independent verification passed. Human review remains separate. |
| `router` | 2 tests and 4 interpreter examples passed. Build `ec5400b8…ab6d12d4` replayed all 101 native goals. | No open source obligation. The compiler still supplies the record and sequence reductions. |
| `echo` | Three tests and eight examples agreed between the interpreter and native code. Two successive shifts kept the next complete line and the unfinished tail. | The [loopback rehearsal](#echo-on-apple-arm64) passed. A general proof of ordered responses for all network traces remains open. |
| `kvstore` | The [store test](#owned-values-in-kvstore) passed three tests, all 34 linked examples and each of 12 allocation failures in the interpreter. The [standalone table](../std/collections/tests/owned.mkt) passed all 15 failure positions. | Native replay accepted all [2,031 goals](#lookup-and-undo-in-the-linked-store) on Apple ARM64. The demo stops at each of its 28 allocation failures. |
| `sorted` | [Both orders](#trait-contracts-and-instance-dispatch) compile. Build `24c041e5…127a352c` replayed 907/907. | No open proof. Three tests and 16 examples passed. The interpreter cannot enumerate every unbounded count quantifier. |

On `b9f1a053…191ca1b8`, the expanded `amount` package reached 501/502.
The last assertion now matches the parse result explicitly, checking
both the `Ok` tag and the value 1250 and rejecting `Err`. This preserved
all 502 IDs and classes. The assertion and two downstream statements
changed digest. Only `main::parses_and_formats_canonically#s4.assert.1`
changed status, bringing the count to 502/502. Requiring 1251 or
requiring the error tag reopened that assertion in separate controls.
The independent printer reconstructed all 502 released statements and
matched every goal, evidence and base digest. The executable returned
zero and reproduced the interpreter's five output lines, including the
maximum amount and errors 2 and 4. The interpreter reported no undecided
checks. Both tests and all 16 examples agreed with native runs at every
scheduler seed from 0 through 15, under ASan and under TSan. Permitting
a leading plus left four of 503 obligations open at the `parse` assertion
`s51.assert.1` and postconditions `s73.postcondition.2`,
`s81.postcondition.2` and `s84.postcondition.1`. The build refused release
with K0301 and produced no release directory.

The signed `amount` run used build `a80f363c…bc5116e7` and a temporary
test key. Both independent verifications replayed all 502 witnesses.
The executable agreed with the interpreter, and all 505 files matched
after a clean locked rebuild. The two tests and 16 examples also passed
with native sanitizers. The verifier refused unsigned verification and
changed executable bytes with O0915 and K0403. The wire reader matched
all 502 certificates, including 84 prepared ones, and passed 451 controls.

A separate frozen source retained the direct payload equality
`assert r == Ok(1250);` at that same site. On build
`7afc788f238fbd922a30ba40617ae1281dfa4e299ef47a8928996ecb40400dac`,
it replayed 502/502 with an empty assumption ledger, including
`makoto-linear/4-constructor-equality/1` for that assertion. This run
used the full digit prefix writer, suffix-preservation proof and the same
public parser and formatter contracts. Ofuda
`b790951f5721ac1b1c32226d7fb95ac952f7d9e7c2a3d721d669d1893410fd5a`
verified with no proof search. A clean locked rebuild reproduced the
lock, evidence and executable. Both typed readers matched 312 controls
and all 502 proof objects. Rehashing evidence after changing its profile,
dropping the preparation flag or zeroing its weights failed with K0402.
Appending a byte to the executable failed with K0403. Native execution,
ASan and TSan each agreed with the interpreter on 18/18 cases.

To reproduce the direct equality result, use a disposable copy of
`examples/0.2/amount` and change only the final explicit result match
in `parses_and_formats_canonically` to the assertion above. Keep the two
preceding proof assertions. A source change requires a fresh unlock
and new receipts. For either spelling run the service commands below.
The negative leading-plus edit now opens the run assertion and three
return checks in `parse`, including the accept-set postcondition.
The [acceptance test](../crates/kamotsu/tests/services_acceptance.rs)
requires exactly those locations and release refusal. The
[focused tests](../crates/kamotsu/src/native_proof/replay_tests/linear4.rs)
also check the wrong variant, changed payload, incomplete applications
and omitted fields.

For comparison, on the same optimized `7eaf3295…2a50ae36` compiler as the 240/298
baseline, the intermediate amount fixture replayed 276/317. The prefix lemmas,
digit and whole-unit bounds and the formatter capacity bound introduce
new statements. The definitions digest changed, so a comparison by
ordinal alone cannot show which source claims survived. Matching the
corresponding sites gives 239 previously proved claims still proved,
17 previously open claims now proved, 41 still open and all 20 new
ones proved. One unnecessary cast and its former check disappeared.
The open groups at that point were 26 postconditions, seven assertions, six lemma
conclusions, `format#s20.precondition.1` and
`integer_part#s6.invariant_preserved.3`. The
[arithmetic regression](../crates/kamotsu/tests/amount_arithmetic.rs)
includes the maximum value, both overflow boundaries and untouched
output bytes.

The same compiler replayed 474/504 on `sorted`. A proof split for
coincident swap indices closed `count_swap_all#s0.assert.1` at both
`u64` and `key::Key`. All 484 prior IDs survived in order, with 482
unchanged statement digests. The other two changed claims and the 20
new ones replayed. The first open goal was
`sorted::count<key::Key>#d.termination.1`. The other families include
sequence operations, nested quantifiers and branch limits.
The [trait review rules](../crates/makoto-front/src/surface/review.rs)
also let `review --write` export the checked interface of `sorted`.
A differing implementation clause still blocks export. The exported
digest binds the public dispatch choices and their logical dependencies.
The review export and the source proof are separate checks.

On build `b9f1a053…191ca1b8`, the same 504 IDs had the same classes
and replay outcomes. The generic instance order and definition digest
changed. All 504 goal digests therefore changed. The compiled observer
exported byte-identical definitions and statements with one worker and
with twelve. The independent identity check reproduced the ordered
goal digests and replay base. The interpreter recorded 48 undecided
checks across the three tests and 14 examples. The unbounded count
quantifier lies outside its enumeration rules.

For `sorted`, build
`24c041e541d525148d2a788da2a7185aa931c395b43ea7de07d260e7127a352c`
replayed 903/903 before release policy checks. The policy still required
positive and negative examples for the derived `Key::clone` method
(O0913 and O0914). The two added examples assert an exact copy of both
fields and exclude a different minor key. All 903 IDs, classes and
digests survived. All four additional checks replayed. With the cache
disabled the full result was 907/907. Of the 739 earlier IDs, 627
survived with the same class and 619 with the same digest. All 620
previously proved retained IDs stayed proved and seven changed from
open to proved. Another 112 IDs disappeared or moved when proof
statements changed. The count alone cannot demonstrate correspondence.

Five certificates use `makoto-linear/4-record-sequences/1`. They establish
termination of counting, subrange length and indexing, and the two
equations relating a prefix to an updated sequence. The record-count
proof now proposes an ordinary guarded universal specialization.
Two `makoto-linear/4-constructor-equality/1` proofs establish the exact
hit and insertion point. The original comparison, order and multiset
contracts are unchanged. [Appendix A3](../kotowari/A3-native-linear.md#5-profile-makoto-linear4-02)
describes the rules. The [soundness audit](native-proof-soundness.md)
states what remains trusted in Rust.

The verifier regenerated 907 statements and accepted Ofuda
`7d0f41c2b4478e30981202ac5183d0a01b570f83229b99d3f17a2b853bfd6d6a`
without Lean, proof search or cached evidence. The native program printed
3 and 1. A clean locked build matched all 909 release files and the lock.
The typed readers agreed on 312 controls and accepted all 907 certificates.
Making the comparator contract weaker reopens the equality guarantee
and blocks the release. Removing the transitivity law raises E0431.

On the optimized build `d17f9627…d342382a`, independent verification
accepted all 907 goals. A locked rebuild matched every byte. All
19 native cases agreed with the interpreter for seeds 0 to 15.
Separate ASan and TSan runs passed. To repeat the seed sweep, run
`cargo test --release --locked --offline -p kamotsu --test services_acceptance sorted_native_and_sanitized -- --ignored`.
This build and `7afc788f…0400dac` each preserved all 3,121 ordered
obligations of the original seven and pinned Norito by ID, class,
goal digest and replay verdict.

An earlier `sorted` run on `74a5f17b…5dd43f46` reached 722/739.
Compared with the intermediate 489/517 report, 493 IDs survived, 24
disappeared and 246 appeared. Of the retained IDs, 14 statements changed
digest and ten switched from open to proved. None reopened. The first
five open obligations concerned sequence operations on keys. Later goals
included two `counts_to_same` lemmas with nested quantifiers, the hit and
miss assertion and insertion sort's loop and call obligations. The
interpreter still reported 48 undecided checks in the tests and examples.
The entry point returned zero and printed 3 and 1, with 36 undecided
checks. The observer's one-worker and twelve-worker output matched and
the independent identity check reproduced all 739 goal digests and the
replay base.

The earlier router run used `makoto-linear/4` build
`0fd83c90a68fc86d17263e952f7d7b8eebbadbc32524eecc201dab5db4cad111`.
Two small controls reproduced independent failures on that build.
Returning `Ok(v)` or `Err(v)` from `fn f(v: u8) -> Result<u8, u8>`
left `ensures match result { Ok(x) => x == v, Err(_) => true, }` open in
both cases. Matching an input `Result` and returning a byte passed all
three goals. A length function proved `ensures result == v.len()` for
both `&Vec<u8>` and `&[u8]`. Positive and negative examples with `[47, 120]`
passed for the slice. Both vector examples failed only their
well-formedness check, even when repeated with `[]` and adjusted lengths.
All four router examples use vector literals. On build
`7eaf3295…2a50ae36`, the same router Core produced 101 obligations.
Comparing the two open ID lists, six example goals and
`router::request#s4.postcondition.1` closed. No new open ID appeared.
Build `770f05ca…2823aa15` then replayed 93/101 with unchanged ordered
goal IDs and digests. The reached-match preparation closed
`request#s9.postcondition.1`, `bytes#s10.postcondition.1`,
`bytes#s13.postcondition.1`, `add#s13.postcondition.1` and
`add#s17.postcondition.2`. No goal reopened. The first unresolved
dispatch step is `router::dispatch#s2.invariant_preserved.2`.

Build `ec5400b8880d609ccb8fd9dca37e2478523ad2d2520089b9ff6e0f7cab6d12d4`
then replayed 101/101 against the unchanged router source. Every ordered
ID, goal digest and class agreed with the 93/101 reports from
`770f05ca…2823aa15` and `bbaacb4c…c465ea32`. Guarded data discharged
`respond#s12.postcondition.4` and `add#s4.postcondition.1`.
[Record cases](../kotowari/A3-native-linear.md) discharged both
`add#s17` goals, dispatch preservation and handler return, the final
`serve` implication and the unmatched-request assertion. No proof family
remains open in this corpus. The direct regression exercises all eight
through the new profile, including wrong-source and altered-evidence
controls. The [soundness boundary](native-proof-soundness.md) includes
the Rust preparation of every record case.

Build `521aa5c34ac26e7d4533be913a031ec317b63a00fa2cfe67b75589d04dfb9551`
also replayed 101/101. With Lean hidden the independent verifier accepted
all 101 objects without a cache or search. A locked build from an empty
target reproduced the release files and lock. The independent statement
printer matched all 101 statements, goal digests, evidence digests and the
replay base. The status-zero mutation left just the handler postcondition
at `src/router.mkt:150` open and refused release with K0301. The interpreter
and native builds agreed on both tests and all four examples for every
scheduling seed from 0 through 15 and in the AddressSanitizer and
ThreadSanitizer runs. The seven 0.1 fixtures and the pinned Norito
package replayed all 3,121 obligations with unchanged ordered IDs,
classes, digests and outcomes.

On build `ec5400b8…ab6d12d4` with Lean hidden, independent verification
replayed all 101 evidence objects without search or cache and rebuilt the
native artifact. The assumption list was empty. A clean locked rebuild
reproduced the lock, executable, Ofuda and evidence byte for byte.
The two tests and four examples passed in the interpreter, native harness,
ASan and TSan with no skips. The main program printed status/length pairs
`200 2`, `418 12`, `404 0` and `404 0`. This was a local
`--unreviewed` S0 rehearsal without a review signature or a machine-code
proof. The Rust and Lean readers agreed on 256 controls and accepted the
101 released objects. Rehashing evidence after changing the record profile,
omitting the preparation flag or zeroing its weight still led to K0402.
Changing the executable gave K0403. A handler contract permitting status
zero left just the function-value coercion postcondition open. K0301
prevented that release.

The signed `router` run on frozen build `8777aa40…e5dadce0` used a
temporary Ed25519 test key. Ordinary unsigned release and verification
failed with O0915. Two independent verifications accepted Ofuda
`ac19178b…`, and a changed executable failed with K0403. The program
matched interpreter output and all 104 files matched after the clean
locked rebuild. The two tests and four examples passed in both the
interpreter and sanitized native run. The 101 ordered IDs, classes and digests matched
`90f413ad…e41b7706`, where 20 goals remained open. The wire audit
matched all 101 certificates including 22 prepared ones and passed 442
controls. The key exercises the protocol without conveying human approval.

Use an isolated package and one fixed compiler, with Lean off the path.

```sh
cargo test --locked --offline -p kamotsu --lib -- native_proof::lower::tests record_cases
cargo test --locked --offline -p kamotsu --test services_acceptance -- router_proves_and_runs_without_lean router_rejects_a_status_zero_handler
cargo test --locked --offline -p kamotsu --test services_acceptance -- amount_proves_and_runs_without_lean amount_rejects_a_leading_plus amount_checks_the_parse_result_tag_and_payload
cargo test --locked --offline -p kamotsu --lib -- native_proof::lower::tests record_cases constructor_equality record_specialization record_sequences
cargo test --locked --offline -p kamotsu --test services_acceptance -- sorted_proves_and_runs_without_lean sorted_rejects_a_weak_cmp sorted_rejects_a_missing_law
cargo test --locked --offline -p kamotsu --test services_native_arguments --test amount_arithmetic
kamotsu --package examples/0.2/amount proof-coverage
kamotsu --package examples/0.2/sorted proof-coverage
KAMOTSU=$(command -v kamotsu)
work=$(mktemp -d)
for pkg in amount router sorted; do
  cp -R "examples/0.2/$pkg" "$work/$pkg"
  (
    cd "$work/$pkg"
    export ELAN_HOME="$work/no-elan" PATH=/usr/bin:/bin
    "$KAMOTSU" --message-format json proof-coverage > "$work/$pkg.jsonl"
    "$KAMOTSU" check
    "$KAMOTSU" test
    "$KAMOTSU" build --release --unreviewed --native-proofs
    "$KAMOTSU" verify --unreviewed --policy Kotowari.toml "target/release/$pkg.ofuda" "target/release/$pkg"
    cp Kamotsu.lock "$work/$pkg-first.lock"
    mv target "$work/$pkg-first"
    "$KAMOTSU" build --release --unreviewed --locked
    cmp Kamotsu.lock "$work/$pkg-first.lock"
    diff -r "$work/$pkg-first/release" target/release
    "$KAMOTSU" test --native --sanitize
    for seed in $(seq 0 15); do
      "$KAMOTSU" test --sched-seed "$seed"
      "$KAMOTSU" test --native --sched-seed "$seed"
    done
  )
done
```

Changing the length check in `amount::fraction` from `n > k + 3` to
`n - k > 3` kept all 298 IDs in order and changed 21 goal digests.
Only `amount::fraction#s7.overflow.1` changed status. It now replays and
all 205 previously accepted goals stayed closed on the same compiler.
Moving the public `AmountError::code` contract into a declaration-only
`impl AmountError` in the spec file allowed `kamotsu review` to export a
subject. Every ID and goal digest stayed identical in order across that
move. Run the `inherent_method_review` test in `kamotsu --test reviews` and
the `inherent_contracts` and `spec_examples` tests in `makoto-front --lib`.
The [interpreter regression](../crates/kamotsu/tests/services_acceptance.rs)
checks all seven tests and 28 examples across `amount`, `router` and `echo`
including the absence of undecided runtime checks. It exercises the test
functions without starting a listener.

A guarded vector program replayed 2/2 goals. An allocation-only policy
allowed an unreviewed release and verification, and its locked rebuild
matched the executable and Ofuda. The [S2-10 control](#source-soundness-fixtures)
also proves the bound inside the `Ok` arm. The opt-in [string package](../std/text) checks
UTF-8 loans and reports allocation failure during creation and growth.

For the X-1 Norito header baseline, `makotoc` 0.1 replayed 2,821/2,821
obligations with the catalogue's SHA-2 example patch and emitted 1,865 bytes.
The earlier SHA-2 revision `cd075577` yielded the identical header after
2,815/2,815 replays. Its SHA-256 is
`362f4d2ebc9c401583338e7ea3deea23ff8f8f15b152951ba5d59da8f2d1d16b`.
The source directories matched `libraries/checkout.py --export-release norito`
for all three libraries. The header test requires the three Git object stores
and Python 3.11 or newer. Set `KAMOTSU_PYTHON` if `python3` is older.
Build `6c845bf1…d56cc88` passed all three export tests, including the
byte comparison against this header and the Rust caller for both library names.
It also matched the ordered IDs and statuses of all 317 original example
obligations and all 2,804 at the three upstream Norito pins. Coverage replayed
151/151 for `fees`, 394/394 for `split` and 6/6 for `settlement`.
The frozen compiler passed 107 C backend tests with one ignored. Its frontend
failed one module dependency test. The unchanged test
`generic_trait_dispatch_does_not_create_a_back_edge_to_the_callers_module`
passed in the later 136-test frontend run, along with all 15 native translator
regressions in their own run. Its [fee reconciliation result](../crates/makoto-cgen/benchmarks/reconciliation/README.md)
was 1.121× the same-column Rust kernel on Apple ARM64, with 49/60 paired wins.

```sh
cargo test --locked --offline -p makoto-front --lib
cargo test --locked --offline -p kamotsu --test services_soundness
cargo test --locked --offline -p kamotsu --test services_acceptance -- amount_router_and_echo_run_their_tests_and_examples echo_rejects_send_under_lock
cargo test --release --locked --offline -p makotoc --test services_export -- --include-ignored
kamotsu --package examples/0.2/amount proof-coverage
kamotsu --package examples/0.2/router proof-coverage
```

These results come from focused builds during integration. They do not
qualify one combined compiler or prove that a service can replace its Rust
implementation. For a speed comparison the [reconciliation driver](../crates/makoto-cgen/benchmarks/reconciliation/README.md)
accepts `--require-faster`. The Linux x86-64 service workloads in chapter 09
remain the performance criteria.

### Echo contract review

The linked [server](../examples/0.2/echo/src/main.spec.mkt) and
[framer](../examples/0.2/net/src/lines.spec.mkt) now replay 233/233 source
obligations under `makoto-linear/4`. A fresh Windows x86-64 build and
verification passed without assumptions or axioms. The four tests and 14
examples agreed with the native executable. A cold locked build reproduced
the release. The loopback gate passed four single clients and two overlapping
clients. The local compiler uses the same pinned LLVM 20.1.8 binaries at an
alternate absolute path, which changes its recipe identity.

The [mutation regression](../crates/kamotsu/tests/services_acceptance.rs)
keeps the linked review digest fixed. Dropping a complete frame, refusing
two-digit ports, resetting the capped sent count and returning zero without
attempting a write each fail a postcondition in the corresponding function.
All four also blocked release with K0201. Reusing the original Ofuda against
any changed package failed the independent source-tree check with O0701.

The [delivery proof](../formal/lean/audit/NativeProof/EchoDelivery.lean)
covers arbitrary send replies and the exact output prefix of each write.
The [connection proof](../formal/lean/audit/NativeProof/EchoRound.lean)
tracks the shifted buffer and unused replies across finite receive rounds.
It distinguishes EOF, read failure and local limits from stopped or pending
writes. The [Core audit](../formal/lean/audit/NativeProof/echo_delivery.py)
compares the observed program with the verified Ofuda, checks the send
instructions and runs 1,021 schedules up to eight bytes plus six handler
cases. Lean replayed 29 observed schedules up to three bytes.

```text
cargo test --locked --offline -p kamotsu --test services_acceptance -- echo_rejects_review_mutations echo_proves_and_runs_without_lean
cargo build --release --locked -p kamotsu --example echo_core
python -B formal/lean/audit/NativeProof/echo_delivery.py --package PACKAGE --observer OBSERVER --ofuda VERIFIED_OFUDA
```

Use the `target/release/examples/echo_core` executable for the host. For
the additional Lean checks, build the audit modules, then run the last
command from `formal/lean` with `lake env python3 -B audit/NativeProof/echo_delivery.py`,
absolute input paths and `--lean`. The first open family is general
correspondence of every compiled connection with the finite history model.
The public progress record alone cannot establish that a host call ran.
No progress or eventual delivery by the network is assumed.

### Echo on Apple ARM64

Build `114865d6…38744c3` replayed 142/142 obligations under `makoto-linear/4`
without Lean and verified the release in a new process. After moving aside
the target directory, a locked rebuild reproduced the lock, executable,
Ofuda and all evidence. The rehearsal used `--unreviewed` and the example's
policy with `allow_partial = true`. Setting it to false refused `main::main`
at step 6 with O0922. The verifier policy must be a separate file. Editing
the packaged `Kotowari.toml` instead gave O0701 at the source check in step 4.
The [acceptance suite](../crates/kamotsu/tests/services_acceptance.rs) checks
both refusals. The same compiler reproduced all 145 files with a temporary
test signature and an external review policy. Both [typed evidence readers](../formal/lean/audit/NativeProof/evidence_read.py)
agreed on 134 wire controls and accepted the 142 Echo certificates and
eight certificates from the `6c845bf1…d56cc88` gate release.

With the evidence cache disabled, all three tests and eight examples passed
in the interpreter and native code for scheduler seeds 0 through 15. ASan
and TSan each ran all 11 cases without a diagnostic on Apple ARM64.
These tests do not enter the server's accept loop. The separate loopback
runs below exercise the released server.

An earlier build replayed 133/133 but the finite server exited before the
last detached worker finished sending. The current program counts closed
connections and wakes the accepting task. A failed spawn closes its own
connection and increments the count too. The test driver checks fragmented
lines, empty lines, unfinished input, a batch of complete lines and two
overlapping clients that finish in reverse order. It reads through EOF and
requires exit code zero. These cases test the actual release executable.
Source replay still does not establish a general network history theorem.

With frozen compiler `0fd83c90…4cad111` on Apple ARM64, an independent
process verified a test signature and Ofuda `4d031751…f42a7d4` before and
after a clean locked rebuild. All 145 files matched, including the lock.
Both binaries returned exactly the complete lines on fragmented input
and on a stream containing an empty line, NUL, 0xff and a trailing byte.
The temporary key tests the protocol and conveys no human approval.

The [handler audit](../formal/lean/audit/NativeProof/echo_core.py)
compares the canonical [observed Core](../formal/lean/audit/NativeProof/echo_core.rs)
and executable digests to the verified release. Its bounded evaluator follows
the handler, line framer, send loop, buffer shift and statistics callback.
It calls the production TCP runtime, requires close before the completion
counter and wakeup, and checks the peer byte streams against the executable.
The two traces passed Lean replay. Eighteen changes to counts, windows,
handles, EOF or output were rejected. The evaluator assumes an already
accepted connection with isolated counters and an uncontended lock. The
test compares output, without inferring the binary's internal call
boundaries or modeling the scheduler.

From `formal/lean` after building the audit modules, supply the paths from a
successful independent verification. The script builds its own observer
unless given `--observer PATH` from the same compiler checkout.

```sh
lake env python3.11 -B audit/NativeProof/echo_core.py --package "$WORK/echo" \
  --ofuda "$WORK/echo/target/release/echo.ofuda" --executable "$WORK/echo/target/release/echo"
```

The [compiled call audit](../formal/lean/audit/NativeProof/echo_calls.py)
also checks the signed receipt itself. On Apple ARM64 it compared the
generated C, host runtime, scheduler and context switch to Ofuda
`4d031751…f42a7d4`. It built a second executable with observations at
accept, receive, send and close. One connection completed while another
had a partial line. Both peers saw the same bytes from both executables.
Lean checked the transfers per connection through EOF and rejected all 18
mutations. Only the instrumented build exposes the internal calls.

```sh
"$MAKOTOC" emit-c --release "$WORK/echo" > "$WORK/echo.c"
lake env python3.11 -B audit/NativeProof/echo_calls.py --package "$WORK/echo" \
  --verifier "$KAMOTSU" --ofuda "$WORK/echo/target/release/echo.ofuda" \
  --generated-c "$WORK/echo.c" --policy "$POLICY" --reviews "$REVIEWS"
```

Use disposable copies of `examples/0.2/echo` and `examples/0.2/net` as siblings
in a new `$WORK` directory, and set `$KAMOTSU` to the absolute compiler path.

```sh
cp -R examples/0.2/echo examples/0.2/net "$WORK/"
root="$PWD"
(
  cd "$WORK/echo"
  export KAMOTSU_EVIDENCE_CACHE=off
  for seed in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do
    "$KAMOTSU" test --sched-seed "$seed"
    "$KAMOTSU" test --native --sched-seed "$seed"
  done
  "$KAMOTSU" test --native --sanitize
  "$KAMOTSU" build --release --unreviewed --native-proofs
  "$KAMOTSU" verify --unreviewed --policy Kotowari.toml target/release/echo.ofuda target/release/echo
  python3 -B "$root/scripts/echo_clients.py" target/release/echo
  cp Kamotsu.lock ../original.lock
  mv target ../original
  "$KAMOTSU" build --release --unreviewed --locked
  diff -r ../original/release target/release
  cmp ../original.lock Kamotsu.lock
)
```

### Source soundness fixtures

Build `da37eb23…bb8efd20` passed **54/54** on Apple ARM64, with 50
ordinary cases and four host cases in separate runs of the same binary.
The new struct invariant test checks a predicate call with a bounded
quantifier and rejects four mutations. Both the source and Core inventories
ran in this qualification.

On Apple ARM64, frozen build `7eaf3295…2a50ae36` passed **53/53** in one
run including ignored tests. Build `44ab9bfd…d7064986` passed 53/53 tests in two
disjoint runs of the same test binary (51 plus two snapshot tests). This
includes the opt-in host tests, sanitizers and inventory checks. The previous
run passed 47/51. The new suite adds snapshot input and allocation controls.

In S2-24 the compiler now infers the return type of a `with_lock` callback
from its use. A mismatched body still fails type checking. Only the assertion
that a later lock observes the previous write remained open, as required.
The four previously failing fixtures now reach the intended checks.

| Fixture | Measured result and boundary |
| --- | --- |
| S2-10 | Both obligations replay in the `Ok` arm of `try_push`. The unchecked read leaves one of two open. Replaying the wrong index or the error arm also fails. |
| S2-18b | 16/16 replay for two reads through one immutable snapshot, including differently sized destinations. A different key reopens exactly the assertion (15/16). Separate captures and output equality also remain open. |
| S2-25 | An error return that skips `close` receives E0665. A client that closes the stream first passed 19/19, independent verification and a locked rebuild. Native loopback returned the expected byte, EOF and reset results. The interpreter refuses network effects with K0507. |
| S2-32a | 2/2 replay for two successful public-key computations with the same input and full output windows. Removing a success guard, changing the input or comparing different tails leaves the assertion open. The native archive restriction still blocks this crypto release with K0102. |

The [version 4 rules](../kotowari/A3-native-linear.md#5-profile-makoto-linear4-02)
separate guarded push, closed constructor and deterministic-result evidence.
The C environment and crypto contracts and their translation remain trusted.
Source replay does not verify the crypto provider or qualify a new platform.

Build `7cdb3e90…e87ff012` replayed all 317 goals in the seven 0.1 fixtures.
The source trees, ordered obligation IDs, classes, goal digests and replay
results matched `6c845bf1…8d56cc88`. On this build the original snapshot and
public-key fixtures replayed 16/16 and 2/2 respectively. The separate snapshot
program with output enabled returned length 5, copied `am` from `amber`
and reported −2 and −22 for absent and invalid names. The interpreter
reported allocation failure at the first reservation. The independent
wire reader checked 424 encoding and binding controls and matched all 16
certificates in the local snapshot release, 11 of them prepared. Independent
verification accepted Ofuda `01b483b7…765ad99` and executable
`47eb7b97…e79dc4e`. The [typed reader checks](native-proof-soundness.md#deterministic-service-results)
covered both the snapshot and TCP releases. A clean locked rebuild
reproduced the snapshot executable, Ofuda, all 16 evidence objects and lock.
All four `services_env` tests and four `services_tcp` tests passed across the
release and harness builds. The original release compiler failed the separate
native example comparison because the harness copied a non-Copy result and
could not initialise an empty vector argument. The corrected harness inspects
active payloads through checked projections and releases owned storage after
the last observation. Build `c8ebeae6…b3637c63` passed all four snapshot
examples in each of the native, ASan and TSan runs with zero skips and
zero disagreements. The environment-aware test driver clears the launcher's
sanitizer options after startup, before starting workers or calling the
program. Ordinary programs still see the environment supplied by the caller.
All ten Core validation controls
and both 0.1 compatibility tests passed. The focused run passed 28
translation, replay and standard-library tests, the closed-vector test
and all three Core intrinsic tests.

Builds `7cdb3e90…e87ff012` and `6223fd29…effa8988` used the same goal
translation. For each build, the seven acceptance reports and the report
for Norito `00df9543` with
SHA-2 `234a3df9` and SIMD UTF-8 `09845600` matched the baseline on all
3,121 ordered IDs, classes, goal digests and replay outcomes. Use
`kamotsu --package PATH --message-format json proof-coverage` for each
package with Lean off the search path. Archive each catalogue revision into
its own sibling directory for the Norito comparison. The separate signed
release tests use their own historical dependencies. Both passed on
`6223fd29…effa8988`, including independent verification, locked
reproduction and rejection of changed inputs. Against `6c845bf1`, the
same build closed 35 more `amount` obligations (240/298) and seven more
`router` obligations (88/101). All 399 IDs were retained and none reopened.

On three NiuePay libraries, `6223fd29…effa8988` reproduced the ordered IDs,
classes, verdicts and Core across both language versions. Each release passed
independent verification and a fresh locked rebuild. These checks cover
`ct_compare` (112), `money/reconciliation` (816) and `money/retail_fee` (336),
for 1,264 obligations per profile. The [full comparison](#niuepay-compatibility)
records all eleven libraries on the earlier build.

The [C snapshot test](../crates/makoto-cgen/tests/runtime/env_snapshot.c)
passed ASan with UBSan and a separate TSan run on Apple ARM64. Cross-linked
binaries passed on Linux 6.12.117 guests for ARM64 and x86-64 in QEMU, each
with both the system musl allocator and mimalloc. These four runs exercise
the runtime functions. They do not check a Linux release recipe. On either
Linux architecture the corresponding runtime command is
`bash crates/makoto-cgen/tests/runtime/linux-musl.sh`.

```sh
cargo test --release --locked --offline -p makoto-front -p ukehi --lib
cargo test --release --locked --offline -p kamotsu --test services_soundness -- --include-ignored
cargo test --release --locked --offline -p kamotsu --test services_tcp -- --include-ignored
cargo test --release --locked --offline -p kamotsu --test services_env -- --include-ignored
cargo test --release --locked --offline -p kamotsu --test services_core --test services_digests
cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored
cargo test --locked --offline -p makoto-core --lib intrinsics::tests
cargo test --locked --offline -p kamotsu --lib -- native_proof::lower::tests package::local::std_link_tests guarded_push guarded_data finite_collections closed_constructor closed_vector host_equality
cargo test --release --locked --offline -p kamotsu --test services_acceptance -- echo_trace:: echo_rejects_send_under_lock every_package_follows_the_conventions
```

### Guarded results and finite collections

On Apple ARM64, build `aba058c8…8c58600` replayed all five
`amount::digit` obligations and both obligations of `amount::@example1`.
The focused digit package replayed 5/5, including two
`makoto-linear/4-guarded-data/1` postconditions. The verifier rechecked
the evidence without search. The locked rebuild reproduced the release
and lock with Lean hidden. The separate full-package run on
`7eaf3295…2a50ae36` kept all 298 ordered goal IDs and digests from
`963d2a7f…e75674b`. All 206 previous proofs stayed closed. The closed
constructor rule supplied 32 more and guarded data supplied two.

For a successful match, build `770f05ca…2823aa15` proved
`router::request` (2/2) and `router::bytes` (4/4) on the complete source.
Use `guarded_data_requires_a_matching_success_guard` for the six-goal
standalone package with the allocation grant and verifier policy from
`router`. The release verified independently and its locked rebuild
matched byte for byte. Requiring an extra byte in the copied vector left
`main::bytes#s13.postcondition.1` open. Verification using the default
policy without the allocation grant correctly refused the artifact.

For returned records, use the source in
`guarded_data_follows_unconditional_views_in_a_returned_record`.
The release on build `b9f1a053…191ca1b8` replayed 9/9, including the
returned body's length bound. The verifier accepted every witness and
a clean locked build matched the release and lock with Lean hidden.
A program that only grows the vector no longer emits an unused static
free helper. Replacing `<=` with `<` in the length bound reopened two
postconditions and stopped release. Calling this function in `main`
and dropping the response also passed 10/10 on `521aa5c3…4dfb9551`.
The independent printer matched all 19 statements and their identities.
For these and the 101 router witnesses, both typed readers agreed on
256 controls and accepted all 120 certificates. The independent Lean
encoder matched 85 Rust-checked serialized encodings.

Build `ef599fcc…2a2738` replayed 11/11 under
`makoto-linear/4-finite-collections/1` on the source in
`finite_collections_rebuild_support_and_reject_a_changed_lookup`.
It checked repeated keys, removal, missing values, map domains, set
membership and equality in different insertion orders. A clean locked
rebuild reproduced the release, including all eleven evidence objects.
The companion verifier accepted 11/11 without search. Lean elaborated
the generated definitions and all eleven propositions with `Makoto.V2`
imported. The typed Rust and Lean readers agreed on 231 controls and
accepted the 16 certificates from the two focused releases. The independent
printer reconstructed every statement and matched all 16 goal, evidence
and base digests. Changing the overwritten value, assuming an arbitrary
key equals a specific key and inserting a value with a zero divisor each
left the expected obligation open. Neither fixture establishes
a general symbolic map invariant or the `kvstore` release.

Run the item probes on a disposable copy of the package. For each focused
release put the corresponding test source in `src/main.mkt` in a temporary
0.2 package with `makoto-linear/4`. Hide Lean and elan during both builds
and verification. Save the first release directory and lock before the
locked rebuild and compare every file.

```sh
kamotsu --package "$amount" prove --native-proofs --item amount::digit
kamotsu --package "$amount" prove --native-proofs --item 'amount::@example1'
cargo test --locked --offline -p kamotsu --lib -- guarded_data finite_collections
kamotsu --package "$pkg" build --release --native-proofs --unreviewed
kamotsu --package "$pkg" verify --unreviewed --policy "$pkg/Kotowari.toml" "$pkg/target/release/$name.ofuda" "$pkg/target/release/$name"
kamotsu --package "$pkg" build --release --locked --unreviewed
python3 -B formal/lean/audit/NativeProof/statement_carriers.py --mutations
python3 -B formal/lean/audit/NativeProof/well_formed_types.py --mutations
python3 -B formal/lean/audit/NativeProof/evidence_read.py --ofuda "$pkg/target/release/$name.ofuda"
```

### Owned values in kvstore

#### Closing the write and delete obligations

Build `7e367121…22213633` replayed **1,981/1,981** on Apple ARM64 with
Lean hidden and the evidence cache disabled. Its store source tree was
`sha256:20059ab9d6a425b539e8339ffafb17e3b10ba672b9a606c9f6315288460a6ea5`.
Against 1,121/1,132, all 1,069 shared IDs retained their order, class and
proved status. Thirty-four digests changed. The edits removed or renumbered
63 IDs, including all eleven open ones, and added 912. The full new inventory
includes 75 obligations for `put`, 46 for `delete` and 23 for `undo`.
The [result lemmas](../examples/0.2/kvstore/src/kvstore.proof.mkt)
separate the success and error tags from the map equations. At deletion the
implementation shows that its returned Boolean equals membership in the old
map before proving the result contract. All public postconditions remain
in force.

The [map and sequence fixture](../crates/kamotsu/tests/fixtures/collection_updates.mkt)
has six obligations. Its clean locked rebuild matched every file.
The [replay tests](../crates/kamotsu/tests/linked_countdown.rs) replace
the weights in each of the four prepared witnesses with zeros, recompute
both evidence references and require K0402 for the original obligation.
The three map identities use direct translation and the read after the
splice uses contextual translation. Reversing the key condition, asserting
membership instead of absence or reading index zero instead of the given
index prevents publication.

The standalone collection library replayed 1,575/1,575 on this build.
The specification policy still rejected the release with K0303. The same
missing examples also stopped ordinary compilation of `kvstore` at K0208.
The [nine table examples](../std/collections/src/collections.spec.mkt)
exercise all four public methods, including replacement and lookup through
a collision. All 42 new obligations passed in focused checks. Reversing
either negative example for the colliding key or the returned old value
opens just its third example obligation. The [library test](../crates/kamotsu/tests/services_std.rs)
checks the release policy in addition to proof coverage.

```sh
cargo test --locked --offline -p kamotsu --test linked_countdown
cargo test --locked --offline -p kamotsu --test services_std -- owned_table
cargo test --locked --offline -p kamotsu --test services_acceptance -- kvstore_
cargo test --release --locked --offline -p kamotsu --test services_acceptance kvstore_passes -- --ignored
```

#### Store ranges, lookups and rollback

The [history proof](../examples/0.2/kvstore/src/kvstore.proof.mkt)
uses the exact recursive equation only for a well-formed map and a
present, well-formed node. A write followed by restoration must use
the same map and key and supply the old lookup, including absence.
The [two prepared profiles](../kotowari/A3-native-linear.md#one-linked-fold-step)
have separate identities. The [release test](../crates/kamotsu/tests/linked_countdown.rs)
checks seven obligations with Lean hidden, reproduces the artifact,
lock and evidence bytes from a clean build, and rejects both a wrong
key and an omitted absence condition. Changing the weights of any of
the three new witnesses and recomputing their references must fail
verification with K0402.

On the `ad72d7d4…9acdf847` compiler the linked-map release verified
**7/7** with no assumptions. The independent readers agreed on 571
controls and all seven certificates. All three zero-weight witnesses
were rejected after their digests were recomputed. The two altered
programs each left one goal open and produced no release.

The [collision test](../crates/kamotsu/tests/fixtures/kvstore_collisions.mkt)
uses three keys in bucket 1. It overwrites `a`, deletes the absent key
`i`, then undoes just that deletion. Both `a` and `e` must still hold
the same values. Deleting `a` must preserve the bytes that `get` returns
for `e`. After undoing all writes, one more undo must report an empty
history. The ordinary run took no retries. Each of the **41** single
allocation failures caused exactly one retry.

The [failure control](../crates/kamotsu/tests/services_acceptance.rs)
pushes a history node when growing the table fails. For a fresh key this
preserves both the empty map and its origin. The interpreter caught the
extra step at the sixth postcondition of `put`. In a disposable copy,
inserting `push_node(&mut s, b);` just before `return failure;` left
two goals open under `prove --native-proofs --item kvstore::put`. Both
`s65.postcondition.4` (origin) and `s65.postcondition.6` (history)
reached the observation limit. Only the history clause failed at runtime.

A positive example checks that its contract allows a particular result.
The [execution test](../crates/kamotsu/tests/services_acceptance.rs)
also checks that each stated result and final mutable argument actually
occurs. With allocation available, `push_byte` appends the byte. Failing
the first allocation produces the other stated outcome, `Err(AllocError)`
with the original vector unchanged.

A separate [three-entry chain](../crates/kamotsu/tests/services_std.rs) exercises
replacement and removal in the middle, changes the copied bytes and
checks that both neighbors survive. The test requires replacement
and a missing-key lookup to succeed once their inputs are ready.
These are execution checks. The public table contracts allow allocation
errors without prescribing how many allocations an operation makes.

The [independent lookup proof](../formal/lean/audit/NativeProof/StoreLookup.lean.inc)
uses the original `chain_valid` and `include_entries` declarations. It
proves the choice of bucket, the result of a hit or miss and the copied
bytes at the return site. It also checks the allocation error. Use
`kvstore_decrease.py` below to check these statements together with
the history proofs. See the [scope of this audit](native-proof-soundness.md#store-result-lookup-and-path-rules).

The [independent update proofs](../formal/lean/audit/NativeProof/StoreWrites.lean.inc)
use the guarded folds to check placement, uniqueness and the entire map
after an append, replacement or removal. They also cover unchanged
entry sequences with different capacities. The [return proofs](../formal/lean/audit/NativeProof/StoreReturns.lean.inc)
check all six insertion and both removal postconditions. These Lean
theorems are maintainer checks. Each obligation still needs a native
witness for release.

On Apple ARM64, build `ad72d7d4…9acdf847` replayed **1,121/1,132**
on source tree
`sha256:80985d06660180c3f10cadee869c19f3fe7690113c0a6bdff88b16219c75103b`
with Lean hidden and the evidence cache disabled. All three recursive
declarations were admitted. The local release stopped at K0301 with the
same eleven postconditions in order and published no executable or Ofuda.
The interpreter passed three tests and 25 examples, and the tests passed
at all twelve allocation failure positions with no unknown checks.

* `kvstore::put#s64.postcondition.1` was the first open goal. Six goals
  in `put` and two in `delete` exceeded the native datatype observation
  limit. The original table validity calls, rollback and undo replayed.
* Two insertion goals concerned table validity and the new view.
  One removal goal required both validity and the updated view.
  The same three goals were open in `std/collections` alone, where
  **734/737** replayed. All 14 obligations of `try_get_clone` passed.
  A forced miss and an omitted byte copy each opened a postcondition.

The [store invariant](../examples/0.2/kvstore/src/kvstore.spec.mkt)
requires valid bucket placement and unique keys. A mutation moves the
table into a local and installs a valid empty table. It puts the updated
table back before examining the result, including allocation failure.
This keeps the invariant at every store write and avoids lending a field
whose mutation could invalidate the enclosing record. Version 0.2
permits calls and bounded quantifiers in refinement predicates. The
0.1 Core and proof gates both reject these predicate forms.

The preceding `082fff08…80bb0f05` build replayed **650/666** on
`sha256:dc59cbc4145a48a2d97a75bfd769e80eeb3a23e9e563655fa4d72df73e53db43`.
Of 604 shared IDs, all 602 previously proved goals replayed and two
closed. The new definitions changed every shared goal digest. The edits
replaced 62 IDs, including 48 previously proved goals, and added 528.
The seven arithmetic fixtures and pinned Norito retained the same
ordered IDs, classes, goal digests and verdicts on all 3,121 goals.

The [chain append helper](../std/collections/src/collections.mkt) reserves
one slot on the selected vector before pushing an entry. It preserves
the previous sequence on failure. All five helper obligations replayed.
[Replacing the reservation](../crates/kamotsu/tests/services_std.rs)
with an unconditional success flag left just
`collections::append_entry#s7.precondition.1` open in the helper.

For the 666-goal build, against the **646/663** report on `deed7c6f…a7098f63`, all 655 shared
IDs kept their order, class, digest and verdict. Six of the eight
replaced IDs were open. Five of the eleven new IDs are open. The call
to `vec_push` now has a proof for its capacity requirement. The open
insertion postconditions remain. The 663-goal source tree was
`sha256:8e681cf535aa614ee6791177262e77c1655193f19495142874bfe2c1f2f11d5a`.

The [write and delete proofs](../examples/0.2/kvstore/src/kvstore.mkt)
now establish the saved lookup at the new history head. Before moving
a successful read into the node, `copied_lookup` relates its payload
to the old view. On both paths `pushed_lookup` ties the saved key,
value and previous tail to the actual node pushed. All nine helper
goals replayed. Replacing the saved value with `None` opened the third
precondition of `pushed_lookup` in each operation. A changed key in
the lemma also failed. These proofs rely on the table contracts.

Build `deed7c6f…a7098f63` previously replayed **628/647** on
`sha256:a79ec16940f3d52b6a5a387c5798059cf1cb716ecb4787be77e1d5cfb3b742ec`.
All 609 shared IDs retained order, class, digest and verdict. Only
`put` and `delete` lost IDs. Of 38 replaced IDs, five were open. Among
54 new IDs, the three open ones correspond to the renumbered insertion
precondition and two origin postconditions. The saved lookup now replays
at `kvstore::put#s65.postcondition.5` and `kvstore::delete#s45.postcondition.3`.

The [UTF-8 append proof](#owned-strings) closed the last string goal in that 647-goal run.
Compared with **503/523** on `1eca17b9…46a25378`, all 521 shared IDs
retained their order, class and verdict. One digest changed. Both
success postconditions moved from statement 10 to 11. All 126 new
IDs replayed, including the proof of the lemma used at the call site.

The [table constructor](../std/collections/src/collections.mkt) proves
that all four freshly constructed bucket vectors have length zero.
The empty chain is valid at any bucket index, and folding it leaves the
map unchanged. The two helper lemmas replayed 2/2 and 14/14 and the
constructor replayed 5/5. The [undo proof](../examples/0.2/kvstore/src/kvstore.proof.mkt)
links the saved entry to the restored lookup for both a previously
present key and a previously absent one. The caller now proves the
successful undo assertion from the contracts. All 21 caller obligations
replayed. Requiring the second byte after undo or requiring presence when
the first allocation failed each opened just
`main::undo_restores_the_previous_view#s20.assert.1`.

In the step from **458/480** on `d2706ea1…40d3f99b` to **503/523**, all
472 shared IDs retained order, class and replay result. Five changed
digest. The eight replaced IDs include the old table construction
postcondition and successful undo assertion. All 51 new IDs replayed.
That earlier run measured source tree
`sha256:6a2743d86f8fe618439f3912a9f2b4cbb4bcac1321510930ff1da4c232ea9dd1`.
Before the lookup and undo edits, the same binary replayed 446/470.
All 459 shared IDs kept their order, class, digest and verdict. The
11 replaced IDs include the old lookup assertion and undo return
refinement. Both now replay. The 21 new IDs include two open goals
renumbered in `undo`, at statements 8 and 25.

Against the 266/340 run on `94ce9314…8aa18a9b`, 258 IDs are shared.
Of these, 75 changed digest, 35 changed from open to replayed and
none changed from replayed to open. The source edits removed or
renumbered 82 old IDs and introduced 408 IDs. The comparison counts
those separately. All 317 compatibility goals and all 2,804 goals of
the pinned Norito package retained the same ordered IDs, classes,
digests and replay verdicts on `082fff08…80bb0f05`. Both signed
Norito revisions passed release, independent verification, clean
locked rebuild and mutation controls on this compiler.

That same executable built, verified and reproduced the locked outputs
for `fees`, `router`, `echo`, `split`, `amount` and `sorted`, with
2,197 obligations in total and empty assumption ledgers. The Rust and
Lean readers agreed on 411 controls and read all 2,405 certificates
from those services, the full string library and the two-bucket control.
These are local S0 rehearsals using `--unreviewed`. Review and the
separate machine-code qualification remain outside this result.

Build `d2706ea1…40d3f99b` also matched all 3,121 original fixture
and pinned library entries by ordered ID, class, goal digest and
replay result. This run used the three revisions in
[`sources.toml`](../libraries/sources.toml) with no local SHA-2 changes.

#### Lookup and undo in the linked store

The [demo](../examples/0.2/kvstore/src/main.mkt) now checks both writes,
both returned byte strings, the miss, deletion and undo. A failed read
after deletion used to print an error and continue to a successful exit.
At allocation 21 the expected transcript is now `green\nout of memory\n`
and the exit status is 1. The [execution tests](../crates/kamotsu/tests/services_acceptance.rs)
check the clean run and all 28 failure positions, independently of the
12 positions in the package test suite. The compiled tests substitute
a counting allocator in a temporary translation unit.

The [specification](../examples/0.2/kvstore/src/kvstore.spec.mkt) gives
`get` a separate [allocation guarantee](../kotowari/01-language.md#errors-conditional-on-allocation-failure-02).
An unconditional error or an error after successful key conversion
alone fails with E0705. The [trace audit](../formal/lean/audit/NativeProof/get_allocation.py)
projects three validated Core bodies. It tracks the key, chosen bucket
and index, copy lengths, returned bytes and branch order. Eight dataflow
changes were rejected. Two reversed guards and an incorrect miss produce
Lean counterexamples. These supplementary checks add no Ukehi IDs.

The [byte-vector proof](../formal/lean/audit/NativeProof/ByteReserve.lean)
compares the 64-bit process growth calculation with the interpreter's
checked addition. The [compiled comparison](../formal/lean/audit/NativeProof/byte_reserve.py)
matched 12,546 small cases and 193 boundary cases and detected five
altered C helpers. It also runs the interpreter's allocation counter
through six reservations. The explicit failure list rejects attempts
zero and two and allows attempt one despite a conflicting single-failure
policy. Overflow, a request within capacity and a size refusal leave
the counter unchanged. Large synthetic requests never reach the system
allocator. The [read proof](../formal/lean/audit/NativeProof/ReadReserve.lean.inc)
derives the exact number of allocator calls from the measured lengths.
For the six-byte demo key, a miss and an empty hit each need one call.
Only the miss permits undo after deletion.

The interpreter used to allow up to 2^62 **elements** where generated C
allows 2^62 **bytes**. A store entry contains two 24-byte vector headers.
The last admissible capacity is 96,076,792,050,570,581 entries. One
more would exceed the budget by 32 bytes. The old interpreter could
report success or consume a failure intended for the next allocation.
The [layout calculation](../crates/makoto-interp/src/layout.rs) now
accounts for padding, array lengths and nullable pointer representations.
The [growth proof](../formal/lean/audit/NativeProof/WideReserve.lean)
checks the size guard, doubling, copying and space for the next append
for every positive 64-bit stride. For example, at a full capacity of
48,038,396,025,285,291 entries the next append can request exactly one
more slot. Doubling would be too large.

The [source tests](../crates/kamotsu/tests/services_reserve.rs) use
20 element types at their last admissible count and one above it.
The extracted Rust decision matched 11,869 additional cases. The
[generated C test](../formal/lean/audit/NativeProof/wide_reserve.py)
checked 11,195 growth decisions, including 791 boundary cases, and
detected six changes to growth, copying and ownership. Its allocator
refuses synthetic large requests before calling the host. Both the
[C test](../formal/lean/audit/NativeProof/wide_reserve.c) and the
[interpreter test](../formal/lean/audit/NativeProof/wide_execution.rs)
follow five colliding keys through 15 operations and 54 allocation
refusals. Each retry starts from the state left by the preceding
failure. The checks cover bucket order, values, capacities and the
entire undo list. Reserving two slots on the first insert satisfies
the minimum-capacity contract but fails the execution check.

The interpreter is part of the trusted bootstrap. Apple ARM64 build
`065d4a94…76aaa8c0` uses the same proof profile and embedded checker
as `acb6021b…e34c5cc3`. The verifier independently accepted all 2,031
witnesses for Ofuda `1ad26d36…66d8b002` without a cache or proof search
and reproduced executable `d911a64b…c06fc89d`. The two readers again
agreed on 616 controls and all 2,031 released certificates. The
[interpreter audit](../formal/lean/audit/NativeProof/runtime_refinement.py)
checks the complete initializer, including the empty layout cache.
It rejected 20 changed Rust inputs. Five more edits broke the
[verdict proofs](../formal/lean/audit/NativeProof/RuntimeRefinement.lean),
including acceptance of an inconclusive run and treating a resource
limit as a Boolean rejection. A proof of correspondence for every
accepting Rust execution remains open.

The default [Core audit](../formal/lean/audit/NativeProof/core_witness.py)
matched the pinned 53,016 bytes and the four reachable typed functions
in the live interpreter. It checked 47 verdicts with the mutable values
and step counts, ten symbolic paths and the signed matrix theorem.
The [module check](../formal/lean/audit/NativeProof/check_modules.py)
compiled and independently replayed all 347 NativeProof modules.

All 6,975 rows in the eleven coverage reports retained their ordered
IDs, classes, goal digests, translations, evidence profiles and replay
results. This includes 317 fixture rows, 2,804 in pinned Norito and
3,854 in the three linked and standalone checks. Packages share some
goals. The new toolchain changed the store's replay base and the
digests of all 2,031 witnesses. Two witnesses with zeroed weights and
recomputed digests failed replay with K0402. Removing the allocation
guarantee alone changed the source and interface identities and failed
verification with O0701.

The locked rebuild reproduced the lock, executable, Ofuda and witness
bytes. Both signed Norito revisions passed together using the historical
Git objects. The test finishes each Git export before extracting the
archive so failures identify the revision and the command that failed.
The [linked ARM64 run](arm64-qualification-inventory.md#store-demo)
retained the same execution results on all 29 traces, including 26 reads.

The [layout arithmetic](../formal/lean/audit/NativeProof/LayoutArithmetic.lean)
proves that field offsets use the least aligned address and that the
checked record, union and array calculations preserve the mathematical
result when it fits. The [element proof](../formal/lean/audit/NativeProof/ElementLayout.lean)
lifts this to finite graphs of representations. A pointer to a recursive
type needs only the pointer layout. A second layer of `Option` around
a nullable pointer needs its own tag. On the modeled 64-bit ABI, the
derived stride gives the same growth decision for every representable
element size. An unrepresentable size cannot wrap into a smaller request.

The [layout audit](../formal/lean/audit/NativeProof/layout_cases.py)
matched 153 distinct source types to their Core parameters and generated
C names. It compared the interpreter with `sizeof` and `_Alignof` in
checked and release C. For the linked store it checked all 14 declared
types, both reservation specializations and all six growth sites.
Lean and `leanchecker` checked 169 layout results and the two specialized
growth theorems. The controls detected four changed C layouts, two changed
growth calls, two substitutions that preserved size and alignment, and a
by-value cycle. The linked `--prove-all` command below runs this audit.

The [cache proof](../formal/lean/audit/NativeProof/LayoutCache.lean)
checks the result of any sequence of requests on one fixed graph. It
distinguishes an absent entry from a stored overflow. A lookup preserves
all earlier entries, including failures. Each of the 169 layout results
also holds after arbitrary earlier requests. The
[Rust probe](../formal/lean/audit/NativeProof/layout_cache.rs) observed
the private map on 14 linked declarations and a validated extension
with 20 declarations in total. It checked 34 cold and 136 interleaved
queries. Five controls cover a stale slot across programs, an oversized
first field, a zero-length array, a nullable pointer refinement and
an atomic integer with a refined payload. Erasing the last refinement
preserves the size but skips a cache entry. The graph now retains it.

To retain the observations for a captured store, run the following from
`formal/lean` with `store` pointing to its `core.json` and `process.c`
directory and `output` naming a new directory.

```sh
lake env python3 -B audit/NativeProof/layout_cases.py --release --store "$store" --export "$output"
```

The [search proof](../formal/lean/audit/NativeProof/SearchRead.lean.inc)
instantiates the read model with four chains. It proves reduction of
the polynomial hash, byte equality, first matching index and the exact
payload or miss for the selected chain. It allows arbitrary collisions
and duplicate keys. The [Core comparison](../formal/lean/audit/NativeProof/search_read.py)
checks the five executable bodies, including the two string accessors.
It rejected a changed multiplier, comparing one key with itself, and
using the advanced cursor for either the access or the returned index.

The [loop projection](../formal/lean/audit/NativeProof/search_execution.py)
keeps the saved and incremented cursors separate. The
[execution proof](../formal/lean/audit/NativeProof/SearchExecution.lean.inc)
checks the guard, each reached access, arithmetic bounds, early returns
and normal exits for arbitrary byte keys and chains within the length
bounds. It distinguishes an execution fault from a successful miss.
Lean also computed a counterexample for each of the four edits above.

The [table proof](../formal/lean/audit/NativeProof/TableUpdates.lean.inc)
connects first-match search to the specification's last-write fold over
all four chains. Every entry must hash to its own bucket and each key
must occur at most once there. Dropping either condition gives a checked
counterexample. Replacement, insertion and removal preserve both
conditions. A refused append leaves the table and selected capacity
unchanged. Writing the previous value back successfully restores every
lookup, even if a removed entry moves to the end of a chain. The
[Core checks](../formal/lean/audit/NativeProof/table_updates.py) cover
eight update functions and six heap specializations. Nine changed
operands or branches were rejected.

The [copy proof](../formal/lean/audit/NativeProof/ByteCopy.lean) uses
the capacity guaranteed by a successful reservation. It checks the
destination range, concatenated bytes, unchanged capacity and the empty
case with no memory transfer. The
[process controls](../formal/lean/audit/NativeProof/byte_copy.c)
ran 1,054 lookups and 5,814 append-and-clone cases against generated C.
They cover colliding keys, empty keys and values, refused requests and
an attempted change to a returned copy. Those cases also passed with
AddressSanitizer and UndefinedBehaviorSanitizer. The
[driver](../formal/lean/audit/NativeProof/byte_copy.py) detected a changed
copy at each of the four sites. Those sites still borrow shared places.
The emitter also accepts a package constant as the slice source. A
separate source pin checks this path, including the zero count for an
empty constant. The four-site proof does not establish general lowering
of package constants.

The [caller proof](../formal/lean/audit/NativeProof/DemoExecution.lean.inc)
instantiates all six comparison obligations at their reached loop states.
For any two valid byte slices, the comparison succeeds exactly on equal
contents. For arbitrary store replies, the demo stops at the first
unexpected reply. The proof checks the calls, printed bytes and status,
including the [failure after deletion](../formal/lean/audit/NativeProof/ReadDisplay.lean.inc).
Four altered loops fail projection. Returning true on error or ignoring
the middle result gives a checked counterexample.

The [stateful demo](../formal/lean/audit/NativeProof/DemoTable.lean.inc)
uses the same projected caller, starting with four empty chains and an
empty history. It derives the read replies, output, exit code and request
sizes for the clean run and each of the 28 possible first refusals.
Deleting `colour` keeps one free slot. Undo can reuse it. Discarding
that capacity moves failure 27 from the final read to undo and removes
the error line. Forgetting the saved value makes the last read a miss
even with every allocation granted. Lean checked both counterexamples.
Run `kvstore_controls.py --release --lean --sanitize` below for the
search, table and stateful caller proofs.

The December 14 rerun with build `065d4a94…76aaa8c0` reproduced all
eleven coverage reports byte for byte. Lean and `leanchecker` checked
the 997 collection lemmas in both packages and all 2,031 linked store
IDs. The remaining-ID file was empty. The 29 regenerated traces and
the linked simulation report also matched the previous run byte for
byte. These execution proofs add no native obligations or assumptions.

**Histories and retries.** The [public operations](../formal/lean/audit/NativeProof/HistoryRun.lean.inc)
carry all four chains, their capacities and a stack of saved keys, values
and depths. The [sequence proof](../formal/lean/audit/NativeProof/HistorySequences.lean.inc)
compares arbitrary put, delete and undo attempts with a reference that
saves entire maps. Erasing failures leaves the exact final state and
the successful replies unchanged. A missing delete records an undo
node. An empty undo returns false without allocating. The
[read proof](../formal/lean/audit/NativeProof/HistoryReads.lean.inc)
permits `get` between any two attempts, including after errors. It
derives the value length bounds and checks the reply and allocation
count for any answers to the key and value reservations.

The [failure proof](../formal/lean/audit/NativeProof/HistoryFailure.lean.inc)
characterizes each refused request and the preceding request sizes.
It also accounts for the depth limit and the size limits on copies
and new table entries. The [capacity proof](../formal/lean/audit/NativeProof/HistoryCapacity.lean.inc)
shows that every saved map still fits after any history from `new`.
If undo must reinsert a key, that bucket has a free slot. Only the key
copy and rebuilding the saved value can request storage. Granting those
requests and undoing once per remaining node restores the empty map.
The [ownership proof](../formal/lean/audit/NativeProof/HistoryOwnership.lean.inc)
accounts for each issued node exactly once, including a temporary node
discarded after a failed insertion. Undo can change chain order. A
refused operation keeps the same live node identities and order.

The [Core observer](../formal/lean/audit/NativeProof/history_core.py)
rejected 24 changes. The [interpreter](../formal/lean/audit/NativeProof/retry_execution.rs)
and [instrumented C](../formal/lean/audit/NativeProof/retry_execution.c)
ran a single sequence of **83 calls**. It includes 23 completed operations
and all 60 possible individual refusals along those operations. Each
retry uses the returned store. The sequence reaches all four buckets,
three colliding keys and ten live nodes. Thirteen refusals occur during
undo. Six insertions allocate a node before growth fails. All 17 issued
nodes were released. Separate Core controls set a singleton's depth
near the unsigned 64-bit limit and exercise successful pushes, six
allocation-free rejections, five refused undos and three successful
undos. They do not require constructing a stack of that length.

The [combined replay](../formal/lean/audit/NativeProof/HistoryReplay.lean.inc)
joins each observed transition to the next, checks the allocation
ledger and derives the 23-call replay with failures removed. Lean
checked four altered snapshots. The [C checks](../formal/lean/audit/NativeProof/retry_c.py)
reject two changed cleanup paths and ten altered records. Run
`kvstore_controls.py --release --lean --sanitize` as below. The optional
`--export-history DIR` retains the Core, generated C, snapshots,
allocation events and generated Lean sources in a new directory.

**Executing undo and restore on December 15.** The two Core projections
cover [`undo`](../formal/lean/audit/NativeProof/undo_core.py) and
[`restore_into`](../formal/lean/audit/NativeProof/restore_core.py).
Lean [executes the caller](../formal/lean/audit/NativeProof/UndoCore.lean.inc)
with the original map, a temporary empty map and a chain of owned boxes.
The [callee](../formal/lean/audit/NativeProof/RestoreCore.lean.inc) chooses
between removing the key and rebuilding a saved value. The proof follows
the moves, returns and cleanup for all replies, including early errors.

The [composition](../formal/lean/audit/NativeProof/RestoreExecution.lean.inc)
connects those branches to the [key clone](../formal/lean/audit/NativeProof/RestoreClone.lean.inc),
[byte pushes](../formal/lean/audit/NativeProof/RestoreCopy.lean.inc) and table
updates. The [cost proof](../formal/lean/audit/NativeProof/RestoreCost.lean.inc)
matches the exact request prefix for every refusal index. For example,
copying three bytes requests 1, 2 and 4 bytes. If the second request
fails, only 1 and 2 are issued and no partial vector escapes.

The [replay proof](../formal/lean/audit/NativeProof/HistoryReplay.lean.inc)
also covers undo after any legal sequence from the empty store with a
balanced ledger. It derives the exact refusal condition and proves that
an error restores both the input state and its ledger.

The 83-call replay runs the projected caller for **all 25 undo attempts**.
Of the 24 that called restore, eleven popped the head and thirteen
rolled back. The remaining attempt found an empty history and skipped
restore. The replay checks the request sizes, replies, final store and
ledger. Lean checks ten edited instruction sequences. The projection
also rejects a map swap substituted for a history swap. Reproduce with
the same `kvstore_controls.py --release --lean --sanitize` command.

**Executing writes and removing retries on December 15.** The
[write projection](../formal/lean/audit/NativeProof/edit_core.py) retains
both bodies, including the early returns, moves and drops. Lean
[executes them](../formal/lean/audit/NativeProof/EditCore.lean.inc) for
arbitrary replies from their callees. It also executes
[`next_depth` and `push_node`](../formal/lean/audit/NativeProof/EditHelpers.lean.inc).
The [write proof](../formal/lean/audit/NativeProof/EditExecution.lean.inc)
threads the remaining failure index through each request. The
[library comparison](../formal/lean/audit/NativeProof/EditLibrary.lean.inc)
checks key conversion and the lookup of a saved value against the same
projected callees used by reads. A missing key causes no value copy.

The [combined proof](../formal/lean/audit/NativeProof/ProjectedHistory.lean.inc)
covers any finite legal sequence of put, delete and undo from a valid
state with a balanced ledger. Each request prefix agrees with the
prediction made before the call. Removing errors and
[granting every remaining request](../formal/lean/audit/NativeProof/HistoryGranted.lean.inc)
preserves the final store, successful replies and request sizes in order.
The [identity proof](../formal/lean/audit/NativeProof/HistoryRenaming.lean.inc)
fixes initial identities and matches surviving boxes in issuance order.
It preserves the live chain and pop order after removing the temporary
boxes discarded on failed edits.

| Projected body | Attempts | Refusals | Completed without a refusal |
| --- | ---: | ---: | --- |
| Put | 48 | 40 | 8 writes |
| Delete | 10 | 7 | 2 hits and 1 miss |
| Undo | 25 | 13 | 11 pops and 1 empty history |

The Core interpreter and generated C under ASan and UBSan reproduced
the 83 calls and independently ran all 23 operations without failures.
The [second replay](../formal/lean/audit/NativeProof/CleanReplay.lean.inc)
checks each snapshot, reply and allocation event. Its 60 requests
totalled 1,346 bytes. All 11 nodes were released. The first run issued
226 requests and released 17 nodes. Calls 2, 13, 18, 27, 33 and 40
each obtained a box before a later allocation failed. Each released
that box immediately and kept the original store.

The [identity comparison](../formal/lean/audit/NativeProof/HistoryAgreement.lean.inc)
recomputes the discarded tokens from the retrying operations. In order
of release they were 1, 4, 6, 8, 10 and 12. It proves that the remaining
tokens correspond to the clean run in issuance order, including the
early pop of the second clean token before the third was allocated.

**Connecting the copy routines on December 15.** Lean now follows both
[String constructors](../formal/lean/audit/NativeProof/CloneCore.lean.inc)
and the [indexed copy loop and single-byte push](../formal/lean/audit/NativeProof/ByteLoop.lean.inc).
The [call proof](../formal/lean/audit/NativeProof/StoreCalls.lean.inc)
uses these projections for the two key conversions in a write, the
input value of a put, the saved key on undo and any restored value.
The saved-value lookup during put uses the read projection and a bulk
reservation. A failed push returns the requests issued before stopping.

The [store replay](../formal/lean/audit/NativeProof/StoreReplay.lean.inc)
checks both recorded sequences with those callees. Its theorem
`from_empty` covers every finite put, delete and undo history with
valid keys and put lengths below 2⁶⁴. It derives the saved-value size
bounds and compares the result to a reference that stores whole maps.
The theorem also checks the request prediction, retry equivalence and
identity correspondence. See the
[assumptions](native-proof-soundness.md#store-result-lookup-and-path-rules)
for the byte representation and storage model.

Run `kvstore_controls.py --release --lean --sanitize --export-history DIR`
as below. Lean checks six altered writes, four changes to depth or
linking, six changed String paths and seven changes to copying or
pushing a byte. The C harness rejects 19 altered observations and three
cleanup changes. To repeat the 714 [projection controls](../formal/lean/audit/NativeProof/edit_controls.py)
alone, run `python3 -B formal/lean/audit/NativeProof/edit_controls.py --core DIR/core.json`.
Of 117 individual instruction omissions, both missing table updates
were rejected and the other 115 changed the projection. Including
those two updates, 599 invalid cases were rejected.

**Executing public table mutations on December 15.** The store replay
now starts with [both projected constructors](../formal/lean/audit/NativeProof/FreshCore.lean.inc).
The [public methods](../formal/lean/audit/NativeProof/MutationCore.lean.inc)
run the hash and search loops, then call the projected
[append](../formal/lean/audit/NativeProof/AppendCore.lean.inc) or
[replacement and removal](../formal/lean/audit/NativeProof/SelectedCore.lean.inc)
helpers. For every valid table and key, the
[execution proof](../formal/lean/audit/NativeProof/MutationExecution.lean.inc)
predicts the returned payload, ordered contents and capacities of all
four buckets, and any request for storage. A refused append leaves
the whole table unchanged. Put, delete and undo use the same proof.

The [C replacement proof](../formal/lean/audit/NativeProof/ReplaceC.lean.inc)
needs a valid index. With two entries the generated guard redirects
index 3 to index 1, whereas the Core projection faults. Search proves
the required bound at every call. The [removal proof](../formal/lean/audit/NativeProof/EraseMove.lean.inc)
checks the saved entry, 64-bit byte count, overlapping move and shortened
length, including a zero-byte move when removing the last entry.
[Substituting both C projections](../formal/lean/audit/NativeProof/SelectedCalls.lean.inc)
preserves execution for all legal store histories from the empty store
with representable input lengths, including the 83 and 23 recorded calls.

The [direct replay](../formal/lean/audit/NativeProof/TableReplay.lean.inc)
feeds each returned table into the next of 35 calls. It replaces all
five positions in one collision chain and distinguishes a missing key
from an empty value. The 21 insert attempts produced ten new entries,
six replacements and five refusals. The 14 removals included ten hits.
The [C harness](../formal/lean/audit/NativeProof/table_cases.c) checks
the identities of the live buffers as well as the results. Seven of
twelve requests succeeded, granting 864 of 1,632 requested bytes.
All buckets ended empty with capacities 1, 8, 1 and 1.

Run `kvstore_controls.py --release --lean --sanitize --export-history DIR`
as below. The export includes `table_cases.json` and `table_requests.json`.
Lean checks 28 changes to the nine Core bodies, fourteen changes to
the projected C helpers and four altered observations. The direct C
harness rejects nine altered observations and five changed programs.
To repeat the [511 projection controls](../formal/lean/audit/NativeProof/table_projection_controls.py),
run `python3 -B formal/lean/audit/NativeProof/table_projection_controls.py --core DIR/core.json`.
It rejects 443 invalid cases, including every single-statement omission
in the seven mutation bodies. Independently, deleting each of those 68
statements after decoding changes the emitted Lean instructions.

All 141 calls matched in ordinary C and under ASan and UBSan. Strict
Lean and `leanchecker` checked the eleven changed modules in stages.
The independent verifier again accepted all 2,031 store certificates.
With Lean hidden, the fixed compiler reproduced the coverage report,
lock, executable, Ofuda, all witness files and demo output byte for byte.
The linked simulator reproduced all 29 runs and 34 controls. The release
and its profile are unchanged.

**Following C table calls through cleanup on December 15.** Starting
with an empty table, [the cleanup theorem](../formal/lean/audit/NativeProof/TableDrop.lean.inc)
shows that any finite sequence of valid insertions and removals followed
by destruction restores the original bucket heap. The theorem allows
refusals and retries. It assumes a bounded initial heap, fresh allocation
names and a compatible 24-byte representation of each supplied descriptor.
It records callbacks for live keys and values in order. The next
milestone follows the payload buffers behind those descriptors.

The [public C path](../formal/lean/audit/NativeProof/TableC.lean.inc)
uses the hash, search, dispatch, growth, append, replacement and removal
projections. It agrees with the ordered Core table, including replies
and request sizes. The
[store theorem](../formal/lean/audit/NativeProof/StoreC.lean.inc)
starts at the emitted constructors and substitutes these calls into
the projected Core put, delete and undo bodies for arbitrary legal
histories with representable input lengths.
The [byte-level history](../formal/lean/audit/NativeProof/TableHistory.lean.inc)
follows direct table calls. A refusal leaves all four headers and the
heap unchanged. After the [35 recorded calls](../formal/lean/audit/NativeProof/TableExit.lean.inc),
four distinct buffers remain, with zero live entries. Destruction
releases 48, 384, 48 and 48 bytes in order, with no descriptor callbacks.

[TableBytes](../formal/lean/audit/NativeProof/TableBytes.lean.inc)
reconstructs the selected chain from live storage before each mutation.
Its inputs no longer include a logical copy of the table.
[TableABI](../formal/lean/audit/NativeProof/TableABI.lean.inc)
decodes three little-endian 64-bit words per descriptor against a
read-only payload map. Lean checks the full 35-call sequence with one
such map, including the final releases. In ordinary C and under ASan
and UBSan, the [descriptor observer](../formal/lean/audit/NativeProof/table_descriptors.py)
captures 306 live descriptor observations. Lean decodes the raw bytes
against the actual addresses and payloads at each call. All 140 bucket
snapshots match Core. A null pointer, shorter length, larger capacity
and exchanged fields each break agreement on the fifth call. The
observer checks these process-specific proofs in a temporary directory.

Run `kvstore_controls.py --release --lean --sanitize --export-history DIR`
as below. To repeat the [C controls](../formal/lean/audit/NativeProof/table_c.py)
and [growth checks](../formal/lean/audit/NativeProof/wide_reserve.py) on the
export alone, run these commands with and without `--sanitize`.

```sh
python3 -B formal/lean/audit/NativeProof/table_c.py --c DIR/process.c --sanitize
python3 -B formal/lean/audit/NativeProof/wide_reserve.py --c DIR/process.c --sanitize
```

Strict Lean and `leanchecker` checked 104 public theorems in 20 added
modules, including counterexamples for 68 C edits. Of 318 single-line
omissions across 25 C bodies, 315 failed to decode. The three that
decoded changed the behavior in Lean and compiled C. They remove a key
drop, a write clearing a moved field or an entry drop. The export
records all three sites in `table_omissions.json`. Ordinary and sanitized
C agreed on all 141 calls, 13 altered search operands, 16 dispatch traces
and ten destruction traces. Growth checks covered 11,195 decisions and
54 refusals across 15 operations.

The frozen compiler reproduced the coverage report and the verifier
accepted all 2,031 store certificates again. With Lean hidden, a fresh
release and a locked rebuild reproduced the archived lock, executable,
Ofuda and every witness byte for byte. Both runs recorded zero cache
hits. All 29 linked runs and 34 controls passed. The release remains
at S0.

**Following table payload ownership on December 15.** For any finite
sequence of valid direct table calls from an empty table, the
[two-heap cleanup proof](../formal/lean/audit/NativeProof/PayloadCleanup.lean.inc)
accounts for each owned argument exactly once. The starting bucket
heap must be bounded. The caller supplies valid descriptors with
distinct lifetime identities for all positive capacities, including
borrowed removal queries. The [history proof](../formal/lean/audit/NativeProof/PayloadHistory.lean.inc)
reads live bytes after every transfer, refusal and retry. The callee,
caller and final destructor together consume precisely those owners,
restore the starting bucket heap and preserve unrelated payloads.

The [35-call instance](../formal/lean/audit/NativeProof/PayloadObserved.lean.inc)
has 43 payload allocations covering 72 bytes. The callee releases 21
and the harness releases 22. Six of the 16 returned values are present
but empty. No payload remains at the end. Lean checks the ordered
payload releases for every stopping point. The
[interleaved replay](../formal/lean/audit/NativeProof/PayloadInterleave.lean.inc)
executes the field drops and bucket frees in one trace. It checks
each bucket's size and liveness at release. Running the compiled table
from scratch at all 36 prefixes, including the empty one, gives 229
payload and 122 bucket releases during cleanup. These counts include
repeated executions. The [observer](../formal/lean/audit/NativeProof/payload_observe.py)
checks the complete order of both kinds of release against C. A
[second check in Lean](../formal/lean/audit/NativeProof/PayloadLedger.lean.inc)
reconstructs that order from the live pairs and observed bucket IDs.
It puts the seven bucket grants and 43 payload grants in a single
sequence. At each prefix the frees so far and that prefix's cleanup
together cover every issued serial exactly once.

Run `kvstore_controls.py --release --lean --sanitize --export-history DIR`
as below with a fresh output directory. To compare the recorded
lifetimes and repeat the C controls on that export, run both commands
with and without `--sanitize`.

```sh
python3 -B formal/lean/audit/NativeProof/payload_audit.py --history DIR --sanitize
python3 -B formal/lean/audit/NativeProof/table_c.py --c DIR/process.c --sanitize
```

Ordinary and sanitized C each detected 12 changed lifetime records,
three reorderings that preserve the byte observations and four changes
to key or vector destruction. The [capacity fixture](../formal/lean/audit/NativeProof/payload_capacity.c)
checks empty and partially filled owners and a zero-capacity sentinel
with the address of a live buffer. Of 320 single-line omissions across
27 functions, 317 failed to decode and the other three changed execution.
Strict Lean and `leanchecker` checked the 20 new modules in stages.
All 69 public theorems passed the axiom check. All 141 calls across
the three schedules matched in both modes.
Independent native verification again accepted 2,031 store certificates.
All 29 linked runs and 34 controls passed. The release remains at S0.

**Reusing addresses in the direct table on December 15.** A common
[range checker](../formal/lean/audit/NativeProof/Arena.lean.inc)
now accepts allocations and frees for both payloads and buckets. For
any accepted trace, [the byte ownership proof](../formal/lean/audit/NativeProof/ArenaBytes.lean.inc)
shows that each grant occupies vacant bytes and each release covers
bytes belonging to that allocation. A
[retired serial](../formal/lean/audit/NativeProof/ArenaLifetime.lean.inc)
cannot be used again, even when the address is reused. The
[snapshot theorem](../formal/lean/audit/NativeProof/ArenaSnapshot.lean.inc)
recovers the exact list of live blocks up to permutation from a
successful cleanup consisting only of frees.

In the 35-call run the [Core request schedule](../formal/lean/audit/NativeProof/ArenaPlan.lean.inc)
and incoming arguments account for 50 grants totaling 936 bytes.
The [shared test allocator](../formal/lean/audit/NativeProof/arena_observe.c)
chooses the lowest free slot. Lean [reconstructs the slab trace](../formal/lean/audit/NativeProof/ArenaGenerate.lean.inc)
from the request sizes, serials and drop order without taking
addresses as inputs. The run uses 18 addresses and reuses them 32 times,
including one transfer from payload to bucket storage and three in
the opposite direction. The [recorded proof](../formal/lean/audit/NativeProof/ArenaObserved.lean.inc)
covers every prefix. It checks 96 events in the calls and 351 frees
across the 36 separate cleanups. It also covers aligned upward
relocation of the slab within the 64-bit address space.

Strict Lean and `leanchecker` checked 11 new modules in stages. All 54
public theorems passed the axiom check. Lean checks the actual
addresses for the system allocator and the shared slab in ordinary
C and under ASan and UBSan. Each full run
has 100 events and [306 live descriptor observations](../formal/lean/audit/NativeProof/ArenaFields.lean.inc).
The observer detects 14 altered address traces, six altered field
captures and four C edits to release sizes or alignment. Replacing a
key's pointer with its same-length value's pointer fails in Lean.
The system allocator's address reuse count varies by run.

Run `kvstore_controls.py --release --lean --sanitize --export-history DIR`
as below. Repeat without `--sanitize` using a second fresh directory.
Only the normalized slab events go into `arena.json`. The raw addresses
and their generated Lean statements stay in temporary directories.
To repeat the C comparisons and controls on either export, run both
commands from the repository root.

```sh
python3 -B formal/lean/audit/NativeProof/arena_audit.py --history DIR
python3 -B formal/lean/audit/NativeProof/arena_audit.py --history DIR --sanitize
```

Independent native verification again accepted all 2,031 store
certificates. All 29 linked runs and 34 controls passed. The profile
is unchanged and the release remains at S0.

**Deriving shared allocation traces on December 15.** Starting with an
empty table, [the history theorem](../formal/lean/audit/NativeProof/ProvenanceHistory.lean.inc)
constructs a successful arena replay for any finite sequence of valid
direct calls within the allocator's bounds. It assumes well-formed
arguments with distinct logical owners, a bounded initial bucket heap
and a placement function that supplies aligned, disjoint extents.
The [slab proof](../formal/lean/audit/NativeProof/ProvenanceSlab.lean.inc)
discharges the placement contract for 80 slots of 384 bytes.
The model counts both buffers while growing a bucket. Refused requests
create no new buffer. Each [release](../formal/lean/audit/NativeProof/ProvenanceBinding.lean.inc)
matches the original owner, serial, base and extent. All occupied bytes
return to the empty arena, and retired serials stay unusable.

Strict Lean and `leanchecker` checked 12 new modules in stages, with
axiom checks on 38 public theorems. [All 36 stopping points](../formal/lean/audit/NativeProof/ProvenanceObserved.lean.inc)
match the normalized C events. The 35 calls need at most 18 simultaneous
slots and 384 bytes per request. A budget of 17 slots or a limit of
383 bytes rejects the full run. [Lean reconstructed](../formal/lean/audit/NativeProof/ProvenanceReads.lean.inc)
136 key-byte reads in order and checked their owners, offsets and
expected bytes. The [instrumented C copy](../formal/lean/audit/NativeProof/provenance_observe.c)
carried serials through assignment, growth and overlapping moves.
Ordinary and sanitized runs each rejected seven changes at the intended
operation. These include the retired owner 9 in place of 11 at the
same address, and the live query 29 in place of stored key 11 on
call 16. Both keys on call 16 contain the same byte.

Use the two `kvstore_controls.py` exports above for the complete audit.
The `arena_audit.py` commands now include the instrumented copy. For
the pointer checks alone, run these commands on either export.

```sh
python3 -B formal/lean/audit/NativeProof/provenance_capture.py --history DIR
python3 -B formal/lean/audit/NativeProof/provenance_capture.py --history DIR --sanitize
```

The frozen native verifier accepted all 2,031 store certificates.
All 29 linked runs and 34 controls passed. The release remains at S0.

**Checking untagged table searches on December 15.** The earlier tagged
copy splits the length word into two fields. The new [C observer](../formal/lean/audit/NativeProof/plain_observe.c)
keeps the original pointer, length and capacity. Removing the ten
inserted lines recovers the pinned C byte for byte. The [history proof](../formal/lean/audit/NativeProof/PlainHistory.lean.inc)
threads the payload heap through arbitrary finite direct calls under
a valid allocation schedule. The [schedule check](../formal/lean/audit/NativeProof/PlainSchedule.lean.inc)
rejects a release of owner 12 one call early, even though that trace
ends with an empty arena.

The 35-call fixture ran with system allocation, a slab that reuses
addresses and a slab with [one slot per lifetime](../formal/lean/audit/NativeProof/PlainFresh.lean.inc).
Both ordinary C and ASan with UBSan passed in all three layouts.
Each run covered 100 allocation events, 56 entry probes, 136 byte
reads and 306 live descriptor observations. Of the probes, 16 failed
on length alone, 24 on a differing byte and 16 matched. Lean
[recovered the first match](../formal/lean/audit/NativeProof/PlainDecision.lean.inc)
from the comparisons and [checked the descriptor bytes](../formal/lean/audit/NativeProof/PlainSnapshot.lean.inc)
against the same execution. All 7,344 descriptor bytes agreed.
[The continuity proof](../formal/lean/audit/NativeProof/PlainOrigin.lean.inc)
links all 56 probes and 45 stored-key byte loads to cells in the
preceding snapshot, including their addresses and all three words.

Each compilation mode rejected nine altered records and five changed
C operands. On call 16, reading the query in place of the stored key
preserves the returned byte and the table contents. The operand check
still rejects the change.

A clean rebuild checked 148 modules in stages with strict Lean and
`leanchecker`. The 16 new modules also passed the axiom check on all
80 public theorems. Both C modes matched the 141 calls in the three
store runs. Independent native verification accepted all 2,031 store
certificates. The 29 linked simulations and 34 controls passed. The
proof profile is unchanged. This release remains at S0.

Run the `kvstore_controls.py --release --lean --sanitize --export-history DIR`
command below, then repeat without `--sanitize` in a second new
directory. The [audit](../formal/lean/audit/NativeProof/plain_audit.py)
checks raw addresses in temporary Lean files. To rerun just the
untagged C observations and controls on an export, use the following
commands from the repository root.

```sh
python3 -B formal/lean/audit/NativeProof/plain_capture.py --history DIR
python3 -B formal/lean/audit/NativeProof/plain_capture.py --history DIR --sanitize
```

**Checking untagged table transfers on December 16.** The
[transfer plan](../formal/lean/audit/NativeProof/TransferPlan.lean.inc)
uses the search results, argument identities and grants from the
direct calls. It reproduces the bucket contents and storage identities,
old values and both drop lists from an empty table. The [observer](../formal/lean/audit/NativeProof/transfer_capture.py)
captures both sides of each assignment or library call, the bytes
before and after, and the arguments of the two free sites. It keeps
the original three-word descriptors. Each [transfer](../formal/lean/audit/NativeProof/TransferExecution.lean.inc)
uses the address space after precisely the preceding grants and frees.

| Operation | Count | Bytes transferred |
| --- | ---: | ---: |
| Copy a bucket on growth | 3 | 336 |
| Append an entry | 10 | 480 |
| Save the replaced value | 6 | 144 |
| Write the new value | 6 | 144 |
| Save the removed entry | 10 | 480 |
| Shift the remaining entries | 10 | 288 |
| **Total** | **45** | **1,872** |

The ten shifts include two overlapping moves, two with adjacent
ranges and six with zero length. Nine of the 35 calls perform none
of the listed operations. The [heap replay](../formal/lean/audit/NativeProof/TransferImage.lean.inc)
uses earlier writes to reconstruct all 306 descriptor observations.
It removes initialized cells when storage is released. The
[release proof](../formal/lean/audit/NativeProof/ReleaseSite.lean.inc)
matches the live allocation at every free, including three old
buckets at growth, 43 payloads and four buckets at destruction.
It checks the site, event position, address, size and alignment.

The [byte replay](../formal/lean/audit/NativeProof/TransferPhysical.lean.inc)
performs bucket copies and moves from the earlier byte map. It checks
each bucket read and every post-call field, then reaches an empty map
after cleanup. A [second map](../formal/lean/audit/NativeProof/TransferOrigin.lean.inc)
tracks the call, assignment and byte offset behind each stored key.
The 56 probes and 45 stored-key loads give 101 observations of a
24-byte descriptor. For each of those 2,424 positions, the proof
identifies a local input in a strictly earlier call. For example,
call 26 finds the key appended on call 13. Growth on call 15 retains
offset 144. Shifts on calls 22 and 24 move it to offsets 96 and 48.

Ordinary C and ASan with UBSan each ran under system allocation,
lowest-free-slot reuse and one slot per lifetime. Each mode rejected
13 changed recordings and five altered C operations. Passing a copy
of the right bytes at a different address failed. Changing a
zero-length move to copy one extra entry inside spare capacity also
failed, despite leaving the visible table unchanged. The
[Lean controls](../formal/lean/audit/NativeProof/transfer_controls.py)
rechecked each affected row directly. All 18 changes failed and
all 18 corrected rows passed in each mode.

A clean rebuild checked 162 modules in stages with strict Lean and
`leanchecker`. All 88 public theorems in the 14 new modules passed
the axiom check. Ordinary and sanitized C each reproduced all 141
calls across the retry, clean and direct fixtures.
The frozen verifier again accepted all 2,031 store certificates.
The linked driver passed 29 runs and 34 controls. The local release
remains at S0. The production profile and trusted source translation
are unchanged.

Repeat the two `kvstore_controls.py` exports described above for the
[combined Lean and C checks](../formal/lean/audit/NativeProof/transfer_audit.py).
The search, transfers, releases and snapshots in each check come
from one process. To rerun just the C checks on either export,
run these commands from the repository root.

```sh
python3 -B formal/lean/audit/NativeProof/transfer_capture.py --history DIR
python3 -B formal/lean/audit/NativeProof/transfer_capture.py --history DIR --sanitize
```

**Checking inline bucket headers on December 16.** The [direct table audit](../formal/lean/audit/NativeProof/header_capture.py)
now checks each observed store to the four inline bucket headers.
Eight pointer assignments leave the original bits in place. Five follow
a refused allocation and three use spare capacity. Comparing the
incoming and outgoing tables would miss these assignments and their
different success flags.

| Operation across 35 calls | Calls | Capacity writes | Pointer writes | Length writes |
| --- | ---: | ---: | ---: | ---: |
| First allocation | 4 | 4 | 4 | 4 |
| Grow a nonempty bucket | 3 | 3 | 3 | 3 |
| Append in spare capacity | 3 | 0 | 3 | 3 |
| Refused append | 5 | 0 | 5 | 0 |
| Erase | 10 | 0 | 0 | 10 |
| Replace or miss | 10 | 0 | 0 | 0 |
| **Total** | **35** | **7** | **15** | **20** |

The [combined replay](../formal/lean/audit/NativeProof/HeaderExecution.lean.inc)
checks 42 word stores and 70 complete 96-byte images per layout, using
the same run as the searches, transfers and releases. Of 140 post-call
headers, 18 have no allocation, 16 retain an empty allocation and 106
contain entries. The [growth proof](../formal/lean/audit/NativeProof/HeaderHandoff.lean.inc)
locates the capacity store between release of the old buffer and
installation of the new pointer on calls 10, 12 and 15. The
[removal proof](../formal/lean/audit/NativeProof/HeaderErase.lean.inc)
checks both move operands and their byte count before every decrement,
including six zero-byte moves.

Ordinary C and ASan with UBSan each exercised system allocation,
lowest-free-slot reuse and fresh slots. The [order check](../formal/lean/audit/NativeProof/HeaderOrder.lean.inc)
accounts for all 242 records in each combined log. In each compilation
mode the controls rejected five permutations, four transfer overlaps
with the table, 14 altered header records and five transient C changes.
Each C change repairs the word before the next use and leaves the
reply and all outgoing table bytes unchanged.

The staged replay added 13 modules and 91 public theorem checks to
the earlier clean build of 162 modules. The audit reconstructed all
145 generated history sources byte for byte. Both C builds reproduced the 141
calls across three schedules. The frozen verifier again accepted
2,031/2,031 store certificates. The linked driver repeated 29 runs
and 34 controls. The [ARM64 coverage](arm64-qualification-inventory.md#store-demo)
and the local release's S0 status are unchanged.

For the complete replay, repeat the
`kvstore_controls.py --release --lean --sanitize --export-history DIR`
command below and run it again without `--sanitize` into a fresh directory.
For the C observers and controls alone, use either export from the
repository root.

```sh
python3 -B formal/lean/audit/NativeProof/header_capture.py --history DIR
python3 -B formal/lean/audit/NativeProof/header_capture.py --history DIR --sanitize
```

**Checking local table copies on December 16.** Call 22 erases a
key whose old value is empty. The first entry in that bucket also
has an empty value. Both descriptors contain 24 zero bytes and both
have owner zero. The [source check](../formal/lean/audit/NativeProof/LocalLatest.lean.inc)
distinguishes them by following the saved bytes back to the last
successful write for the requested key. Redirecting the save to the
first entry gives call 16 instead of call 18 and fails the check.

The [direct replay](../formal/lean/audit/NativeProof/local_audit.py)
covers four misses, five refused appends, ten appends, six replacements
and ten erasures. Each of the three layouts in ordinary C and in C
with ASan and UBSan has the following observations.

| What was checked across 35 calls | Result per layout |
| --- | ---: |
| Local observations at 41 sites | 548 |
| Vector descriptors, including both fields of an entry | 693 (16,632 bytes) |
| Address pairs checked against overlapping C scopes | 1,425 |
| Stored-key observations traced to an earlier caller | 101 (2,424 bytes) |
| Results traced to ten appends and six replacements | 16 (384 descriptor bytes) |
| Returned values with the original allocation still live | 10 |
| Present empty values returned without a payload allocation | 6 |
| Vector destructor calls | 66 (43 releases and 23 empty vectors) |

In each C mode the checks reject 24 edited local records and seven
changed C paths and accept all 31 corrected rows. Two further Lean
controls redirect the saved source in each layout. The decoder tests
reject 26 malformed logs, deletion or duplication at 36 statements
and the include, and repeated instrumentation of either C file.

The [scope reader](../formal/lean/audit/NativeProof/local_scope.py)
derives 155 distinct pairs from 33 object sites in eight functions.
The [separation proof](../formal/lean/audit/NativeProof/LocalScope.lean.inc)
matches the pairs on each path to the range checks in the replay.
Moving the declaration of the saved vector into the enclosing block
adds three required pairs. The scope controls detect this and two
other changes and reject three malformed declarations.

The staged replay adds 15 modules with 89 public theorem checks to
the preceding 175. The audit regenerated 160 history sources byte for
byte. Both C builds repeated all 141 calls across three schedules.
The frozen verifier accepted all 2,031 store certificates again. The
linked driver repeated 29 runs and 34 controls. The [ARM64 coverage](arm64-qualification-inventory.md#store-demo)
and the local release's S0 status are unchanged.

For full proof replay run the `kvstore_controls.py` command below with
and without `--sanitize`, using a new export directory for each run.
The two `header_capture.py` commands above also exercise the local C
controls. For one export `DIR`, reconstruct the steps, field copies and
value origins in a new directory `REPORT` and compare them with six
fresh executions.

```sh
python3 -B formal/lean/audit/NativeProof/local_controls.py --history DIR
python3 -B formal/lean/audit/NativeProof/local_scope.py --history DIR
python3 -B formal/lean/audit/NativeProof/local_report.py --history DIR --write REPORT
python3 -B formal/lean/audit/NativeProof/local_report.py --history DIR --check REPORT --observe
```

**Replaying projected C assignments on December 16.** The
[C reader](../formal/lean/audit/NativeProof/local_assign.py) follows
arguments, assignments, field updates, returns and destructor calls in
the direct caller, seven helpers and three drop functions. The
[Lean interpreter](../formal/lean/audit/NativeProof/LocalCode.lean.inc)
uses the two caller descriptors, saved bucket fields and zero
initializers to calculate all intermediate descriptors. The
[agreement proof](../formal/lean/audit/NativeProof/LocalAssign.lean.inc)
covers all five branch shapes for arbitrary input words. The connection
to observed C execution covers the 35 direct calls in each layout.

| Path | Calls | Observations per call | Input or saved fields and initializers per call | Copied fields per call |
| --- | ---: | ---: | ---: | ---: |
| Missed removal | 4 | 5 | 2 | 3 |
| Refused append | 5 | 12 | 2 | 15 |
| Append | 10 | 8 | 2 | 10 |
| Replacement | 6 | 23 | 3 | 20 |
| Erasure | 10 | 25 | 5 | 28 |

The replay reproduced 693 descriptor observations from 106 starting
fields and 587 copies in each of the six captures. The
[operand controls](../formal/lean/audit/NativeProof/local_assign_controls.py)
changed 15 paths with 12 source edits. Lean rejected all 15 paths.
For seven edits it also [proved](../formal/lean/audit/NativeProof/LocalBypass.lean.inc)
that the original and edited programs compute exactly the same sites
and words for every choice of inputs. Ordinary and sanitized fresh-slot
C runs each exercised these seven variants on 245 calls. Per-call
counters confirmed 58 executions of changed statements in each mode.
All seven variants passed the existing byte and address checks.
Three malformed operands were rejected during projection.

The staged replay adds three modules and 15 public theorem checks to
the 190 previously checked modules. The audit reconstructed all 163
generated history sources byte for byte. The frozen verifier accepted
2,031/2,031 store certificates and reproduced the 29 linked runs and
34 controls. The [ARM64 coverage](arm64-qualification-inventory.md#store-demo)
and local S0 status are unchanged.

Run the two full history exports above for Lean and C replay.
To repeat the assignment controls in both C builds, use either
export from the repository root.

```sh
python3 -B formal/lean/audit/NativeProof/local_assign_controls.py --history DIR --observe
```

**Deriving direct C branch choices on December 16.** The
[control reader](../formal/lean/audit/NativeProof/local_control.py)
projects scalar assignments, result tags, early returns and guards
alongside the descriptor copies. Lean [runs this tree](../formal/lean/audit/NativeProof/LocalBranch.lean.inc)
using the operation, first-match result and optional growth status.
All five valid combinations select the exact modeled instructions.
All seven combinations with a missing or unexpected status fail.
The [connection to the traces](../formal/lean/audit/NativeProof/LocalSelection.lean.inc)
checks the reply, previous-value presence and all 693 descriptors
across 548 observations at 41 local sites on 35 calls.

| Conditions per execution | Sites | Evaluations | True | False |
| --- | ---: | ---: | ---: | ---: |
| Generated helpers | 5 | 80 | 31 | 49 |
| Direct caller | 4 | 126 | 67 | 59 |
| Added guards on optional fields | 2 | 56 | 22 | 34 |
| Total | 11 | 262 | 120 | 142 |

All 11 sites took both outcomes in each layout under ordinary C
and ASan with UBSan. The [order proof](../formal/lean/audit/NativeProof/LocalInterleave.lean.inc)
checks all 810 interleaved decisions and local observations. It
rejects a guard moved after the read it protects even though the
two separate sequences are identical. The decoder rejected 20
altered logs per build. The reader rejected ten malformed scalar
projections, including a reference to a variable after its block ended.

The [mutation proof](../formal/lean/audit/NativeProof/LocalBranchControls.lean.inc)
covers two edits with unchanged descriptor paths. The
[live variant](../formal/lean/audit/NativeProof/local_guard_variant.py)
inverts a test and swaps its returns. The reply and all earlier
byte and address checks still agree. Guard 5 distinguishes all ten
appends and five refusals in each fresh-slot build. The projected
second edit reverses the reply's error bit on the same 15 calls.

The staged replay adds six modules and 22 public theorem checks.
The archive reconstructed 169 generated history sources byte for
byte. The frozen verifier accepted 2,031/2,031 store certificates,
with all 29 linked runs and 34 controls unchanged. This adds no
[ARM64 coverage](arm64-qualification-inventory.md#store-demo).
The local release remains at S0.

Run both full history exports for Lean replay. From either export
`DIR`, create a new guard index, then compare it with fresh runs
of all three layouts in both builds. The last command also runs
the inverted branch in both fresh-slot builds.

```sh
python3 -B formal/lean/audit/NativeProof/local_branch_controls.py --history DIR --write guards.tsv
python3 -B formal/lean/audit/NativeProof/local_branch_controls.py --history DIR --check guards.tsv --observe
```

**Checking the caller's lookup and generated conditions on December 16.**
The [caller model](../formal/lean/audit/NativeProof/LocalCaller.lean.inc)
computes each lookup before advancing the table. Its inputs are
the command and the preceding state. On the 35 direct calls, the
[joined proof](../formal/lean/audit/NativeProof/LocalCallTrace.lean.inc)
matches this computation to the generated search, selected header,
reservation, reply path and descriptor words. The caller reaches
16 hits, 19 misses and 12 requests, including five refusals.
The [short-circuit proof](../formal/lean/audit/NativeProof/LocalPredicate.lean.inc)
prints the condition from its expression tree and matches the caller's
C source. It predicts 56 length comparisons and 40 empty-key tests.

| Observation per execution | Checked result |
| --- | --- |
| 46 hash steps and 56 candidate keys | 16 length mismatches and two empty matches skip comparison |
| 38 ordered `memcmp` calls | 14 equal, 24 unequal, 45 bytes of requested widths |
| 26 bounds tests | 10 appends with space, six replacements in range, ten erases in range |
| 66 byte-vector capacity tests | 43 live releases and 23 skips |

The [order check](../formal/lean/audit/NativeProof/LocalLimitOrder.lean.inc)
places the 92 new tests among the earlier 810 markers. It rejects a
replacement test delayed past the incoming value at site 9 on call 4.
The [live controls](../formal/lean/audit/NativeProof/local_lookup_controls.py)
preserve all 35 replies and descriptor checks. In each fresh-slot
build the decoder detected 38 reversed comparisons, 19 overshot
misses and six replacements through the remainder expression.
Lean also checked all three changed execution records per build.
Each of the six ordinary and sanitized layout runs rejected 29
altered caller logs. Each build also rejected 390 condition controls.
Source checks rejected 25 edits to the lookup and eight duplicated
tests.

The staged replay adds nine modules and 49 public theorem checks.
It reconstructs 178 generated history sources. The comparison
arguments and their search frames were checked together in fresh
processes. The frozen verifier again accepted 2,031/2,031 store
certificates. All 29 linked runs and 34 controls agree. The release
remains at S0 with unchanged [ARM64 coverage](arm64-qualification-inventory.md#store-demo).

Run `kvstore_controls.py --release --lean --export-history DIR` with
and without `--sanitize`, choosing separate directories. From either
export, check the observer, compare the address-free indexes with six
fresh runs and exercise all three live edits.

```sh
python3 -B formal/lean/audit/NativeProof/local_lookup_capture.py --history DIR
python3 -B formal/lean/audit/NativeProof/local_lookup_report.py --history DIR --write LOOKUP
python3 -B formal/lean/audit/NativeProof/local_lookup_report.py --history DIR --check LOOKUP --observe
python3 -B formal/lean/audit/NativeProof/local_lookup_controls.py --history DIR
```

**Checking the order of direct C evaluations on December 16.**
The [predicate replay](../formal/lean/audit/NativeProof/LocalEvaluation.lean.inc)
now compares the ordered subexpressions in the caller's lookup with
live results. The [combined proof](../formal/lean/audit/NativeProof/LocalSequence.lean.inc)
recovers a unique sequence of lookup tags and call markers from
the two projections at each of the 35 inputs. It connects the
first-match cursor, bounds tests, transfers and releases to the
same call. The [clock proof](../formal/lean/audit/NativeProof/LocalClock.lean.inc)
matches 43 argument grants, seven growth grants and 50 frees.

| Events per execution | Count | Checks |
| --- | ---: | --- |
| Caller lookup | 379 | 245 lookup records and 134 subexpression results |
| Direct calls | 1,140 | 902 local markers and 238 header, transfer and release markers |
| Final cleanup | 4 | Four bucket frees after the last call |
| Total | 1,523 | Three allocator layouts in ordinary and sanitized C |

The [live variant](../formal/lean/audit/NativeProof/local_predicate_capture.py)
repeats the empty-key test on nonempty keys of matching length.
The 38 comparisons, replies and descriptors stay the same. Lean
matches all 172 changed-run results and rejects the extra 38 tests
in both fresh-slot builds. Each layout rejected 154 altered predicate
records. Each build also rejected 35 delayed lookup exits and ten
malformed markers. The [swap proof](../formal/lean/audit/NativeProof/LocalSwap.lean.inc)
identifies 182 adjacent exchanges that preserve the separate
projections. Even the entire timestamp sequence stays unchanged on
162 of them. The complete order distinguishes all 182.

The staged replay adds eight modules and 47 public theorem checks.
The archive reconstructed 186 generated history sources. All three
new Lean inputs agree with the address-free reconstruction in both
builds. The frozen verifier accepted 2,031/2,031 store certificates
and repeated the 29 linked runs and 34 controls. This leaves the
[ARM64 qualification](arm64-qualification-inventory.md#store-demo) at S0.

For full Lean replay, run `kvstore_controls.py --release --lean --export-history DIR`
with and without `--sanitize` in separate new directories. Using
either export, run the live predicate edit, then regenerate the
marker and adjacent-swap indexes and compare all six executions.

```sh
python3 -B formal/lean/audit/NativeProof/local_predicate_capture.py --history DIR
python3 -B formal/lean/audit/NativeProof/local_evaluation_report.py --history DIR --write EVALUATION
python3 -B formal/lean/audit/NativeProof/local_evaluation_report.py --history DIR --check EVALUATION --observe
```

**Reading both direct C logs on December 16.**
The [reader](../formal/lean/audit/NativeProof/LocalWireShape.lean.inc)
takes the channel and the file bytes. The [joint proof](../formal/lean/audit/NativeProof/LocalWireJoined.lean.inc)
recovers the typed records and proves that no different file can give
the same rows. It checks the order of all 379 lookup markers against
the shared file. The shared replay counts earlier operations at each
local sample and completed moves at each header write, including
zero-byte moves.

| Per execution | Records | Fields checked |
| --- | ---: | --- |
| Shared log | 1,523 | 379 lookup markers, 1,140 call operations and four final frees |
| Lookup log | 379 | 245 ordinary records and 134 short-circuit predicate results |

These are two views of the same 379 lookup events. The six ordinary
and sanitized C runs used the system allocator, reused slots and
fresh slots. The [byte checks](../formal/lean/audit/NativeProof/local_wire.py)
rejected 40 malformed pairs per execution. Fourteen line separator
substitutions and a missing final LF had previously produced
identical records in both fresh-slot builds. The disposable Lean
inputs retain the original bytes, including addresses, header images,
both sides of each move and the final LF.

The staged check adds twelve modules and 40 public theorem checks.
Lean and `leanchecker` used the earlier history imports with new
process declarations for the search frames, headers, local samples,
moves and frees. The six pairs of files contained 551,229 bytes
in this run. Address lengths can vary. The archive reconstructs
198 generated history sources. The frozen
verifier reproduced all 2,031 store proofs, 29 linked traces and 34
controls. This leaves the [ARM64 qualification](arm64-qualification-inventory.md#store-demo)
at S0.

Run the full capture in two new directories. The last two commands
isolate the reader and mutation checks without running Lean.

```sh
out=$(mktemp -d)
(cd formal/lean && lake build Makoto.V2 Makoto.Proof.Seq Makoto.Proof.Termination &&
  lake env python3 -B audit/NativeProof/kvstore_controls.py --release --lean --export-history "$out/ordinary" &&
  lake env python3 -B audit/NativeProof/kvstore_controls.py --release --lean --sanitize --export-history "$out/san")
python3 -B formal/lean/audit/NativeProof/local_guard_capture.py --history "$out/ordinary"
python3 -B formal/lean/audit/NativeProof/local_guard_capture.py --history "$out/san" --sanitize
```

**Reading all five direct table outputs on December 16.**
The [process proof](../formal/lean/audit/NativeProof/LocalProcess.lean.inc)
identifies the only five byte strings that return the checked
results together. The generated search and the caller agree on the
first matching index or miss for all 35 calls. The caller's request
plan agrees with the reports read from stdout.

| Output | Lines per process | What the reader recovers |
| --- | ---: | --- |
| `plain.search` | 388 | 35 frames and exits, 56 probe and comparison pairs, 136 byte reads |
| stderr | 442 or 443 | 36 owner records, 100 grants and frees, 306 descriptors and the reuse header when present |
| stdout | 35 | Ordered reports, including 16 present previous values and 12 reservation requests |
| `transfer.log` | 1,523 | Shared timeline including every lookup marker |
| `lookup.log` | 379 | Lookup records in the order of those markers |

The [search](../formal/lean/audit/NativeProof/LocalSearchRead.lean.inc)
and [allocation](../formal/lean/audit/NativeProof/LocalArenaGroups.lean.inc)
readers reconstruct frames and call groups directly. Their reverse
proofs exclude any different file giving those results. The
[reply reader](../formal/lean/audit/NativeProof/LocalReplyWire.lean.inc)
uses the 35 distinct report encodings in this history. The
[binary reader](../formal/lean/audit/NativeProof/LocalTransport.lean.inc)
checks the Python numeral transport against disposable snapshots.

The six runs used system, reused and fresh allocations with ordinary
C and with ASan and UBSan. They covered 16,604 lines and 854,767
bytes. The byte count depends on address lengths. Each run rejected
74 search, allocation and reply edits and the earlier 40 transfer
and lookup edits. Both builds reproduced all 36 portable allocation
prefixes. The staged replay adds nine modules with 32 public theorem
checks. The archive reconstructed 207 generated history sources and
matched all 2,031 ordered store certificates. The frozen verifier
reproduced 29 linked traces and 34 controls. The store remains at
[stage S0](arm64-qualification-inventory.md#store-demo).

To reproduce the full proof, use the two `kvstore_controls.py`
commands above with fresh export directories. To isolate the
[stream checks](../formal/lean/audit/NativeProof/local_stream.py)
and the earlier C controls on those exports, run

```sh
a=formal/lean/audit/NativeProof
python3 -B "$a/header_capture.py" --history "$out/ordinary"
python3 -B "$a/header_capture.py" --history "$out/san" --sanitize
python3 -B "$a/arena_audit.py" --history "$out/ordinary"
python3 -B "$a/arena_audit.py" --history "$out/san" --sanitize
```

The interrupted replay resumed from its saved declarations and
passed all 32 checks. The 22 reader modules used one set of
processes. Eight binary transport modules used a separate set.
Two further checks each rejected a missing final LF, a CRLF
substitution and a trailing zero. The next milestone uses a single
capture per layout and build for the readers and transport.

**Ordering completed output lines on December 16.**
A caller can finish a search marker too early without changing any
of the five files. The [observer](../formal/lean/audit/NativeProof/local_output_observe.c)
records each line when its LF is submitted to stdio, with one byte
identifying the destination. The [schedule](../formal/lean/audit/NativeProof/LocalOutputPlan.lean.inc)
comes from the existing models of the 35 calls and cleanup. The
[joint proof](../formal/lean/audit/NativeProof/LocalOutput.lean.inc)
checks the order and every line against the same process's five
binary snapshots and decoded results.

| Layout | Completed lines per process | Adjacent pairs going to different files |
| --- | ---: | ---: |
| System allocator | 2,767 | 1,004 |
| Reused slots | 2,768 | 1,005 |
| Fresh slots | 2,767 | 1,004 |

The ordinary and ASan/UBSan builds covered 16,604 lines, 854,767
original bytes and 871,371 bytes including tags. The
[swap proof](../formal/lean/audit/NativeProof/LocalOutputSwap.lean.inc)
shows that exchanging any such pair preserves every file and fails
the order check. The focused replay tried all 6,026 exchanges. A
second control changed the C code itself. Each build rejected a run
with 35 early search markers and 35 early owner lines even though
the five files still matched their projections. Both builds also
rejected 11 errors in the standalone stdio fixture.

The [buffer proof](../formal/lean/audit/NativeProof/LocalOutputBuffer.lean.inc)
accounts for every byte after any prefix of successful submissions.
For each file it reconstructs the original bytes from the completed
lines and the pending fragment. With no fragments left, a verified
journal gives the exact files and the order of every LF.

The five new modules add 17 public theorem checks. The archive
reconstructs 212 generated history sources. The focused live replay
checks 18 modules per build with Lean and `leanchecker`. It uses
previously checked imports, the full search capture and execution,
and the four groups of local declarations needed by the readers.
For the complete history audit use both `kvstore_controls.py` commands
above with fresh export directories. To repeat the observer controls
and check the live schedule on those exports, run

```sh
a=formal/lean/audit/NativeProof
python3 -B "$a/local_output_controls.py" --history "$out/ordinary" --all-swaps
```

**Checking C observer coverage on December 16.**
The [source audit](../formal/lean/audit/NativeProof/local_memory_sites.py)
compares the original table driver and generated program with the
instrumented C after preprocessing. It follows direct calls from
`main` and compares all 27 reachable generated bodies, the caller
and both release helpers after removing the probes. Each layout
matched 475 lvalue conversions, including 85 member, subscript or
dereference reads, and 11 updates. These are static sites, including
alternatives of the same condition. The check distinguishes taking
an address from reading a byte and checks the three substituted
loads against the helper bodies. It also checks the two library
moves, four bracketed assignments, two release sites, caller
comparison, 11 guards, four limits, three short-circuit operands
and [writes to the event counters](../formal/lean/audit/NativeProof/local_clock_sites.py).
A [separate live check](../formal/lean/audit/NativeProof/local_probe_sites.py)
inspects the C files immediately before compilation. It checks 42
sample calls at 41 local site numbers, six header probes and nine
search probes, including the search result before its shared marker.
Each build rejected ten edits to the normalized probe trees,
including removal of a cleanup guard and a condition that would
suppress an entry sample.

The [stdio inventory](../formal/lean/audit/NativeProof/local_output_sites.py)
checks redirection across all local caller bodies, including dormant
and failure paths. The [readback build](../formal/lean/audit/NativeProof/local_submission_observe.c)
reads each write back from its destination before recording the
arguments at the entry to the line observer.

| Layout | Caller bodies | Static write sites | Writes per process | Opens | Closes |
| --- | ---: | ---: | ---: | ---: | ---: |
| System allocator | 110 | 173 | 9,859 | 1,593 | 1,593 |
| Reused slots | 114 | 179 | 9,860 | 1,593 | 1,593 |
| Fresh slots | 114 | 178 | 9,859 | 1,593 | 1,593 |

The ordinary and ASan/UBSan runs covered 78,272 operations. Lean
compared 59,156 writes with the corresponding observer invocations.
The [joint proof](../formal/lean/audit/NativeProof/LocalSubmission.lean.inc)
checks the live file binding and reconstructs the same journal
and five files. The [payload check](../formal/lean/audit/NativeProof/LocalSubmissionCanonical.lean.inc)
verifies the length, high sentinel and LF flag of every operation.
The [byte projection](../formal/lean/audit/NativeProof/LocalSubmissionBytes.lean.inc)
identifies the concatenated observer payloads for each destination
with the bytes of the decoded file.

The [print recipes](../formal/lean/audit/NativeProof/local_submission_plan.py)
and [interleaving check](../formal/lean/audit/NativeProof/local_submission_capture.py)
independently reconstruct the stdio function, write boundaries
and byte destinations in Python. They cover 726 interruptions of
unfinished lines across the six processes. All 7,062 adjacent
cross-file exchanges of nonempty writes failed the byte-order check.
Moving the input prefix past lookup in C left all five projections,
the LF schedule and the readback comparison intact. Both builds
rejected the changed order. Each build also rejected 12 binary
edits and three altered C observers in the standalone fixture,
six changes to call boundaries or function labels across the layouts,
eight changes to stdio sites, 43 changes to memory and decision
sites, and seven clock syntax edits on each of the original and
observed System trees.

Seven new modules add 20 public theorem checks. The archive
reconstructs 219 generated history sources. Lean and `leanchecker`
checked 28 fresh modules per build using the focused replay and
previously checked imports described above. Use the two complete
`kvstore_controls.py` exports above to rebuild the history including
the new proofs. For the Clang checks and live controls on Darwin
ARM64, run

```sh
a=formal/lean/audit/NativeProof
python3 -B "$a/local_submission_controls.py" --history "$out/ordinary" --all-swaps
for variant in ordinary san; do
  (
    set --
    if [ "$variant" = san ]; then set -- --sanitize; fi
    for audit in local_output_sites local_memory_sites; do
      python3 -B "$a/$audit.py" --history "$out/$variant" "$@"
      python3 -B "$a/$audit.py" --history "$out/$variant" --readback --controls "$@"
    done
    python3 -B "$a/local_probe_sites.py" --history "$out/$variant" "$@"
    python3 -B "$a/header_capture.py" --history "$out/$variant" --readback "$@"
  )
done
```

##### Preserving direct C evaluations on December 17

The [evaluation rules in Lean](../formal/lean/audit/NativeProof/LocalCEvaluation.lean.inc)
share a rule for original memory actions. The observed side also
has probes and checked output. Each continuation takes the result
that its own execution computed. For trees related by the insertion
rules, a successful measured execution projects to the same result,
ordered program effects, visible bytes and logical output. The
[converse](../formal/lean/audit/NativeProof/LocalCExtension.lean.inc)
gives a necessary and sufficient condition for a particular original
run to extend. The additional reads, checks and I/O along its path
must succeed. A failed probe can stop a valid program.

The [paired replay](../formal/lean/audit/NativeProof/local_c_preservation.py)
executes two preprocessed Clang trees for the System harness on
Darwin ARM64. The baseline already records allocation, field and
ownership information. It exercises all 35 calls and cleanup. Each
of the four pairs matched **1,043,050 ordered program events**.
These are events of the Python evaluator, including expressions,
bindings, branches and library contracts. One C operation can
contribute several events.

| Per pair | Count |
| --- | ---: |
| Implicit loads from addressable objects | 206,757 |
| Immediate compound literal conversions | 408 |
| Read-modify-write operations | 30,909 |
| Displaced hash byte, bucket and candidate loads | 46, 35, 56 |
| Extra reads of original storage | 71,091 spanning 183,959 bytes |
| Copies, moves and comparisons including the harness | 352, 10, 289 |
| Overlapping moves, empty moves, empty moves from one past | 2, 6, 3 |

The [live check](../formal/lean/audit/NativeProof/local_c_streams.py)
ran both C variants with ordinary and ASan/UBSan builds. Each observed
run matched all 13,045 modeled stream operations by primitive and
destination. The 5,888 reply bytes matched exactly. Each process's
addresses were decoded separately against the ownership plan. The
26 rejecting controls include an extra implicit read and an altered
update result that preserve all five simulated output files, plus an
attempt to write the same byte through a probe alias. Four of the
controls test stale or missing allocation identities after reuse.

The eight new history modules contain 46 public theorem checks.
The isolated strict Lean and `leanchecker` replay matched the
sources of 209 cached dependencies. The archive regenerated
227 history sources. To regenerate the
Lean checks, run the two `kvstore_controls.py` exports above.
Run the following from the repository root on Darwin ARM64 with
one complete export in `$history`. The four commands cross two
argument orders with fresh addresses or 32 reuses of freed heap
addresses in the evaluator. Both live binaries use the System
allocator. `--sanitize` applies to those binaries.

```sh
a=formal/lean/audit/NativeProof
python3 -B "$a/local_c_preservation.py" --history "$history"
python3 -B "$a/local_c_preservation.py" --history "$history" --reverse
python3 -B "$a/local_c_preservation.py" --history "$history" --reuse --sanitize
python3 -B "$a/local_c_preservation.py" --history "$history" --reuse --reverse --sanitize
```

The [preservation result](native-proof-soundness.md#preserving-direct-c-evaluations)
leaves the store at [stage S0](arm64-qualification-inventory.md#store-demo).

##### Direct C insertion and safety on December 17

The [new audit](../formal/lean/audit/NativeProof/local_c_direct.py)
checks a C fragment of the System direct-table fixture without
importing the Python evaluator or supplying any execution trace.
Lean reads the C files, checks both sides of the source edits and
derives insertion and probe safety from the operand, memory, clock
and library conditions. The [endpoint theorems](../formal/lean/audit/NativeProof/LocalCDirectProof.lean.inc)
include the file equations. The [logged lookup](../formal/lean/audit/NativeProof/LocalCDirectLookup.lean.inc)
also proves equality of the original events and logical public files.

| Checked family | Measured coverage |
| --- | --- |
| Complete source edits | `process.c` from 1,521 to 1,598 lines and `table_cases.c` from 343 to 355, including literal changes whose semantics remain open |
| Memory transfer | Both macro sites and all 70 lines of the transfer helper. The plan has 3 growth copies and 10 shifts, including 6 empty shifts and 3 one-past source addresses |
| Operand schedules | All orders of 5 growth reads or 9 shift reads respecting the modeled dependencies. Both executions use the same order |
| Local samples | 42 statements, 30 objects of 24 bytes and 12 pairs of 48 bytes. Four load a pointer. Seven select a nested field |
| Decisions | 11 guards and 4 limits, including 2 extra tests that control samples. A separate lookup condition has 3 predicates and a conditional comparison |
| Post-store observations | All 4 header-word statements after a supplied store or update, including both pointer conversions, the field load and the reserve flag |

The initial 29 reusable modules had 192 public theorem checks. Eight
modules elaborated with the real C files added 38. Strict Lean and `leanchecker`
rebuilt 245 modules including prerequisites. After exposing four lemmas
for the header proof, the affected modules were rebuilt and the eight
live modules replayed against those imports. Both C translation units
passed Clang. A third compile checked the target layout and the type
and size of every sample in scope. In `mk_fn22`, `v10` is a vector.
In `mk_fn24` it is a pair.
The [declaration check](../formal/lean/audit/NativeProof/LocalCDirectTypes.lean.inc)
rejects the 24-byte interpretation at site 34. All 13 source
mutations compiled and failed at the expected Lean theorem, including
an extra read on an otherwise unchanged line. Five further controls
reject malformed input files. A 66-line input preserved a tab, trailing
spaces and an empty line at the reader's chunk boundary.

The [complete lookup proof](../formal/lean/audit/NativeProof/LocalCDirectBlock.lean.inc)
now connects the query, hash loop, owner and bucket selection, search,
result assignments and final observer. It uses the byte map before
`lookup_begin`. It proves insertion, readiness, matching events and
public streams, equal final memory and the index of the first equal
key or the end of the chain. The [source production](../formal/lean/audit/NativeProof/LocalCDirectSearchText.lean.inc)
checks all 79 helper lines and both versions of the caller. The
[hash and bucket](../formal/lean/audit/NativeProof/LocalCHashBucket.lean.inc)
retain `15 + 8 * key.f0.len` events through the metadata check.
The [search](../formal/lean/audit/NativeProof/LocalCDirectScan.lean.inc)
derives each reached call for a chain of up to eight entries and skips
the increment on a hit. Neither a candidate list nor a log is an input.
The [two-way theorem](../formal/lean/audit/NativeProof/LocalCDirectExact.lean.inc)
quantifies over every completed evaluation at a fixed schedule and
policy. Its original program tree is independent of the initial byte
map, clock and observer comparison function.

A [concrete Lean run](../formal/lean/audit/NativeProof/LocalCDirectExample.lean.inc)
selects bucket zero for a one-byte key containing zero. Key four
misses. The second candidate shares the query byte and matches.
The proof reads back index 1, hit 1, growth 0 and next capacity 2.
Changing just the first payload byte to uninitialized storage violates
the entry conditions and makes the candidate observer unready.

The lookup extension adds 213 public theorem checks in 31 reusable
modules and 34 in seven modules elaborated with the C files. This brings
the direct audit to **477 checks in 75 modules**. The incremental run
matched the 245 prior import sources byte for byte and checked the
31 new imports with strict Lean and `leanchecker`. The focused replay
uses these 276 imports and three previously checked site modules
with the same C files. The full command below rebuilds from source.
Clang also checked the owner array, chain stride and fields, bucket
and key layouts and the two size bounds. All 13 new C mutations
compiled and failed at their intended source theorem. They include
a wrong byte load, a changed return object, a swapped field order,
a different hash multiplier and an inclusive search guard. Together
with the earlier controls the runner now has 26 source mutations.
The separate archive comparison regenerated 287 Lean sources and
matched the earlier 2,031 store certificates. This work changes no
production translation, checker rule or release artifact.

Use a complete `--export-history` from the commands above and the pinned
Lean toolchain on Darwin ARM64. The standalone command builds in a
temporary directory. It also accepts the preceding export because it
takes the new proof templates from this checkout. A new full Lean
export runs the positive check as part of the arena audit.

The [separate live check](../formal/lean/audit/NativeProof/local_c_direct_live.py)
compiled both files in ordinary and ASan/UBSan builds. All four
processes produced the same 5,888 reply bytes for 35 calls plus
cleanup. Both observed programs passed checks for 13,045 stdio
operations. Repeating the check with `--sources DIR` pointing to
the archived `plain` and `observed` directories gave identical counts
and reply digests.

```sh
a=formal/lean/audit/NativeProof
python3.11 -B "$a/local_c_direct.py" --history "$history" --jobs 4 --controls
python3.11 -B "$a/local_c_direct_live.py" --history "$history"
```

##### Constructing lookup inputs on December 18

The [first command](../formal/lean/audit/NativeProof/LocalCDirectEnterFirst.lean.inc)
now starts at the System table constructor and reaches `lookup_end`.
Lean derives the [lookup entry conditions](../formal/lean/audit/NativeProof/LocalCLookupEntry.lean.inc),
exit storage and growth bound. The theorem takes successful scalar
conversions, initial storage, file conditions and an evaluation schedule.
It needs no intermediate memory, trace, Python verdict or evaluation
premise. The [composition proof](../formal/lean/audit/NativeProof/LocalCDirectEnter.lean.inc)
includes the two stderr submissions before lookup and proves preservation
in both directions for the modeled operations.

The [six examples](../formal/lean/audit/NativeProof/LocalCDirectEnterCases.lean.inc)
cover both removal cases and every combination of empty and nonempty
inputs on insertion, including two eight-byte inputs. The observed tick
is the number of nonempty inputs. All six final argument words are read
back. The first query misses at zero. Growth and next capacity both
equal the insert flag.

For a populated table the [result theorem](../formal/lean/audit/NativeProof/LocalCDirectEnterTable.lean.inc)
relates the returned words to the unique first match or end position
in the table before the new allocations. The [projected append](../formal/lean/audit/NativeProof/LocalCEntryFirst.lean.inc)
constructs a one-entry bucket and owner from zero headers. With separate
allocations for the resident and query, [key zero](../formal/lean/audit/NativeProof/LocalCDirectEnterSeed.lean.inc)
hits at index zero and keeps capacity one. [Key four](../formal/lean/audit/NativeProof/LocalCDirectEnterMiss.lean.inc)
selects the same bucket, misses at one and requests capacity two.
These cases supply the earlier allocation and append operands and
start the query with a fresh registry.

The run added 190 public theorem checks in 30 reusable modules and
31 in eight modules elaborated with the C files. The direct audit
now has **698 checks in 113 modules**. This incremental run matched
the 276 prior import sources byte for byte. Strict Lean and `leanchecker`
checked all additions and the changed layout module. All 18 C source
files matched regeneration. The 19 additional ABI assertions passed.
Swapping the block ID and size failed the expected offset assertion.
The nine new C mutations compiled and failed at their designated Lean
theorems, bringing the runner to 35 source mutations.
[Five semantic controls](../formal/lean/audit/NativeProof/LocalCPrepareControls.lean.inc)
cover occupied grants, input guards, registry exhaustion and unreadable
owner fields. The ordinary and sanitizer replays again agreed on all
5,888 reply bytes and checked 13,045 stdio operations per observed run.
The separate archive comparison regenerated 317 history sources and
matched the earlier 2,031 certificates. Production proof rules and
release artifacts are unchanged.

To reproduce from a complete history export on Darwin ARM64, use
the pinned Lean toolchain and run both commands. The first rebuilds
the imports in an empty directory and runs all controls.

```sh
a=formal/lean/audit/NativeProof
python3.11 -B "$a/local_c_direct.py" --history "$history" --jobs 4 --controls
python3.11 -B "$a/local_c_direct_live.py" --history "$history"
```

##### Deriving the first System insertion on December 18

The [successful path](../formal/lean/audit/NativeProof/LocalCDirectAppend.lean.inc)
runs from construction through lookup, the generated insert, the three
caller checks, six public reply calls and the owner update. The
[handoff](../formal/lean/audit/NativeProof/LocalCDirectAppendHandoff.lean.inc)
derives the input objects, allocation state and refusal index from the
same execution. A free 48-byte range is supplied for the allocator.
Lean derives the request, registry entry, event, destination contents
and owner IDs. Both orders of the two by-value argument reads work.
The [caller probes](../formal/lean/audit/NativeProof/LocalCAppendObserve.lean.inc)
include the before and after table images, the key and value samples
and six branch guards. The proofs construct both runs and preserve
the retained events, byte map and public stream relation for each
supported schedule.

[Five successful cases](../formal/lean/audit/NativeProof/LocalCDirectAppendCases.lean.inc)
cover empty and nonempty key and value combinations and two eight-byte
arguments. Equal single-byte inputs occupy distinct allocations with
IDs one and two. The bucket receives ID three.
[Registry agreement](../formal/lean/audit/NativeProof/LocalCAppendRegistry.lean.inc)
and admission for the retained query hold in the actual post-insert
state, before snapshots. The [refused path](../formal/lean/audit/NativeProof/LocalCDirectAppendRefused.lean.inc)
reaches the generated drop boundary for every valid pair. At that point
the request is 48, the table and owners remain zero and a successful
status check is impossible.

The incremental run added 149 axiom checks in 31 reusable
modules and 28 checks in six modules elaborated with C. The direct
audit now has **875 checks in 150 modules**. The 306 earlier import
sources matched byte for byte. Strict Lean and `leanchecker` checked
all additions. Regeneration changed the first two lines of each
`table_cases.c` to enable POSIX declarations. The other 16 files and
every later line matched. The 29 live modules passed with the current
sources. The 11 new C mutations compiled and failed at the designated
[source equations](../formal/lean/audit/NativeProof/LocalCDirectAppendText.lean.inc).
The driver now contains 46 mutations. The [allocator controls](../formal/lean/audit/NativeProof/LocalCGrantControls.lean.inc)
also cover inactive calls, duplicate requests, registry exhaustion
and occupied storage. Both source sets agreed on 5,888 reply bytes in
ordinary and sanitizer runs of 35 commands plus cleanup. Each observed
run checked 13,045 stdio operations. The separate archive comparison
regenerated 348 history sources and matched 2,031 earlier certificates.

Reproduce the source checks and controls with the two commands above
and a complete history export. This changes the maintainer audit only.

##### Proving first refusal cleanup on December 18

The [first System refusal](../formal/lean/audit/NativeProof/LocalCDirectCleanup.lean.inc)
now runs from the constructor through the error reply and the last
insert read before `snapshot`. From the earlier inputs, Lean derives
[readability of each live registry entry](../formal/lean/audit/NativeProof/LocalCReady.lean.inc),
including the unused bytes of `original` and the `claimed` field.
The [two drops](../formal/lean/audit/NativeProof/LocalCCleanupPair.lean.inc)
release the key before the value. When both own storage, the first
release copies the value registration into slot zero. The next search
reads the moved pointer, size and ID there. A single live entry copies
onto itself. Empty arguments do not call `free`.

For `n` nonempty inputs the [postcondition](../formal/lean/audit/NativeProof/LocalCCleanupOutcome.lean.inc)
gives zero live allocations, serial and drop count `n`, event count
`2*n`, a 48-byte request, no bucket grant and `inside` cleared. The first
`n` allocation events survive unchanged. The next `n` events and drop
records identify the actual releases. The table and all four owners
remain zero. Reads and repeat releases of freed bytes fail. The
[examples](../formal/lean/audit/NativeProof/LocalCDirectCleanupCases.lean.inc)
cover every combination of empty and nonempty inputs, equal contents
at distinct addresses and two eight-byte inputs, in both supported
argument orders.

The direct audit added 82 axiom checks in 20 reusable modules and
19 checks in five modules elaborated with C, reaching **976 checks
in 175 modules**. The incremental run matched all 337 earlier import
sources byte for byte. Strict Lean and `leanchecker` checked the new
modules. All 18 current C files matched regeneration. Ten new
[source mutations](../formal/lean/audit/NativeProof/LocalCDirectCleanupText.lean.inc)
compiled and failed at the intended equations, including reversed
destruction, omitted release and post-decrement of `live`. The runner
now contains 56 source mutations. The separate archive comparison
regenerated 368 history sources and matched all 2,031 earlier certificates.

The five [live refusal cases](../formal/lean/audit/NativeProof/local_c_direct_live.py)
start separate plain and observed processes in ordinary and ASan/UBSan
builds. All 20 runs agreed on the error reply, empty table, grant and
drop IDs, release order and empty final cleanup for their inputs.
The observed runs also checked the sequence from the failed pointer
word through guard 11, including pair and field addresses, byte images
and the event count at each probe. The [trace controls](../formal/lean/audit/NativeProof/local_c_refusal_controls.py)
accepted a 19-record suffix and rejected 171 omissions, duplications,
field edits and adjacent swaps. The 35-command history still matched
all 5,888 reply bytes and 13,045 stdio operations per observed run.
The live checks are separate from the Lean proof.

Reproduce from a complete history export on Darwin ARM64 with Lean
4.30.0. The first command rebuilds the imports and runs all controls.

```sh
a=formal/lean/audit/NativeProof
python3.11 -B "$a/local_c_direct.py" --history "$history" --jobs 4 --controls
python3.11 -B "$a/local_c_direct_live.py" --history "$history" --first-refusal
python3.11 -B "$a/local_c_refusal_controls.py"
```

##### Proving the first refusal snapshot and next guard on December 18

The [first refused row](../formal/lean/audit/NativeProof/LocalCDirectSnapshot.lean.inc)
now runs from table construction through `print_fields`. The
[stream proof](../formal/lean/audit/NativeProof/LocalCSnapshotRow.lean.inc)
gives the entire 108-byte stdout line, including its newline, and
the stderr ownership record followed by the arena lines. Both
executions append the same bytes to their incoming public streams.
The [input IDs](../formal/lean/audit/NativeProof/LocalCDirectSnapshotInputs.lean.inc)
and [allocation records](../formal/lean/audit/NativeProof/LocalCArenaCapture.lean.inc)
come from the original registrations and memory writes.

For `n` nonempty inputs, the [four snapshot calls](../formal/lean/audit/NativeProof/LocalCSnapshotCounts.lean.inc)
retain `79 + 17*n` actions. These comprise 18 stdout calls, `27 + 3*n`
stderr calls and `34 + 14*n` memory operations. All loads end at or
below the first payload boundary. The only stores clear `ndrops`,
`event_count` and `field_count`, in that order. The
[release lists](../formal/lean/audit/NativeProof/LocalCReleaseIds.lean.inc)
report the first `n` IDs in `inside`. Both other lists are empty.
The [event loop](../formal/lean/audit/NativeProof/LocalCArenaLoop.lean.inc)
reads the saved addresses as integers and prints all allocations,
then all releases, with the original lengths.

The [next loop test](../formal/lean/audit/NativeProof/LocalCDirectRow.lean.inc)
uses the [original count](../formal/lean/audit/NativeProof/LocalCDirectRowCount.lean.inc).
Both orders read the incremented row and the count. The opposite
branch [cannot complete](../formal/lean/audit/NativeProof/LocalCRowGuard.lean.inc).
A single row stops before the EOF test. With two through 35 rows,
the caller checks the next command flags and zeros `incoming`. It
retains the serial, the empty table, owner records, journal storage
and released bytes. The [examples](../formal/lean/audit/NativeProof/LocalCDirectRowCases.lean.inc)
exercise histories of length 1, 2 and 35, both guard orders and all
five first-row input pairs.

The [direct audit](../formal/lean/audit/NativeProof/local_c_direct.py)
now contains **1,129 axiom checks in 217 modules**. This adds 128
checks in the reusable proofs and 25 in the proofs elaborated with C.
Strict Lean and `leanchecker` checked 36 reusable and 12 live modules,
including all changes and their dependents. The incremental check
compared the unchanged imports with the previous qualified sources.
All 18 regenerated C files matched. All 19 new C mutations compiled
and failed at the intended source equations. The runner contains
75 mutations. The separate archive comparison reconstructed 402
history sources and matched the 2,031 ordered certificates.

The [live checks](../formal/lean/audit/NativeProof/local_c_direct_live.py)
passed all 20 isolated first refusals and the four 35-command runs.
Across the two observed builds, the refusal cases matched 486
individual snapshot submissions. The [controls](../formal/lean/audit/NativeProof/local_c_refusal_controls.py)
rejected 127 stdio edits and 171 transfer edits. The
[two-row check](../formal/lean/audit/NativeProof/local_c_row_live.py)
paired the five refusals with two removal misses and three more
refusals. All 100 processes passed across plain and observed ordinary
and ASan/UBSan builds. These runs also check the second call and cleanup.

Reproduce on Darwin ARM64 with Lean 4.30.0 and a complete history export.

```sh
a=formal/lean/audit/NativeProof
python3.11 -B "$a/local_c_direct.py" --history "$history" --jobs 4 --controls
python3.11 -B "$a/local_c_direct_live.py" --history "$history" --first-refusal
python3.11 -B "$a/local_c_refusal_controls.py"
python3.11 -B "$a/local_c_row_live.py" --history "$history"
```

##### Registering second-row inputs after refusal on December 19

The [second-row theorem](../formal/lean/audit/NativeProof/LocalCDirectReuse.lean.inc)
starts at table construction, executes the first refused insertion and
continues to the second `lookup_end`. It covers two through 35 declared
rows, both loop-test orders, both insertion and removal, and key and
value lengths from zero through eight. Each row has its own supported
argument schedule. The [entry proof](../formal/lean/audit/NativeProof/LocalCDirectReuseStart.lean.inc)
recovers all 16 free input bytes from the preceding execution. This
includes unused ends of short buffers. The [completion criterion](../formal/lean/audit/NativeProof/LocalCDirectReuseIff.lean.inc)
holds separately for the plain and observed programs. Given valid
individual placements and the other harness conditions, each can
finish through lookup exactly when the two new ranges are disjoint.
Either range can overlap storage released by the preceding row.

The [registry proof](../formal/lean/audit/NativeProof/LocalCReuseIdentity.lean.inc)
covers every active slot. With `s` earlier grants and `n` nonempty
arguments, the new IDs are exactly `s+1` through `s+n`. Live and event
counts both reach `n`. The [retained events](../formal/lean/audit/NativeProof/LocalCDirectReuseTrace.lean.inc)
include 13 operations per `fresh`, the byte stores, `memcpy`, ID and
descriptor operations, the value initializer and the insert test.
Before `record_inputs`, registration takes
[`5 + 3*insert + 17*n + key.length + value.length` actions](../formal/lean/audit/NativeProof/LocalCReuseCounts.lean.inc).
The [owner report](../formal/lean/audit/NativeProof/LocalCDirectReuseReport.lean.inc)
appends the new IDs to stderr after the complete prior report.
An inserted empty value prints `0` and a removal prints `null`.
The [lookup](../formal/lean/audit/NativeProof/LocalCDirectReuseLookup.lean.inc)
reports a miss and preserves the registry and exact free ranges.
The second call has yet to execute at this point.

The [direct audit](../formal/lean/audit/NativeProof/local_c_direct.py)
contains **1,244 axiom checks in 256 modules**. This increment checks
28 reusable and 11 live modules with strict Lean and `leanchecker`,
adding 94 and 21 checks respectively. Unchanged imports matched
previously checked sources. All 18 regenerated C files matched.
All nine new C mutations compiled and failed at their intended
equations, bringing the runner to 84 mutations. The archive check
reconstructed 430 history sources and compared 2,031 ordered certificates.

The [examples](../formal/lean/audit/NativeProof/LocalCDirectReuseCases.lean.inc)
cover 40 command pairs, a swap of both retired addresses with changed
lengths in a history declaring 35 commands and a one-byte overlap
rejected on both paths. The [System check](../formal/lean/audit/NativeProof/local_c_row_live.py)
passed all 100 runs. Each ordinary build reused 18 addresses in 16
of 25 pairs on this run. Neither sanitizer build reused an address.
The [first-fit slab check](../formal/lean/audit/NativeProof/local_c_reuse_live.py)
passed 320 runs across eight builds, including ASan/UBSan. Each build
reused 30 addresses, 15 at equal size, seven for longer inputs and
eight for shorter inputs. The four disposable probe builds checked
372 registrations. Both observed probe builds rejected all 73
[altered captures](../formal/lean/audit/NativeProof/local_c_reuse_controls.py).
The first-refusal runs and 298 separate snapshot controls also passed.

Reproduce on Darwin ARM64 with Lean 4.30.0 and a complete history export.

```sh
a=formal/lean/audit/NativeProof
python3.11 -B "$a/local_c_direct.py" --history "$history" --jobs 4 --controls
python3.11 -B "$a/local_c_row_live.py" --history "$history"
python3.11 -B "$a/local_c_reuse_live.py" --history "$history" --controls
python3.11 -B "$a/local_c_direct_live.py" --history "$history" --first-refusal
python3.11 -B "$a/local_c_refusal_controls.py"
```

##### Executing the second call after refusal on December 20

The [second call](../formal/lean/audit/NativeProof/LocalCDirectSecond.lean.inc)
starts at construction and follows a refused insertion. The
[caller entry](../formal/lean/audit/NativeProof/LocalCDirectSecondEntry.lean.inc)
comes from the two lookups, the intervening cleanup and registration,
and the writes to the request, grant and call flag. Both programs
reach the same memory with the same retained events. Lean derives
the public bytes appended to both streams. With valid individual
placements, [each execution finishes](../formal/lean/audit/NativeProof/LocalCDirectSecondIff.lean.inc)
through its stated endpoint exactly when the two new inputs are disjoint.

| Second command | Last proved operation | Result |
| --- | --- | --- |
| [Successful insertion](../formal/lean/audit/NativeProof/LocalCSecondSuccess.lean.inc) | Owner commit | A 48-byte bucket holds the two descriptors. The owner records both current input IDs and the new bucket ID. |
| [Repeated refusal](../formal/lean/audit/NativeProof/LocalCSecondFailureSnapshot.lean.inc) | Empty snapshot | The generated destructor releases each nonempty argument in order. The request is 48 and the grant is zero. |
| [Missed removal](../formal/lean/audit/NativeProof/LocalCSecondRemoveSnapshot.lean.inc) | Empty snapshot | The caller checks the query bytes and releases a nonempty query outside the generated function. Both request and grant are zero. |

The [journal theorem](../formal/lean/audit/NativeProof/LocalCDirectSecondEvery.lean.inc)
matches each current allocation to a live registration or its release
in every evaluation of either program. The [examples](../formal/lean/audit/NativeProof/LocalCDirectSecondCases.lean.inc)
cover five first inputs crossed with 15 second commands. In the
[address swap](../formal/lean/audit/NativeProof/LocalCDirectSecondIDs.lean.inc),
a three-byte key takes the old one-byte value address. The old key
address holds the new one-byte value. Success assigns IDs 3, 4 and 5.
Refusal releases 3 and 4. A missed removal releases only 3. Overlapping
the live inputs by one byte precludes completion on both paths.

The direct audit now has **1,403 axiom checks in 311 modules**.
Strict Lean and `leanchecker` checked 48 new reusable modules and
seven new live modules, adding 143 and 16 checks respectively.
The incremental run matched the earlier sources and checked the
import order of all 467 dependencies. All 18 regenerated C files
matched the prior current inputs. The 12 new source mutations compiled
and failed at their designated equations, bringing the suite to 96.
The archive check reconstructed 478 history sources and matched
2,031 ordered certificates. No production proof rule changed.

The [live check](../formal/lean/audit/NativeProof/local_c_second_live.py)
ran **600 two-command histories** across plain and observed System and
first-fit slab builds, both ordinary and ASan/UBSan. Each build covered
40 insertions, 20 repeat refusals and 15 missed removals. It checked
110 second-row allocations, 80 live descriptor images and 80 releases
during final destruction. Each observed build checked 5,060 transfer
records and 36,530 System or 36,605 slab stdio operations. Each rejected
all 184 [altered captures](../formal/lean/audit/NativeProof/local_c_second_controls.py).
The prior 100 System and 320 slab runs, 35-command replay, first-refusal
cases and 298 snapshot controls also passed.

Reproduce on Darwin ARM64 with Lean 4.30.0 and a complete history export.
Run the preceding regression commands as well when checking both rows.

```sh
a=formal/lean/audit/NativeProof
python3.11 -B "$a/local_c_direct.py" --history "$history" --jobs 4 --controls
python3.11 -B "$a/local_c_second_live.py" --history "$history" --controls
```

The [proof boundary](native-proof-soundness.md#direct-c-insertion-and-safety)
leaves the store at [stage S0](arm64-qualification-inventory.md#store-demo).
Next, prove the populated snapshot through claim checks, descriptor and
payload reads and field output. Prove the post-snapshot owner and arena
reports, the next loop test, EOF and table destruction. Allow a bucket
to occupy a former input address. Prove preservation for replacement,
successful removal and further growth. Compose the probes inside the
generated functions and prove the argument-capture helpers and remaining edits.
Cover the missing interleavings within owner comparisons and the other
predicate argument orders with both logs. Verify the mapping through
preprocessing and Clang. Cover subobject lifetimes, pointer provenance,
restricted pointers, indeterminate bytes, fortified library bounds, private file identity
and effects on resource availability. Connect the System and both
slab implementations to the same semantics. Verify the
[control](native-proof-soundness.md#direct-c-branch-choices),
[assignment](native-proof-soundness.md#projected-c-assignments)
and scope projections, and extend the observation proofs to
arbitrary histories. The
[scope of the replay](native-proof-soundness.md#local-table-copies-and-returned-values)
still leaves the allocator implementation, C pointer provenance,
outer store and undo callers, physical history links, extraction from
validated Core and C, ghost erasure, nominal type identities, compiler
equivalence and independent review open.

The earlier history rerun used the same frozen executable with Lean hidden
for native coverage and verification. The seven acceptance fixtures,
pinned Norito, text, collections and the store reproduced all eleven
reports byte for byte. Their 6,975 ordered rows include overlapping
packages. All 2,804 pinned Norito obligations replayed. The verifier
accepted the 2,031 store witnesses without search or a cache. A locked
rebuild reproduced the lock, executable, Ofuda and all witness files.
Both typed readers accepted those witnesses and agreed on 616 controls.
The release remains at stage S0.

On December 14, 2026, Apple ARM64 build `acb6021b…e34c5cc3` replayed
all 2,031 obligations with Lean hidden. Independent verification of
the local, unreviewed release regenerated 14 source records and accepted
all 2,031 witnesses without a cache or search. The assumptions and
partial-function lists were empty. The executable matched the verifier's
rebuild byte for byte. Both typed readers agreed on 616 controls and
accepted all released certificates. Every ID, goal, class, rule and
evidence profile in the coverage report matched the release.

The locked rebuild reproduced the lock, executable, Ofuda and all
witness bytes. The demo printed `green`, `-`, `green` on separate lines.
The three tests and 34 linked examples agreed with the interpreter
in ordinary checked, AddressSanitizer and ThreadSanitizer runs. None
were skipped. The [demo tests](../crates/kamotsu/tests/services_acceptance.rs)
matched output, allocation count and status in the interpreter and
instrumented checked and release C for the successful run and all
28 failures. At position 21, the CLI also stopped with status 1
immediately after reporting the read error.

The seven 0.1 fixtures retained all 317 goals. The pinned Norito
library retained 2,804. All 3,121 matched by ordered ID, class, goal
digest, replay status, translation and evidence profile. Both signed
Norito release tests passed, covering 2,747 goals on `5d44e692` and
2,804 on `00df9543`. Those tests need the historical library Git
objects, including the corresponding SHA-2 revisions.

In separate copies, zeroing the first row of weights and recomputing
the evidence digest failed verification with K0402 for both
`main::same_bytes#s16.bounds.1` and `kvstore::get#s8.postcondition.1`.
Replacing just the attribute with spaces kept the Core and source
positions intact. The verifier refused the changed file, source tree
and public interface digests with O0701. Across the three packages,
the [report controls](../formal/lean/audit/NativeProof/linked_report_controls.py)
rejected 93 edits, including swapping legal translation names while
preserving the histogram.

The [lookup test](../examples/0.2/kvstore/src/main.mkt) keeps a ghost
copy of the lookup result before matching on it. The
[proof](../examples/0.2/kvstore/src/main.proof.mkt) first establishes
which value was inserted, then uses the successful result and its
payload to rule out absence and recover the stored bytes. Native
replay closed 1/1 for `inserted_lookup`, 3/3 for `known_lookup` and
9/9 for `put_then_get_returns_the_value`. Changing only the expected
byte from 118 to 119 left exactly
`main::put_then_get_returns_the_value#s12.assert.1` open.

The three branch assertions in `undo` establish that an empty pop
leaves the map and history intact and that a failed restore returns
the node to the original stack. All 23 obligations of `undo` replay,
including seven refinement checks, the call to `restore_into` and
the origin postcondition. All 13 obligations of `restore_into` replay.

The 13 store examples contribute 40 example obligations, 20 refinement
checks and 11 checks of specification expressions. The 12 string
examples add 30 goals and the nine table examples add 42. The key parameter
of `get`, `put`, `delete` and the output helper `show` carries the
`str` predicate at the logical slice boundary. The compiler must
check it at each call. The two prefix lemmas for `find` expose the empty
fold and a single update. Two separate lookup lemmas establish absence
from the empty map and preservation of absence at an unequal key.
The loop in `equal` relates individual bytes to the same projections
used by the accessor contracts.

The `replay_zero` lemma evaluates replay on a concrete empty map and
empty history. The constructor explicitly establishes both of these
facts and rewrites its origin through the replay equation. This closes
all eight `kvstore::new` goals and the lemma's own obligation.

The initial empty view alone cannot establish that undo restores the
immediately preceding value. For instance, a second write to a key could
incorrectly record absence again. Replaying both records would still
yield the initial empty map. Each successful write now promises the
recorded key, the old lookup and the old tail. Errors preserve the stack.
An empty store has no history and successful undo pops exactly one
present node. The three interpreter tests, all 34 linked examples and
all 12 allocation failure positions passed with these contracts.
Replacing the saved value by `None` on an overwrite violated the fifth
`put` postcondition in the undo test. These execution checks leave the
symbolic obligations in place.

The new [prepared interpretations](../kotowari/A3-native-linear.md#closed-collections-and-records)
have separate evidence identities. On Apple ARM64, build
`362b71cf…dc688747` verified three focused local releases with Lean
hidden. A recursive map fold replayed 4/4, a checked depth increment
4/4 and a closed collection with record keys 2/2. For each package a
clean locked rebuild reproduced the lock, executable, Ofuda and witness
bytes. False assertions blocked release and rehashed malformed weights
failed verification. The independent readers agreed on 411 controls
and accepted the ten certificates. This exercise used an earlier
snapshot of the three rules, before the symbolic key update extension.

Build `7c81231d…6f6d6f98` additionally proved four symbolic map lemmas
for an empty map, insertion, removal and an update at another key.
The locked rebuild matched. Removing the distinction between the keys
left the other-key lemma open and blocked release. The two independent
readers agreed on all 411 controls and accepted all 14 certificates
from the four focused packages. Both also read all 2,197 certificates
from the six service releases.

A two-bucket control on `082fff08…80bb0f05` replayed both goals and
reproduced the local release byte for byte. Swapping the buckets opened
the postcondition and blocked release. Substituting a zero weight and
recomputing its evidence digest failed verification with K0402. The
[regression](../crates/kamotsu/src/native_proof/replay_tests/record_paths.rs)
also rejects negative, out-of-bounds and oversized literal indices.

The [range and lookup proofs](../formal/lean/audit/NativeProof/StructuralWf.lean)
and 37 isolated axiom checks passed Lean and `leanchecker`. On the
2,031-goal source, the [store audit](../formal/lean/audit/NativeProof/kvstore_decrease.py)
covers 610 obligations, the [linked string audit](../formal/lean/audit/NativeProof/text_contracts.py)
covers 206, the [collection helper audit](../formal/lean/audit/NativeProof/linked_library_coverage.py)
covers 218 and the [collection lemma audit](../formal/lean/audit/NativeProof/collection_lemmas.py)
covers 997. Together these cover **2,031/2,031 obligation IDs with 1,879
distinct goal digests**. Each ID gets the original proposition as a Lean theorem
type and its own axiom check. The count includes repeated call sites and
excludes supporting lemmas. Proving a linked goal again in a standalone
library does not add a second ID.

| Scope | Statements |
| --- | ---: |
| `new`, `get` and `push_byte` | 17 |
| `put` and `delete`, including all intermediate checks | 121 |
| [Undo](../formal/lean/audit/NativeProof/StoreUndo.lean.inc) and [restoration](../formal/lean/audit/NativeProof/StoreRestore.lean.inc) | 36 |
| [Byte copy loop](../formal/lean/audit/NativeProof/StoreCopy.lean.inc) | 25 |
| Other store definitions and proof helpers | 70 |
| All 13 store examples | 71 |
| **Store module** | **340** |
| [Lookup and deletion callers](../formal/lean/audit/NativeProof/StoreCaller.lean.inc), [undo caller](../formal/lean/audit/NativeProof/StoreCallerUndo.lean.inc) and [demo](../formal/lean/audit/NativeProof/StoreDemo.lean.inc) | 74 |
| **Both local modules** | **414** |
| Linked [map view and constructor](../formal/lean/audit/NativeProof/StoreMapView.lean.inc) | 18 |
| [Lookup](../formal/lean/audit/NativeProof/StoreMapGet.lean.inc), [insert](../formal/lean/audit/NativeProof/StoreMapInsert.lean.inc) and [remove](../formal/lean/audit/NativeProof/StoreMapDelete.lean.inc), including ten returns | 77 |
| Search and update lemma conclusions | 10 |
| Linked [map and sequence helpers](../formal/lean/audit/NativeProof/StoreLaws.lean.inc) | 49 |
| All nine linked [table examples](../formal/lean/audit/NativeProof/StoreExamples.lean.inc) | 42 |
| [Collection definitions](../formal/lean/audit/NativeProof/CollectionDefinitions.lean.inc) | 29 |
| [Bucket selection, equality and search](../formal/lean/audit/NativeProof/CollectionSearch.lean.inc) | 52 |
| [Entry and bucket append](../formal/lean/audit/NativeProof/CollectionAppend.lean.inc) | 76 |
| [Value replacement and erasure](../formal/lean/audit/NativeProof/CollectionReplace.lean.inc) | 61 |
| [Prefix validity](../formal/lean/audit/NativeProof/CollectionValidityLemmas.lean.inc) and [lookup](../formal/lean/audit/NativeProof/CollectionLookupLemmas.lean.inc) | 145 |
| [Appending an entry](../formal/lean/audit/NativeProof/CollectionPushLemmas.lean.inc) and [replacing a value](../formal/lean/audit/NativeProof/CollectionReplaceLemmas.lean.inc) | 194 |
| [Removing an entry](../formal/lean/audit/NativeProof/CollectionEraseLemmas.lean.inc) and [preserving prefixes](../formal/lean/audit/NativeProof/CollectionPrefixLemmas.lean.inc) | 166 |
| [Table search](../formal/lean/audit/NativeProof/CollectionTableSearch.lean.inc) and [equality](../formal/lean/audit/NativeProof/CollectionTableEqual.lean.inc), including access checks | 165 |
| Table [insert](../formal/lean/audit/NativeProof/CollectionTablePush.lean.inc), [replace](../formal/lean/audit/NativeProof/CollectionTableReplace.lean.inc) and [erase](../formal/lean/audit/NativeProof/CollectionTableErase.lean.inc) steps, including access checks | 327 |
| **Linked collections** | **1,411** |
| **Linked strings** | **206** |
| **Complete linked store** | **2,031** |

Compared with the 2,023-goal inventory of December 13, 2,006 IDs
retain their classes and digests, including all 997 collection lemma
obligations. Six IDs have changed propositions, 11 disappeared and 19
are new. All changes belong to `main`, `show` or `same_bytes`. Some IDs
share a proposition. For example, `other_cell` and `untouched_cell`
need identical bounds at different sites. The
24 obligations in `undo_restores_the_previous_view`
include all four assertions about success and the caller's lookup results.
The demo obligations establish the emitted call and branch conditions.
The separate caller proof specifies the bytes printed by the program.

The observer rejected four edited programs and obtained identical
declarations and goals with one and twelve workers. The
[input controls](../formal/lean/audit/NativeProof/kvstore_controls.py)
exercise 16 store, eight string and 18 collection changes to inventories,
theorem slots, axiom checks, statements and digests. They include hiding
a proof file in a block comment, adding a section premise and moving
checks into a definition that never runs. Scope controls omit one of two
sites with the same digest and try counting an ID in two families.
Two [interpreter controls](../crates/kamotsu/tests/services_acceptance.rs)
clear the history while leaving the expected bytes in the map. Losing
the tail on success violated `undo` postconditions 3 and 4. Losing the
head on allocation failure violated 3 and 5 at positions 11 and 12.

For a source control, start each row with a fresh copy of
`examples/0.2/kvstore`. Make the replacement only in `pub fn undo` in
`src/kvstore.mkt`. Run `kamotsu --package COPY prove --native-proofs --item kvstore::undo`
with Lean hidden. Build `f2d780c0…be065017` proved 23/23 on the original.
All three edits returned exit status 1. IDs below omit `kvstore::undo#`.

| Replace | With | Proved | Open obligations |
| --- | --- | ---: | --- |
| `s.undo = Some(node);` | `s.undo = None;` | 22/23 | `s21.assert.1` |
| `s.undo = mem_replace(&mut (*node).rest, None);` | `s.undo = None;` | 20/22 | `s28.precondition.2`, `s33.postcondition.4` |
| `Ok(false)` | `Ok(true)` | 22/23 | `s34.postcondition.1` |

In the first row the later history postcondition can use the assertion
as a premise. The assertion itself remains open and blocks admission.
The second edit removes the call that extracts the tail, changing both
the number and the numbering of obligations.

The 997 proofs cover 37 collection lemmas. There are 319 obligations
from [collections.mkt](../std/collections/src/collections.mkt) and 678
from [collections.proof.mkt](../std/collections/src/collections.proof.mkt).
They comprise 517 checks of specification expressions, 378 preconditions,
45 lemma conclusions, 41 assertions and 16 termination checks. The six
table lemmas account for 492 intermediate checks. Their ten conclusions
were already covered. Each of the 272 [table access proofs](../formal/lean/audit/NativeProof/CollectionTableRange.lean.inc)
uses its own emitted index, bounds and branch hypotheses.

Run `--prove-lemmas` to recheck these 997 obligations under both the
standalone collection declarations and the linked store declarations.
Use `--prove-all` for all three declaration contexts. In standalone
collections the 997 lemma obligations and 218 helpers are joined by
196 map operations, laws and examples and 206 string obligations. This
checks all 1,617 under those definitions, even when the same raw
statement also appears in the store. Standalone text contributes 206
separate checks.

Both commands can run without reports or with all three reports and
`--kamotsu` pointing to their producer. The latter also compares every
ordered ID, class and digest against native coverage, recomputes the
source tree and replay base and requires complete replay. Use
`--report-controls` to reject changed reports, including a single open
row inside apparently successful totals. The audit pins the translation
and evidence profile for every ID. A change of proof strategy needs review
even if the aggregate counts are identical. The `--remaining`
option writes a new TSV of IDs outside the full audit scope in native
order. A scope comparison alone does not run Lean. With `--prove-all`,
the driver rejects any gap and creates the empty TSV only after Lean
and `leanchecker` succeed.

**No obligation family remains open in this linked inventory.** Use
`--traces FILE` with `--prove-all` to save the 29 interpreter runs with
their Core and generated C digests. The
[linked ARM64 check](arm64-qualification-inventory.md#store-demo)
matched all 29 and checked 26 reached reads on the verified executable.

**History cleanup on December 15.** The
[linked destructor proof](../formal/native/kvstore/DropImage.lean.inc)
uses the actual words for both routines and the shared `free` stub.
For a valid finite chain it checks the loads, exact order of releases,
return target, saved registers and stack use. A node call borrows the
root and a box call frees it. The [caller proof](../formal/native/kvstore/DropCallers.lean.inc)
checks all eleven direct call sites, including two outside the observed
paths. A [live memory replay](../formal/native/kvstore/DropMemory.lean.inc)
checks every read against the surviving blocks. An absent value never
requires initialized payload bytes.

The 29 demo runs reached 50 destructor calls. The proof reads the active
fields from the captured bytes and matches the release addresses and
local stack peaks. The [observer](../formal/native/kvstore/drops.py)
counted 94 releases in those routines and 25 more by their callers.
The [successful undo proof](../formal/native/kvstore/DropDetach.lean.inc)
also checks the three words that save the tail at SP + 192 and clear
the old link. It proves the tail's bytes and ownership survive for
arbitrary chain lengths under the memory and stack premises. The clean
run and refusals 27 and 28 supply the same three-node input. Skipping
the clear would leave a dangling pointer for every nonempty tail.
Twenty changed observations were rejected, bringing the linked
driver to 34 controls. Reproduce with the
`formal/native/kvstore/verify.py` command below. The optional
`--export-proofs DIR` retains the specialized Lean sources. See the
[exact scope](arm64-qualification-inventory.md#releasing-undo-histories).

The first remaining proofs concern the Rust translation from validated
Core types and nominal IDs to graph slots and the correspondence between
Core and the modeled operations. In particular, arbitrary linked callers
must still establish the physical chain and private stack budget at
destructor entry. The demo covers one sequence.
General release-code equivalence and independent review remain open.

The [CI job](../.github/workflows/kamotsu-package-tests.yml) produces fresh
reports before installing Lean and runs the full audit, report controls,
proof mutations and invalid-table examples. See the
[trust assumptions](native-proof-soundness.md#store-result-lookup-and-path-rules).

Reproduce from a frozen checkout. Keep the binary fixed for the entire
run and direct any release or mutation to the copy. The typed reader
requires the compiled `audit.NativeProof.EvidenceRead` module. On a fresh
checkout, run `lake build Makoto.V2 Makoto.Proof.Seq Makoto.Proof.Termination Makoto.Proof.Word`
and `lake env python3 -B audit/NativeProof/check_modules.py` from
`formal/lean` to prepare the audit modules.

```sh
set -eu
cargo test --locked --offline -p ukehi --lib countdown::collections_tests
cargo test --locked --offline -p kamotsu --lib native_proof::lower::tests
cargo test --locked --offline -p kamotsu --lib -- closed_store record_paths structural_wf fold_step map_cancel map_updates
cargo test --locked --offline -p kamotsu --test linked_countdown
cargo test --locked --offline -p makoto-front --lib -- kvstore_ tests_02::alloc_result
cargo test --release --locked --offline -p makoto-interp --lib
cargo test --release --locked --offline -p kamotsu --test services_reserve
python3 -B formal/lean/audit/NativeProof/runtime_entry.py
python3 -B formal/lean/audit/NativeProof/runtime_refinement.py --mutations
python3 -B formal/lean/audit/NativeProof/core_witness.py
cargo test --release --locked --offline -p kamotsu --test services_acceptance -- kvstore_demo_
cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored
cargo test --locked --offline -p kamotsu --test services_acceptance -- kvstore_replays_each_origin kvstore_colliding_keys kvstore_failed_growth kvstore_undo_distinguishes
cargo test --release --locked --offline -p kamotsu --test services_acceptance -- --ignored kvstore_passes kvstore_native_and_sanitized kvstore_survives_every_allocation_failure
cargo test --locked --offline -p kamotsu --test services_std -- chain_lookup failed_growth appending_a_duplicate replacement_must removal_must replacing_and_removing
cargo test --release --locked --offline -p kamotsu --test services_std owned_table_release
cargo test --locked --offline -p kamotsu --test services_std appending_an_owned_entry
cargo test --locked --offline -p kamotsu --test services_acceptance -- kvstore_checks_the_saved_value kvstore_lookup_proves kvstore_undo_replays kvstore_proves_all_four kvstore_undo_restores kvstore_proves_the_saved_lookup
python3 -B formal/lean/audit/NativeProof/evidence_wire.py --controls
python3 -B formal/lean/audit/NativeProof/evidence_read.py
cargo build --release --locked --offline -p kamotsu
out=$(mktemp -d)
cp "${CARGO_TARGET_DIR:-target}/release/kamotsu" "$out/kamotsu"
cp -R examples/0.2/kvstore "$out/store"
cp -R std/collections "$out/table"
cp -R std/text "$out/text"
(
  export PATH=/usr/bin:/bin:/usr/sbin:/sbin KAMOTSU_EVIDENCE_CACHE=off
  "$out/kamotsu" --package "$out/text" proof-coverage --report "$out/text.json"
  "$out/kamotsu" --package "$out/table" proof-coverage --report "$out/table.json"
  "$out/kamotsu" --package "$out/store" proof-coverage --report "$out/coverage.json"
  "$out/kamotsu" --package "$out/store" build --release --native-proofs --unreviewed
  "$out/kamotsu" --package "$out/store" verify --policy "$out/store/Kotowari.toml" --unreviewed \
    "$out/store/target/release/kvstore.ofuda" "$out/store/target/release/kvstore"
  cp "$out/store/Kamotsu.lock" "$out/first.lock"
  mv "$out/store/target" "$out/first"
  "$out/kamotsu" --package "$out/store" build --release --locked --unreviewed
  cmp "$out/first.lock" "$out/store/Kamotsu.lock"
  diff -rq "$out/first/release" "$out/store/target/release"
  "$out/store/target/release/kvstore" > "$out/transcript"
  printf 'green\n-\ngreen\n' | cmp - "$out/transcript"
)
(cd formal/lean && lake build Makoto.V2 Makoto.Proof.Seq Makoto.Proof.Termination &&
  lake env python3 -B audit/NativeProof/linked_library_coverage.py --release --prove-all \
    --text "$out/text.json" --collections "$out/table.json" --kvstore "$out/coverage.json" \
    --kamotsu "$out/kamotsu" --report-controls --remaining "$out/remaining.tsv" \
    --traces "$out/traces.json" &&
  test -f "$out/remaining.tsv" && test ! -s "$out/remaining.tsv" &&
  lake env python3 -B audit/NativeProof/kvstore_controls.py --release --lean --sanitize \
    --export-history "$out/history")
python3 -B formal/lean/audit/NativeProof/evidence_read.py \
  --ofuda "$out/store/target/release/kvstore.ofuda"
# On Darwin ARM64 with Xcode and the pinned Lean tools on PATH
python3 -B formal/native/kvstore/verify.py --package "$out/store" \
  --kamotsu "$out/kamotsu" --ofuda "$out/store/target/release/kvstore.ofuda" \
  --traces "$out/traces.json" --lean --mutations --report "$out/linked-execution.json" \
  --export-proofs "$out/linked-proofs"
```

#### Owned strings

Lean 4.30.0 and `leanchecker` checked **206/206** original IDs both in
`std/text` and under the linked store declarations. This extends the
14 postconditions and assertions to all 21 method and view obligations,
32 [definition checks](../formal/lean/audit/NativeProof/TextDefinitions.lean.inc),
47 [width and scan checks](../formal/lean/audit/NativeProof/TextWidths.lean.inc),
76 [transfer and append checks](../formal/lean/audit/NativeProof/TextTransfer.lean.inc)
and 30 obligations from the [twelve examples](../formal/lean/audit/NativeProof/TextExamples.lean.inc).
Four extra counterexamples change only the last byte of a valid scalar.
Each width from one to four becomes zero. These controls do not add to
the count.

All **206/206** obligations of the complete six-method library replayed
on `082fff08…80bb0f05`. With Lean hidden and the cache disabled, local
release and independent verification passed with an empty assumption
ledger. The locked rebuild reproduced all 208 output files and the lock.
Both typed readers agreed on 411 controls and accepted all 206 certificates.
All 206 standalone statements matched their linked store counterparts
byte for byte. Their goal digests bind different package declarations.
Omitting the fourth byte equality left `width_4` open. Omitting the
append left the success content postcondition open.

The [release regression](../crates/kamotsu/tests/services_std.rs) runs with
`cargo test --release --locked --offline -p kamotsu --test services_std owned_string_`.
The repeat with `082fff08…80bb0f05` verified all 206 certificates and
reproduced the same library Core. Each build reproduced its own lock,
Ofuda and witnesses from scratch. Omitting the verifier's allocation
permission gave O0916. In separate copies, replacing the weights with
zeros and recomputing the evidence digests for `append_text#d.lemma.1`
and `try_push_str#s11.postcondition.1` gave K0402 at the edited goal
on both builds.

The [source lemmas](../std/text/src/string.proof.mkt) transfer each of the
four scalar widths and induct on the number of remaining bytes. The
interpreter test appends all four widths after an embedded zero and
exercises allocation failure during construction, cloning and append.

The [owned string](../std/text/src/string.spec.mkt) now declares all six
public methods in its sealed interface. Moving four contracts out of the
implementation preserved all 50 standalone goal IDs, classes, digests and
replay results. With the two source assertions in
[`try_clone` and `try_from`](../std/text/src/string.mkt), build
`94ce9314…8aa18a9b` replayed 51/52 instead of 47/50. All 48 retained
IDs kept their classes, digests and results. The two success postconditions
moved from statement 14 to 15. Both now replay along with the assertions.
The [copy regression](../crates/kamotsu/tests/services_std.rs) checks four
goals per method. Omitting the copy opens the clone assertion or the
construction postcondition. Twelve positive and negative examples added
30 proved goals. All 52 earlier IDs retained their classes, digests and
results. At that stage the library replayed **81/82**. The last open goal was
`string::string::String::try_push_str#s10.postcondition.1`, UTF-8 validity
after successful concatenation. The [Lean audit](native-proof-soundness.md#owned-strings)
now covers that result and every intermediate obligation of the complete library.

An earlier rehearsal excluded `try_push_str` and its examples.
That five-method library passed all 71 obligations and independent
verification with no assumptions. The clean locked rebuild matched 74
files, including the lock. The verifier refused the release without the
explicit allocation policy. A repeat on `d2706ea1…40d3f99b` matched
all 82 standalone IDs, goal digests, classes and replay results. On the
five-method copy, verification and the byte comparison passed again.
The Rust and Lean readers agreed on 411 controls and accepted all
71 certificates from that release. Omitting the allocation policy
produced O0916. These local rehearsals carry no human approval.

To reproduce the complete library check, use a frozen compiler with
Lean hidden. The disposable verifier policy permits allocation.

```sh
copy=$(mktemp -d)
clean=$(mktemp -d)/rebuilt
cp -R std/text/src std/text/Kamotsu.toml "$copy/"
printf '[capabilities]\nallow = ["alloc"]\n' > "$copy/Kotowari.toml"
export KAMOTSU_EVIDENCE_CACHE=off
kamotsu --package "$copy" build --release --unreviewed --native-proofs
(cd "$copy" && kamotsu verify --unreviewed --policy Kotowari.toml \
  target/release/makoto_text.ofuda target/release/makoto_text)
mkdir "$clean"
cp -R "$copy/src" "$copy/Kamotsu.toml" "$copy/Kotowari.toml" "$copy/Kamotsu.lock" "$clean/"
kamotsu --package "$clean" build --release --unreviewed --locked
cmp "$copy/Kamotsu.lock" "$clean/Kamotsu.lock"
diff -r "$copy/target/release/" "$clean/target/release/"
# In the maintainer environment with the Lean audit modules built
python3 -B formal/lean/audit/NativeProof/evidence_read.py \
  --ofuda "$copy/target/release/makoto_text.ofuda"
```

#### Earlier store measurements

The [store examples](../examples/0.2/kvstore/src/kvstore.spec.mkt) build
an empty table or a singleton from checked UTF-8 bytes. The constructors
keep the bucket layout private. Each `Some(UndoNode { … })` supplies an
exact payload for the expected box in a closed example. The store's three
tests passed in the interpreter on Apple ARM64 with no unknown checks,
both normally and at each of the 12 allocation failure positions. All 13
store examples and all 12 linked string examples passed. The entry point
printed `green`, `-` and `green` in order.
In disposable copies the keys `h`, `i`, `j` and `k` exercised all four
buckets. Byte 255 violated the precondition of `string::from_bytes`.
Expecting the newer value after a successful undo failed the test.

Build `bbaacb4c…c465ea32` checked a free `view` function together with
views of a plain record and a generic record instantiated at `u8`. Five
of five obligations replayed on release and independent verification.
The locked build matched the executable, Ofuda, evidence and lock with
Lean hidden. Replacing the expected 4 with 5 left the second assertion
open and refused release with K0301. The original seven fixtures kept
all 317 ordered IDs, digests and replay results. On the four focused
releases for guarded results, reached matches, finite collections and
record views, both typed readers accepted 27 certificates and agreed on
231 controls. The independent printer reconstructed the corresponding
27 statements and matched each goal, evidence and base digest.

Ukehi generated all 340 statements for the linked store. At that milestone the
[recursive record emitter](../crates/ukehi/src/render/recursive.rs)
accepted a single `Option<Box<Self>>` link, including a named refinement
of the base record. The default ends at `None`. In the `Some` case the
structurally recursive predicate checks every ordinary field, the
child's full base predicate and the child's own invariant. The outer
option guard and depth comparison remain visible in the generated
goals. Two links, vector recursion, mutual recursion and links paired
with a cell were rejection controls. The helper also refuses predicates
that depend on a spec function or quantified binder.

The [binary tree fixture](../examples/learn-tree/README.md) now exercises
two direct, unrefined links. Ukehi generates all four child-presence cases
and checks each present child's full record predicate. The default has two
empty links. Refined links still require a single child. Three links,
indirect cycles and links paired with a cell remain unsupported. This
extends record rendering within the existing native interpretation. The
linked countdown rule and the arithmetic checker are unchanged.

```sh
cargo test --locked --offline --release -p ukehi render::recursive
cargo test --locked --offline --release -p kamotsu --test learn shapes::binary_tree
```

Native replay accepted 22/22 original obligations, 35/35 for the guarded
affine preview and 31/31 for direct field access. Incorrect weights on
either child left a postcondition open. The acceptance run reported 317/317 on the seven
examples and 2,804/2,804 on the pinned Norito library. The separate
`--lean-proofs` verifier still rejects the recursive declarations with
`W0003` for both one and two links.

The [recursive fold](../examples/learn-fold/README.md) uses a private
helper with a decreasing unsigned counter. The [two-hop network](../examples/learn-graph/README.md)
and [four-hop relay](../examples/learn-relay/README.md) use ordinary
bounded loops. Replay accepted 54/54, 169/169 and 258/258 obligations
respectively, each with zero assumptions. The sealed contracts only
partially specify the results. Check the independent predictions with
the [native benchmarks](learn.md#run-the-native-benchmarks).

```sh
cargo test --locked --offline --release -p kamotsu --test learn
```

The [attributed graph](../examples/learn-features/README.md) replayed
263/263 obligations for the standard two-hop implementation and
342/342 for the version that gathers messages directly on small graphs. The
[eight-hop model](../examples/learn-deep-graph/README.md) replayed
488/488 and the [eight-hop relay with features](../examples/learn-deep-features/README.md)
replayed 721/721. All four had zero assumptions. The compiler now lowers eligible
recursive tree folds to an explicit continuation stack after proof replay.
The learned tree still has 54/54 obligations. This lowering relies on the
trusted native backend. Its regression compares checked and release
results against an independent computation, including an asymmetric tree
with 100,001 levels along the main branch. The native fold benchmark
also checked both the teacher and the learned function on a 262,144-level
chain in a worker with a 64 KiB stack.

```sh
cargo test --locked --offline --release -p makoto-cgen --lib fold_stack
```

The [vector state example](../examples/learn-hidden/README.md) admits a
two-channel implementation with 379/379 obligations and no assumptions
using direct message gathering on short edge lists. The eight-hop walk
counter replayed 370/370 using a second channel for the previous step.
The scalar versions with alternating byte buffers replayed 400/400 for
walks and 644/644 for the eight-hop relay with attributes. Both variants
use the original contracts.

The [graph output examples](../examples/learn-outputs/README.md)
replayed 325/325 obligations for the two-byte root result, 186/186
for the record of two per-node arrays and 136/136 for a single array.
The [tree with two hidden totals](../examples/learn-hidden-fold/README.md)
replayed 85/85 at width two and 115/115 at width four. All five
implementations used zero assumptions. These counts cover the contracts.
Separate native checks compare every output against independent
calculations on 640 graphs and 272 trees.

The [variable-length graph examples](../examples/learn-variable-graph/README.md)
replayed 241/241 obligations for two bytes per vertex and 127/127 for
one byte. The [tree output examples](../examples/learn-tree-outputs/README.md)
replayed 146/146 for the root pair, 134/134 for a score at each node and
133/133 for pairs in postorder. All five used zero assumptions. The
contracts leave agreement with the teacher on arbitrary inputs open.
Independent native checks covered 640 graph cases, 19 graph fallback
cases and 270 tree cases across the five fits. All 15 tree workloads
ran on a 64 KiB worker stack, including depth 262,144. Native selection
checked the length and live bytes of owned results and released them
between passes.

With the [benchmark setup](learn.md#run-the-native-benchmarks), reproduce
the output checks and inspect the paired timings with these commands.

```sh
cargo test --release --locked --offline -p kamotsu --test learn owned_outputs
for suite in learn-tree-outputs learn-variable-graph; do
    python3 -B "examples/$suite/benchmark.py" \
        --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
        --report "$out/$suite.json" || break
done
```

The [graph filter](../examples/learn-length-graph/README.md) and
[tree expansion](../examples/learn-length-tree/README.md) learn a
feature threshold and two emission counts. The optimized packages
replayed 94/94 and 62/62 contract obligations respectively. A separate
finite comparison executed both checked functions on all 728 graphs
and 356 ordered trees in the declared domains. Of these, 725 graphs and
354 trees were absent from training. The checker compared length, order
and 3,100 output bytes, assuming successful allocation.

With `--prove-equivalent all`, the same fits replayed 64/64 and 62/62
contract obligations. All four packages used zero assumptions in the
native contract ledger. Both all-input checks rejected the allocation
optimizations. The standard candidates matched the teacher's complete
canonical executable Core, 11,810 bytes for the graph and 15,996 for the
tree. The comparison includes calls, back edges and allocation operations.
It covers the same allocation outcomes. These checks run in the
learner and leave the native proof profile and its kernel unchanged.

With the [benchmark setup](learn.md#try-an-example), reproduce both
modes and the refusal tests. Each driver also runs
`learn --check-equivalence` on the generated package, checks native
examples and measures the selected implementation. Both modes passed
288 independent graph cases, seven fallback cases and 92 tree cases
including 524,288 output rows on a 64 KiB worker stack.

```sh
cargo test --release --locked --offline -p kamotsu --lib commands::learn::equivalence
cargo test --release --locked --offline -p kamotsu --test learn independent
for suite in learn-length-graph learn-length-tree; do
    python3 -B "examples/$suite/benchmark.py" --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$suite.json" || break
    python3 -B "examples/$suite/benchmark.py" --all-inputs --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$suite-all.json" || break
done
```

### Generated sequences and scalar equivalence

With `--output-length sequence`, the learner fits every returned row
from the graph or tree context, the previous output and its position.
The following results use the [sequence drivers](learn.md#run-the-native-benchmarks).
Contract counts refer to native source replay with zero assumptions.
The separate [equivalence checker](learn.md#prove-equivalence-to-a-teacher)
runs before timing and again on the published source package.

| Finite proof | Selected optimization | Contracts | Domain | Outside training | Output bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| [Graph countdown](../examples/learn-sequence-graph/README.md) | Fused message pooling | 84/84 | 348 | 343 | 1,764 |
| [Tree sequence](../examples/learn-sequence-tree/README.md) | Indexed generation | 107/107 | 356 | 354 | 5,140 |
| [Weighted handoff](../examples/learn-sequence-switch/README.md) | Fused message pooling | 85/85 | 306 | 305 | 5,076 |

For `--prove-equivalent all`, the standard graph and tree candidates
replayed 90/90 and 102/102 obligations. Their executable Core differed
from the teachers. The learner's `core-scalar-v1` checker established
two changed scalar regions per example using 120 and 696 decision
nodes respectively. The graph changes occur inside loops and the tree
changes inside a recursive helper. The optimized candidates change
the control flow, so those proofs remain finite.

[Core extraction](../crates/makoto-core/src/contract_model/scalar.rs)
binds the entire executable closure, including all calls, mutable
operations and region locations. The [symbolic checker](../crates/makoto-core/src/equivalence/scalar.rs)
compares live outputs and overflow conditions as Boolean functions of
all input bits. It may treat an identical prefix as shared inputs.
The conclusion assumes matching allocation outcomes and excludes
diagnostic locations and resource costs. This trusted Rust check
retains the existing native source proof for the contracts. No decision
diagram supplied by the learner or report can replace recomputation.

A proof can inspect 4,096 instructions across the changed regions,
65,536 nonterminal decision nodes, 262,144 cached Boolean operations
and 256 recursive levels per operation. Unsupported rewrites or exhausted
limits leave the claim open. The first open cases include loop fusion,
different traversal orders, allocation schedules, general recursive
invariants, and refinement to generated machine code.

With the [setup](learn.md#try-an-example), run the positive, negative
and replay tests and reproduce the measurements.

```sh
cargo test --release --locked --offline -p makoto-core
cargo test --release --locked --offline -p makoto-learn sequence
cargo test --release --locked --offline -p kamotsu --lib commands::learn::proof
cargo test --release --locked --offline -p kamotsu --test learn sequence
for suite in learn-sequence-graph learn-sequence-tree learn-sequence-switch; do
    python3 -B "examples/$suite/benchmark.py" --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$suite.json" || break
done
for suite in learn-sequence-graph learn-sequence-tree; do
    python3 -B "examples/$suite/benchmark.py" --all-inputs --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$suite-all.json" || break
done
```

### Machine-sized sequences and control-flow equivalence

The [stream decoder](learn.md#generate-longer-sequences) learns a
machine-sized count separately from the clipped byte values. Training
covers empty outputs and both sides of the old 255-row boundary. The
graph and tree examples learned all 1,859 rows each with zero error.
Both returned 131,073 rows on larger native inputs.

| Example | Finite inputs | Outside training | Bytes compared | Finite contracts | All-input contracts | Changed branches, teacher → preview | Decision nodes |
| --- | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| [Graph signal](../examples/learn-stream-graph/README.md) | 270 | 268 | 23,220 | 102/102 | 104/104 | 1 → 1 | 181 |
| [Tree exchange](../examples/learn-stream-tree/README.md) | 108 | 107 | 18,576 | 92/92 | 81/81 | 3 → 2 | 3,217 |

The all-input runs used `core-control-v1`. The [Core extractor](../crates/makoto-core/src/contract_model/control.rs)
preserves calls, loops and memory operations. It can flatten a terminal
return guard and identify pure scalar regions with internal branches.
The [learner checker](../crates/makoto-core/src/equivalence/control.rs)
compares path conditions, initialized live values, return values,
continuations and overflow sets as Boolean functions of the entry bits.
Coverage assumes matching allocation outcomes. Replay regenerates the
proof from the source. The native contract checker is unchanged.

All four packages replayed with zero assumptions. Changing the output
in the previously unseen equality arm of the tree teacher blocked
both proof modes. Altered branch counts and altered finite horizons
failed replay. Pure regions have a 32-level nesting limit and share
the scalar checker’s instruction and decision diagram limits. This
checker requires matching loops, effects and recursive traversal order.
The [loop checker](#learned-stopping-and-guarded-loop-equivalence)
below handles guarded copies of a step. Block emission and graph pooling fusion change
loops, so the faster variants above have a finite proof only.

The native drivers checked all 65,536 pairs of input bytes on each
restricted shape and the tree driver used a 64 KiB worker stack through
262,144 levels. At 131,073 rows the optimized graph and tree ran at
38.09× and 3.69× teacher speed on an Apple ARM64 host. The one-row
balanced tree measured 0.96×. These are medians of 16 paired timings
during concurrent builds. The all-input versions ran near teacher speed.
The seven original acceptance fixtures replayed 317/317 obligations.

The [weighted clock](../examples/learn-stream-count/README.md) learned
a length from the raw tree payloads with no step parameter. Its optimized
preview replayed 60/60 obligations. The finite proof compared 4,434
output bytes on 14 chains. The explicit stack requires immutable
partial sums in the helper. A native run on 262,144 nodes checked
524,289 positions for both implementations on a 64 KiB stack.

Use the [setup](learn.md#try-an-example) and run

```sh
cargo test --release --locked --offline -p makoto-learn sequence
cargo test --release --locked --offline -p kamotsu --lib commands::learn
cargo test --release --locked --offline -p kamotsu --test learn -- stream:: counts::
cargo run --release --locked --offline -p makoto-learn --example stream -- --jsonl
python3 -B examples/learn-stream-count/benchmark.py --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/clock.json"
for suite in learn-stream-graph learn-stream-tree; do
    python3 -B "examples/$suite/benchmark.py" --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$suite.json" || break
    python3 -B "examples/$suite/benchmark.py" --all-inputs --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$suite-all.json" || break
done
```

### Learned stopping and guarded loop equivalence

The [stopping decoder](learn.md#learn-when-to-stop) compares a current
output channel to a byte threshold, another channel or an encoder value
before each emission. The graph learned `a <= 3`. The tree learned
`a <= b`. Both matched all 20 training inputs, including six empty
sequences each. The finite domains were disjoint from training.

| Example | Unseen inputs | Rows compared | Bytes compared | Finite contracts | All-input contracts | Teacher loop rewrite |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [Graph threshold](../examples/learn-stop-graph/README.md) | 1,044 | 19,361 | 19,361 | 103/103 | 100/100 | One extra guarded copy of a 13-statement step |
| [Tree crossing](../examples/learn-stop-tree/README.md) | 1,584 | 10,517 | 21,034 | 109/109 | 93/93 | One guarded first copy of an 18-statement step |

The [loop checker](../crates/makoto-core/src/contract_model/loops.rs)
folds exact guarded copies in the checked call graphs and compares
the remaining programs using the [control checker](../crates/makoto-core/src/equivalence/control.rs).
The guard must be repeatable without visible effects. Each step must
agree on shared slots, private slot types, checks, effects, moves and
returns. Rechecking a false guard therefore leaves the state unchanged.
This proves the result for any trip count with the same allocation
outcomes. The `core-loop-v1` record includes each function and loop
ordinal, the step and head sizes and the number of copies on both sides.
Replay reconstructs these fields. This is a separate executable Core
equivalence check. It leaves the native contract kernel unchanged.

The [proof tests](../crates/kamotsu/src/commands/learn/proof/tests.rs)
cover multiple copies, early exits, changed guards, arithmetic faults,
shared state, order of effects and an allocating guard. An
[altered second iteration](../crates/kamotsu/tests/learn/stop.rs)
behaves differently only at a budget of 511. Both the all-input
check and a finite domain containing that budget rejected it.
Proof replay rejected altered rewrite counts. Nested loops and jumps
inside a copied step remain open. The next section covers independent
loop fusion and conditional changes to reservation schedules. The step limit bounds generation on unseen inputs. The
learner cannot infer natural termination from capped prefixes alone.

Both native drivers checked all 65,536 byte pairs on their restricted
shapes. The tree reached depth 262,144 on a 64 KiB stack. Across eight
workloads per example on Apple ARM64, the median of the 16-pair
speedups was 3.83× for the graph and 1.05× for the tree under finite
proofs. The all-input implementations measured 1.02× and 1.01×.
These timings include allocation and output handling during concurrent
builds. The faster count-based implementations reserve once, so they
were excluded from all-input selection. The seven acceptance fixtures
replayed 317/317 native obligations. The separately exported Norito
pin replayed 2,804/2,804 native goals in coverage mode.

Both position-only candidates now skip unused hidden states while
retaining graph validation and the raw count. The
[weighted clock](../examples/learn-stream-count/README.md) benchmark
checked that only the teacher and raw count need explicit stacks.
On the 262,144-node chain the selected preview took 496 µs, compared
with 949 µs in a previous run that selected the two-traversal variant.
The two measurements came from separate runs. The new paired speedup
against the teacher was 1.11× on that chain and 0.96× at depth 8,192.

Use the [setup](learn.md#try-an-example) and run

```sh
cargo test --release --locked --offline -p makoto-learn sequence::stop
cargo test --release --locked --offline -p makoto-core
cargo test --release --locked --offline -p kamotsu --lib commands::learn::proof
cargo test --release --locked --offline -p kamotsu --test learn -- stop:: counts::
cargo run --release --locked --offline -p makoto-learn --example stop -- --jsonl
python3 -B examples/learn-stream-count/benchmark.py --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/clock.json"
for suite in learn-stop-graph learn-stop-tree; do
    python3 -B "examples/$suite/benchmark.py" --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$suite.json" || break
    python3 -B "examples/$suite/benchmark.py" --all-inputs --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$suite-all.json" || break
done
```

### Boolean stopping, loop fusion and reservation schedules

The [sequence learner](learn.md#learn-or-supply-a-stopping-predicate)
fits a bounded Boolean tree over the proposed row, context and low byte
of the position. The graph learned `a == 7 || a == 3`. The tree learned
`b >= 9 || a <= 2`. With `--stop-predicate`, an existing pure Makoto
function receives the full position. The custom graph stops at 258 for
a repeated byte of 1, even though the row, context and low position byte
are identical at step 2. The tree variant passes both row and context
channels. The same function runs during fitting and native inference.

Every run matched every training row and length. The four example
domains exclude the training inputs. Together they cover 4,677 cases
and 24,282 bytes. The supplied tree predicate reuses the tree domain.
The contract columns count checks on the selected package, including
the original teacher. Every contract ledger had zero assumptions.

| Example | Training inputs | Unseen inputs | Bytes compared | Finite contracts | Strict contracts | Successful reservation contracts |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Graph markers](../examples/learn-predicate-graph/README.md) | 24 | 1,620 | 4,043 | 118/118 | Refused | 99/99 |
| [Tree thresholds](../examples/learn-predicate-tree/README.md) | 26 | 1,584 | 1,554 | 106/106 | Refused | 91/91 |
| [Supplied graph predicate](../examples/learn-custom-stop/README.md) | 16 | 204 | 16,835 | 87/87 | 94/94 | — |
| [Supplied tree predicate](../examples/learn-predicate-tree/README.md#supply-the-stopping-condition) | 26 | 1,584 | 1,554 | 91/91 | — | 91/91 |
| [Fused graph reductions](../examples/learn-fusion/README.md) | 28 | 1,269 | 1,850 | 124/124 | 120/120 | 121/121 |

The [fusion check](../crates/makoto-core/src/contract_model/fusion.rs)
recognizes adjacent top-level reductions with the same immutable extent.
It checks private counters, independent scalar accumulators, ranges and
possible bounds faults before comparing the residual control graphs.
The `core-fusion-v1` proof for the two-channel graph covers the two
teacher passes and a single generated loop on all well-typed inputs
with matching allocation outcomes. Both fixed arrays have 4,096 entries.
The checker rejects dependencies, escaped counters, different input
buffers, helper calls in a reduction and possible arithmetic faults.

The [success-only reservation check](../crates/makoto-core/src/contract_model/reservations.rs)
requires the explicit `all-success` domain. It removes eligible reservation
calls and private failure guards from the comparison after the source
proofs establish space at every push and extension. Both schedules must
succeed. The result covers return values, excluding spare capacity and
allocation failure behavior. The graph and tree marker examples use
`core-reserve-v1`. Adding an initial reserve to the two-loop teacher
combines this check with fusion. Replay recomputes both counts.
[Negative tests](../crates/kamotsu/tests/learn/predicate.rs) include
insufficient space, a changed branch outside training, altered proof
metadata and an injected second allocation failure that distinguishes
the two schedules. The strict domain refuses the changed schedules.

The native drivers compared independent formulas on all 65,536 sender
pairs, tree leaves or single-node self-loops for each applicable shape.
The custom graph also covered 768 stopping boundaries. Tree runs reached
262,144 levels on a 64 KiB stack. On Apple ARM64, the median of eight
workload speedups was 7.37× for finite graph markers, 1.04× for finite
tree thresholds and 2.23× for the finite custom graph. The fused graph
measured 1.11× with strict checking, 1.18× with changed reservations and
6.32× with a finite proof. The two conditional marker runs measured
0.98× and 0.94×. The supplied tree predicate measured 0.94× in both
modes. Each workload used 16 randomized pairs and included vector
allocation, copying and freeing. Compilations shared the machine.
The graph countdown now copies saturated zeros in blocks of 64.
The one-vertex workload with a budget of 131,073 fell from 61.9 µs to
5.3 µs in separate runs. The Rust benchmark exercises six training
tasks and thirteen pairs of inference paths.

The seven acceptance fixtures replayed 317/317 goals. The pinned
Norito tree replayed 2,804/2,804 goals in coverage mode. No changes
were made to the native proof kernel. The next milestone covers nested fusion and redundant requests.
Dependent passes, changes to the order of pushes and a proof of the
indexed decoder against a recurrent loop remain open.
The bounded learner can miss larger Boolean functions. A supplied
predicate need not eventually fire, so the hard step limit still applies.

Use the [setup](learn.md#try-an-example), then run

```sh
cargo test --release --locked --offline -p makoto-learn
cargo test --release --locked --offline -p makoto-core
cargo test --release --locked --offline -p makoto-interp --lib
cargo test --release --locked --offline -p kamotsu --lib commands::learn
cargo test --release --locked --offline -p kamotsu --test learn -- predicate:: custom_stop:: fusion::
cargo run --release --locked --offline -p makoto-learn --example predicate -- --jsonl
for suite in learn-predicate-graph learn-predicate-tree learn-fusion learn-custom-stop; do
    python3 -B "examples/$suite/benchmark.py" --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$suite.json" || break
done
for suite in learn-predicate-graph learn-predicate-tree learn-fusion; do
    python3 -B "examples/$suite/benchmark.py" --all-success --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$suite-success.json" || break
done
python3 -B examples/learn-fusion/benchmark.py --finite --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/fusion-finite.json"
python3 -B examples/learn-custom-stop/benchmark.py --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/custom-all.json"
python3 -B examples/learn-predicate-tree/benchmark.py --stop-predicate --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree-function.json"
python3 -B examples/learn-predicate-tree/benchmark.py --stop-predicate --all-success \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" --report "$out/tree-function-success.json"
```

### Learned stopping functions, nested fusion and allocation failures

[Full-position learning](learn.md#learn-a-stopping-function) fits
decisions on the proposed row, context and `usize` position. A compact
rule can fall back to the sorted set of terminal keys for any consistent
finite decision set within the sample budget. Previously unseen keys
in this representation continue until another key or the hard limit.
The graph learned a deadline of `context[0] + 257`. The tree also
learned `context[1] + 300` and uses the earlier deadline. Both stop
immediately on zero supply. The third graph uses a table of 16 states
to learn a modular arithmetic test from all 256 pooled bytes.

All three examples matched every training byte and length. The ordinary
finite domains together covered 700 held-out inputs and 61,587 returned
bytes. The selected packages had no contract assumptions. The two
strict runs selected incremental decoders with `core-identity-v1`.

| Example | Training inputs | Unseen inputs | Bytes | Finite goals | Strict goals | Median finite speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Graph deadline](../examples/learn-function-graph/README.md) | 16 | 204 | 16,835 | 105/105 | 96/96 | 11.70× |
| [Tree deadlines](../examples/learn-function-tree/README.md) | 22 | 144 | 35,878 | 111/111 | 94/94 | 1.09× |
| [Terminal table](../examples/learn-function-table/README.md) | 256 | 352 | 8,874 | 110/110 | — | 8.97× |

The [nested reductions](../examples/learn-nested-fusion/README.md)
illustrate `learn --compare` on two existing functions.
`core-nested-fusion-v1` verifies independent inner loops under a
shared outer loop and separate complete rectangular nests. Each
dimension has a private counter, a shared immutable extent across
passes and matching bounds checks. The proof preserves the order
of each reduction, even with an empty axis. The
[mutation tests](../crates/kamotsu/src/commands/learn/proof/tests.rs)
change each axis, introduce dependencies and vary fault conditions.

`core-allocation-v1` removes a guarded reserve only when zero slots
are requested or an earlier successful call guarantees enough spare
capacity on that vector. A push spends one slot. The
[negative cases](../crates/kamotsu/src/commands/learn/proof/schedules.rs)
include exhausted space, a second vector, a retry and changed failure
results. Both nested variants combine fusion with the removal of two
redundant requests on one side and one on the other. The original
packages replayed 62/62 and 68/68 contract goals. The variants with an
extra request replayed 63/63 and 69/69. A reserve-only comparison with
identical loop bodies replayed 59/59. Instrumented native code checked
the success and failure results on 65,536 single-byte pairs per variant.

For finite domains, `"allocation": "all"` selects
`exhaustive-allocations-v1`. The [interpreter driver](../crates/kamotsu/src/commands/learn/equivalence/failures.rs)
tries each possible next failure in either execution, including
failures after a retry. It compares return tags and contents, excluding
capacity and final allocator state. The [retry](../examples/learn-allocations/README.md)
replayed 22/22 source obligations. Its 88 inputs gave 264 reachable
paths with 88 double failures. Changing a double failure to an empty
success gives the counterexample `[0, 1]`. The graph and tree examples
rejected a single bulk reservation before native timing. Incremental
candidates passed on 56 paths over 24 graphs with budgets and 132 paths
over 36 trees with budgets. The ordinary finite and `all-success`
policies retain their previous meaning.

On Apple ARM64, the native suites ran 147 workloads with 16 randomized
pairs each, including vector allocation, consumption and release.
The table decoder now looks up the earliest terminal position once
when the row is fixed. A one-node workload at 65,537 steps took 26.78 µs
before and 3.21 µs after in separate runs. The supplied graph and tree
guards measured 12.53× and 1.02× with bounded scanning. The two strict
deadline models were close to parity. Fusing the inner loops measured
1.02× and fusing both axes measured 1.09×. The retry measured 1.00×.
Compilations shared the machine. Some tree and fusion workloads
remained slower than the teacher. Native tree checks reached 262,144
levels on a 64 KiB stack. The Rust benchmark covers four fits and eight
pairs of streaming and bulk predictions.

The seven acceptance fixtures replayed 317/317 goals. Pinned Norito
replayed 2,804/2,804 in coverage mode. A disposable graph executable
using the generated code replayed 106/106 goals during independent
verification. With an allocation-only local policy and no human review,
the locked rebuild reproduced the executable and certificate bytes.
The native proof kernel was unchanged. None of these checks proves
arbitrary extrapolation, fusion with loop-carried feedback, or equivalence
under unrelated allocator streams. The strict checker can still reject
equivalent loops with changed push counts or indexed materialization.

Use the [tool setup](learn.md#try-an-example), then run

```sh
cargo test --release --locked --offline -p makoto-learn
cargo test --release --locked --offline -p makoto-core
cargo test --release --locked --offline -p makoto-interp --lib
cargo test --release --locked --offline -p kamotsu --lib commands::learn
cargo test --release --locked --offline -p kamotsu --test learn
cargo run --release --locked --offline -p makoto-learn --example function -- --jsonl
for suite in function-graph function-tree function-table nested-fusion allocations custom-stop; do
    python3 -B "examples/learn-$suite/benchmark.py" --kamotsu "$tools/kamotsu" \
        --makotoc "$tools/makotoc" --report "$out/$suite.json" || break
done
for suite in function-graph function-tree; do
    for flag in all-inputs failures; do
        python3 -B "examples/learn-$suite/benchmark.py" "--$flag" \
            --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
            --report "$out/$suite-$flag.json" || break
    done
done
python3 -B examples/learn-predicate-tree/benchmark.py --stop-predicate \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" --report "$out/supplied-tree.json"
for mode in failures perfect reserve-only; do
    python3 -B examples/learn-nested-fusion/benchmark.py "--$mode" \
        --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" --report "$out/$mode.json"
done
python3 -B examples/learn-nested-fusion/benchmark.py --perfect --failures \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" --report "$out/perfect-failures.json"
```

### Mutable argument equivalence

[`learn --compare`](learn.md#prove-a-mutable-transition-with-opaque-helpers)
checks the result and complete final values of all mutable arguments under
`--prove-equivalent all`. These checks run after ordinary source checks
and leave the native goal translator and arithmetic kernel unchanged.
Run the [unit tests](../crates/kamotsu/src/commands/learn/proof/tests.rs)
and [publication and replay controls](../crates/kamotsu/tests/learn/semantic_state.rs)
from Makoto.

```sh
cargo test --release --locked --offline -p kamotsu --lib commands::learn::proof::tests::state_
cargo test --release --locked --offline -p kamotsu --test learn semantic_state
```

To reproduce the comparison with the sibling Meowface checkout, use
the same release executable throughout. The temporary library follows
the module layout in Meowface's `research/learn_pounce/Makefile`.

```sh
cargo build --release --locked --offline -p kamotsu
tool="$PWD/target/release/kamotsu"
tmp=$(mktemp -d)
mkdir -p "$tmp/lib/src"
cp ../meowface/research/learn_pounce/Kamotsu.toml "$tmp/lib/"
cp ../meowface/{calico,kittens}{,.spec}.mkt "$tmp/lib/src/"
"$tool" --package "$tmp/lib" learn --compare --semantic \
    --item kittens::pounce --as kittens::learned_pounce \
    --prove-equivalent all --out "$tmp/proved"
"$tool" --package "$tmp/proved" learn --check-equivalence
```

The [semantic proof](../crates/makoto-core/src/equivalence/semantic.rs)
(`core-state-semantic-v1`) replayed after all 397 source obligations
and 29 tests and examples passed, with zero assumptions. It quantified
over 5,444 input coordinates and checked seven return paths with 910
decision nodes. Those paths cover sleep, both outcomes of a move and
both outcomes of a catch for each cache state. Six matched calls across
these paths used four opaque helpers. No Calico definition was unfolded
in the relational argument.

Changing the threshold to `> LAST_WHISKER` and exchanging the operands
of the increment and coat XOR also passed replay (941 nodes). Separate
edits changed the last kibble byte on the sleeping path, the paw in
`Caught` or the leap passed to `sniff`. Each passed the package checks
and all 29 tests and examples. Each failed equivalence before publication.
Removing the mutable parameter from the report failed replay. Entry loops,
symbolic array indices and changes to the sequence of opaque calls
remain outside this method.

Without `--semantic`, the [structural proof](../crates/makoto-core/src/contract_model/state.rs)
(`core-state-v1`) still reproduces the original report. Normalizing two
inverted terminal guards leaves 110,652 identical canonical bytes across
13 functions. When this structural proof cannot establish equivalence,
the checker tries the semantic method.

#### Lean replay on a large mutable record

With the library and tool above and the pinned Lean 4.30.0 installation,
generate a second proof and require the same mode during replay.

```sh
"$tool" --package "$tmp/lib" learn --compare --equivalence lean-full-state \
    --item kittens::pounce --as kittens::learned_pounce \
    --prove-equivalent all --out "$tmp/lean"
"$tool" --package "$tmp/lean" learn --check-equivalence --equivalence lean-full-state
cargo test --release --locked --offline -p kamotsu --test lean_full_state -- --include-ignored
```

The comparison and replay checked all 397 obligations with zero assumptions
and retained all 5,444 input coordinates and seven return paths. Lean and
`leanchecker` checked `MakotoProof.equivalent` with dependencies `propext` and
`Quot.sound`. Both the original and revised `learned_pounce` passed. The
4,096-byte private field previously exhausted the elaborator's recursion
limit as a nested product. The [vector encoding](learn.md#check-a-full-state-comparison-in-lean)
keeps the full field in the input, output and opaque helper signatures.
The [regressions](../crates/kamotsu/tests/lean_full_state.rs) also exercise
a changed final byte and an explicit 4,097-byte literal. This theorem
covers Core execution. Native code generation remains outside its scope.

#### Lean proofs for native selection

With Clang installed, the `lean_full_state` command above also exercises
[mutable synthesis](learn.md#synthesize-a-mutable-transition) and
[tuning](learn.md#tune-a-proved-mutable-transition). The fixture includes
a write absent from the timing rows. Synthesis must reject a body that
omits the write before timing it. Each accepted body needs its own
`core-lean-full-state-v1` report. Tuning must preserve the ordinary
comparison's `learn.json` byte for byte. Replay both outputs with
`learn --check-equivalence --equivalence lean-full-state`. The native
timings remain separate from the proof.

With the sibling Meowface checkout, run `make -f research/learn_pounce/native/Makefile stock-candidate`
and `make -f research/learn_pounce/native/Makefile native-settings RETUNE=1`
separately from its root. The recorded `native-latency-v2` run for
`kittens::learned_pounce` admitted 166 of 170 proposals on 64 training
states. All 166 had distinct Lean theorem source digests. The four compiler
rejections had no measurements. The selected package replayed with 408
obligations and zero assumptions. Tuning on 32 states preserved its proof.
See `research/learn_pounce/native/results/lean-full-state/` for the evidence.

### Stopping rules on unseen states and dependent loop fusion

`--output-length generalize` searches for a symbolic stop rule without
a terminal table. The [learner](../crates/makoto-learn/src/sequence/function/learn/expressions.rs)
can infer a nonnegative affine deadline and a residue class on a byte.
It fits coefficients from terminal observations with checked integer
arithmetic. It then checks every continuation and stop, including
capped trajectories. The Rust predictor and Makoto emitter share a
check for which operands stay fixed during generation. An unrelated
counter can advance without forcing a new test on every row.

The [graph](../examples/learn-generalize-graph/README.md) and
[tree](../examples/learn-generalize-tree/README.md) drivers train on
even context bytes and check separate finite domains. No individual
context byte in either finite domain occurs in that model's training
data. Native oracles separately cover all 256 graph totals and all
65,536 pairs of tree totals at selected budgets. Of those, 230 graph
totals and 65,504 tree pairs appear in neither training nor the finite
proof fixtures. The tree driver also checks 1,530 partial saturations
and a depth of 262,144 on a 64 KiB stack. Changing the teacher at an
unseen total blocks publication. The [table fixture](../examples/learn-function-table/README.md)
must still fail in symbolic-only mode.

The [dependent fusion example](../examples/learn-dependent-fusion/README.md)
compares a writer of `tmp[i]` followed by a scalar reduction that reads
`tmp[i]` against a single loop. The [checker](../crates/makoto-core/src/contract_model/fusion.rs)
requires private storage, matching iteration spaces and compatible bounds
faults, with no feedback into the producer. It can apply inside a common
outer loop. `core-dependent-fusion-v1` records the dependency at each
site. Replay recomputes it, including when a guaranteed reserve is
removed. Tests reject altered evidence, shifted or escaping accesses,
feedback and separate outer traversals that overwrite one scratch row.

| Checked program | Equivalence scope | Source goals | Median speedup |
| --- | --- | ---: | ---: |
| Graph with bulk output | 352 unseen inputs, 46,632 bytes | 121/121 | 11.55× |
| Tree with bulk output | 144 unseen inputs, 89,468 bytes | 115/115 | 2.36× |
| Graph with identical Core | All inputs | 112/112 | 1.02× |
| Tree with identical Core | All inputs | 98/98 | 1.00× |
| Tree traversals with identical decoders | 144 unseen inputs | 132/132 | 0.98× |
| Flat producer and consumer | All inputs | 62/62 | 5.09× |
| Producer and consumer under a common outer loop | All inputs | 70/70 | 2.89× |

The native checks used separate release binaries from a frozen source
tree on a shared macOS ARM64 host. Each workload timed 16 randomized
pairs with balanced order. The table reports the median across workload
medians of reference time divided by candidate time. The all-input
sequence proofs excluded the bulk versions before native timing.
With identical decoders, subtree skipping measured 0.93× on sparse
trees, 81.02× on a dense tree workload and 976.15× on chains where the
third node alone saturates both channels. The latter two cases skip
most of the input. Small timing differences can be noise.

Each fusion variant also checked 65,536 byte pairs per allocation
schedule. With an extra redundant reservation on the split side,
the flat and nested checks replayed 63/63 and 71/71 source goals.
The successful allocation workloads measured 3.66× and 2.62×.
Forced failures measured 1.00× and 32.19× respectively. The compiler
can eliminate unused work on a failure path. The
[Rust benchmark](../crates/makoto-learn/examples/generalize.rs) covers
four fits and eleven streaming versus bulk comparisons, including
a rule that ignores an evolving second output channel.

The seven acceptance fixtures replayed 317/317 goals. Pinned Norito
replayed 2,804/2,804 in coverage mode. Obligation IDs and goal digests
matched the preceding reports. A disposable graph executable under
an allocation-only local policy passed independent verification of
122/122 goals without human review. A locked rebuild reproduced its
executable and Ofuda bytes. The proof kernel and profile are unchanged.

Open cases include inferring a rule outside the symbolic search,
proving a short-circuiting fold equivalent to a complete traversal
on arbitrary trees, and fusing offset or loop-carried dependencies.
A fitted rule can still overfit unseen states.

Use the [tool setup](learn.md#try-an-example), then run

```sh
cargo test --release --locked --offline -p makoto-learn
cargo test --release --locked --offline -p makoto-core
cargo test --release --locked --offline -p makoto-interp --lib
cargo test --release --locked --offline -p kamotsu --lib commands::learn
cargo test --release --locked --offline -p kamotsu --test learn
cargo run --release --locked --offline -p makoto-learn --example generalize -- --jsonl
run_learn_benchmark() {
    driver="examples/learn-$1/benchmark.py"
    report="$out/$2.json"
    shift 2
    python3 -B "$driver" --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
        --report "$report" "$@"
}
for model in graph tree; do
    run_learn_benchmark "generalize-$model" "$model"
    run_learn_benchmark "generalize-$model" "$model-all" --all-inputs
    run_learn_benchmark "function-$model" "prior-$model"
done
run_learn_benchmark generalize-tree fold --isolate-fold
run_learn_benchmark function-table prior-table
run_learn_benchmark dependent-fusion dependent
run_learn_benchmark dependent-fusion flat --flat
run_learn_benchmark dependent-fusion dependent-fail --failures
run_learn_benchmark dependent-fusion flat-fail --flat --failures
```

### All-input graph and tree models and loop-carried dependencies

The new libraries, proofs, examples and release benchmarks use Makoto
source and the existing `makoto-linear/4` profile. There is no change to
goal translation, proof rules or the automatic optimizer.

| Source package | Replayed source goals | Native tests and examples | Verified benchmark goals | Timing pairs |
| --- | ---: | ---: | ---: | ---: |
| [Graph and boxed forest](../examples/learn-verified-fusion/README.md) | 198/198 | 28/28 | 302/302 | 192 |
| [Boxed-tree pruning](../examples/learn-verified-boxed/README.md) | 79/79 | 16/16 | 115/115 | 64 |
| [Pooled runs](../examples/learn-verified/README.md) | 593/593 | 93/93 | 662/662 | 64 |
| [Owned rows](../examples/learn-verified/owned/README.md) | Same library | Same library | 736/736 | 144 |
| [Recursive traversal](../examples/learn-verified/traversal/README.md) | 682/682 | 107/107 | 735/735 | 64 |
| [Predecessor carry](../examples/learn-carried-fusion/README.md) | 270/270 | 25/25 | 354/354 | 160 |
| [Prefix carry](../examples/learn-prefix-fusion/README.md) | 232/232 | 22/22 | 323/323 | 192 |

The traversal includes all 593 pooled goals with identical IDs and goal
digests, and adds 89 goals and 14 examples. Counting the dependency
once gives 1,461 source obligations and 198 tests and examples. Each
local benchmark release passed independent verification with no search
or cache. The locked rebuild reproduced both the executable and Ofuda.
These are unreviewed local releases. The seven acceptance fixtures
replayed 317/317 goals and the pinned Norito library replayed 2,804/2,804
in coverage mode. All IDs and goal digests matched the prior reports.

For graph and forest inference `core-fusion-v1` compares different
executable Core digests and replays a single two-accumulator fusion per
model. The models share their allocation and failure branches. The
separate native traversal contract proves the full recursive carry
agrees with the stack-safe scan for every preorder encoding and budget.
The full and optimized graph runs agree even when a malformed endpoint
follows saturation. The boxed-tree visit proves both projections agree at every
recursive return. Its skip rule permits any contribution from the
unvisited child once both channels have saturated. These are joint
execution postconditions. The two carry proofs cover every mutable cell,
including unchanged buffers on a length mismatch.

Disposable mutations left source obligations open for a wrong cell at
index 17, loss of the predecessor, filling at 254, treating a zero root
as active, dropping a child's demand, stopping after one saturated
channel in either tree representation, accepting invalid edges, swapping packed bytes and changing
the stop coefficient. Both whole-model comparisons rejected a changed
activity threshold. Both replays rejected a false accumulator count.

Use the existing tools on the path. Run these commands from the
repository root. Each package link above includes its release and
benchmark commands.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off
for name in verified verified/traversal verified-fusion verified-boxed carried-fusion prefix-fusion; do
    pkg="examples/learn-$name"
    kamotsu --package "$pkg" check
    kamotsu --package "$pkg" proof-coverage --report "$out/${name##*/}.json"
    kamotsu --package "$pkg" test --native
done
for kind in graph tree; do
    kamotsu --package examples/learn-verified-fusion learn --compare \
        --item "model::${kind}_full" --as "model::${kind}_fast" \
        --prove-equivalent all --out "$out/$kind"
    kamotsu --package "$out/$kind" learn --check-equivalence
done
```

The 880 measured pairs cover 55 workloads, with eight pairs per order
on a shared ARM64 host. The median ratio of full time to optimized time
was 1.25× and 2.17× for sparse and dense graph runs. For 1,023-node
balanced trees it was 3.85× sparse and 60.68× dense. These ratios
measure the run before writing its output. The scalar predecessor
carry lost to the separate loops on longer inputs. Reading the prior
input directly gave 2.00× at 32,768 cells. The saturated prefix scan
gave 30.17× at 4,096 dense cells. Fusing only the whole-model readout
gave mixed results, ranging from 0.88× to 1.14×. On boxed trees with only one saturated channel at the
root, the pruning checks cost more than they saved (0.49×). With a
root of [200,200] the right subtree could be skipped (1.29×).
Timings can vary
substantially with host load and clock resolution.

Open cases include automatic discovery of carry invariants, proving
equivalence of separately compiled boxed visitors without a joint execution, a
per-element value proof for the nested array writer, and comparing
incremental growth to a single reservation when failures can differ.
The [learning guide](learn.md#verify-optimized-models-in-makoto)
describes the distinct proof scopes.

### Native loop invariant discovery and separate boxed visitors

All new implementations, invariant proposals, tests, and benchmark
drivers are Makoto 0.2 packages. They use the existing embedded
`makoto-linear/4` checker. The compiler, proof profile, trusted rules
and `kamotsu learn` command are unchanged.

| Package | Replayed goals | Native tests and examples | Independently verified release goals |
| --- | ---: | ---: | ---: |
| [Affine discovery](../examples/learn-invariants/README.md) | 230/230 | 22/22 | 271 benchmark |
| [Source discovery](../examples/learn-loop-infer/README.md) | 468/468 | 39/39 | 478 CLI and 483 benchmark |
| [Generated loops](../examples/learn-loop-infer/fixtures/src/faster.spec.mkt) | 374/374 | 44/44 | 474 benchmark |
| [Recursive visitors](../examples/learn-visitors/README.md) | 68/68 | 16/16 | 100 benchmark |
| [Four-level pruning](../examples/learn-branch-visitors/README.md) | 90/90 | 10/10 | 117 benchmark |
| [Graph readout](../examples/learn-graph-prune/README.md) | 274/274 | 16/16 | 599 benchmark with previous model |

The discovery package includes all 230 affine goal IDs and 22 cases.
Counting the dependency once gives 1,274 source goals and 125 cases.
The seven unreviewed releases passed independent verification with
no cache or search and reproduced their executables and Ofuda files
on locked rebuild. Qualification used one frozen toolchain with Lean
hidden. The source analyzer reproduced all four annotated files byte
for byte from their unannotated inputs.

The source analyzer can infer affine feedback from two initial
transitions. It checks induction separately from fitting. For two
slice recurrence shapes it binds identifiers to data dependencies
and proposes completed-prefix and carry equalities. Every generated
fact is checked against the actual loop and a separate specification.
The analyzer's own source proof covers its bounds and contracts.
Acceptance of a proposal depends on replay for the output package.

The all-budget comparison proves two independently recursive boxed
visitors equivalent with `core-control-v1`. It checked two reachable
functions, 14 regions and 712 decision nodes, with distinct executable
digests. The separate four-level model proves equality when child
selection differs. The graph optimization proves occupancy, intensity,
validity and output length against its specification.

The rejection checks covered a changed visitor outside the examples,
an edited decision count, single-channel pruning, stopping at saturated
intensity alone, missing trace replay or induction, a false or missing
carry invariant, the wrong suffix fill and a changed prefix factor.
The file driver refused a noninductive recurrence, truncated input,
an oversized file and a missing path with empty standard output.

Use the [source generation instructions](../examples/learn-loop-infer/README.md)
and the individual package benchmark commands above. For library
checks and a fresh proof, put the same tools on the path and run

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off
for name in invariants loop-infer loop-infer/fixtures visitors branch-visitors graph-prune; do
    pkg="examples/learn-$name"
    kamotsu --package "$pkg" check
    kamotsu --package "$pkg" proof-coverage --report "$out/${name##*/}.json"
    kamotsu --package "$pkg" test --native
done
kamotsu --package examples/learn-visitors learn --compare \
    --item walk::teacher --as walk::packed --prove-equivalent all --out "$out/proved"
kamotsu --package "$out/proved" learn --check-equivalence
```

Two runs covered 1,024 timed pairs across 32 workloads and 128
additional source classification batches. The host was under heavy
load. Median paired speedups across both runs were 2.19× for the
four-level visitor skipping the right subtree and 1.83× for the
4,096-edge graph. Dense and sparse inputs behaved differently.
At length 17 the unoptimized sparse scan won (0.77× for the new
path). The recursive byte-packing rewrite alone yielded mixed results.

Open work includes discovering invariants for nonlinear or mutually
dependent carries, separately proving differently pruned boxed visits
at arbitrary depth, and proving equality of whole owned graph outputs
against the previous executable when the aggregation algorithm changes.

### Quadratic invariants and arbitrary-depth pruning

The Makoto 0.2 packages below use the existing `makoto-linear/4` profile.
All programs, tests, examples and timing drivers are Makoto source.
No change to the trusted proof rules or the automatic Core comparison
was required.

| Package | Replayed goals | Native tests and examples | Release goals verified independently |
| --- | ---: | ---: | ---: |
| [Quadratic fitting](../examples/learn-quadratic/README.md) | 292/292 | 20/20 | 343 |
| [Source discovery](../examples/learn-loop-infer/README.md) | 803/803 | 67/67 | 813 CLI and 818 benchmark |
| [Quadratic loops and direct evaluation](../examples/learn-loop-infer/polynomial/src/direct.mkt) | 372/372 | 40/40 | 431 |
| [Generated loops and short scan](../examples/learn-loop-infer/fixtures/src/faster.mkt) | 483/483 | 48/48 | 602 |
| [Boxed visitors and selector](../examples/learn-boxed-induction/README.md) | 166/166 | 21/21 | 211 |
| [Indexed visitors](../examples/learn-inductive-visitors/README.md) | 93/93 | 17/17 | 153 |

The quadratic library occurs in the first three reports. Counting its
292 obligation IDs and 20 cases once gives 1,625 source obligation IDs
and 173 tests and examples. The source analyzer includes the affine
dependency. Each of the seven unreviewed S0 releases passed independent
verification with no evidence cache and reproduced the artifact and
Ofuda bytes on a locked rebuild. The source analyzer reproduced all
six annotated examples byte for byte. These are local checks with the
prebuilt native toolchain and Lean outside the tool path.

The boxed model uses an induction on depth for both optional links.
The reference visits both children. Left-first and right-first
visitors independently prove the same two byte totals even when they
skip different subtrees. A separate induction bounds every unseen
contribution, allowing the child order to change. The selector only
examines the right child at the root before choosing a schedule.
The indexed model also handles repeated links and finite unfoldings
of cycles. Both claims concern return values, subject to available
execution resources. Native recursion still consumes stack.

The fitter discovers a squared counter term and a product of the
counter and input by solving for first differences. Exact replay
checks every observed endpoint. Independently checked initialization
and preservation establish the resulting invariant on unseen inputs.
The emitted growth and decay loops prove the same doubled polynomial
as their constant-time alternatives. The short prefix model stores
clipped outputs but accumulates the full sum for up to 32 bytes.

Negative controls in disposable copies failed with `K0201` after
changing either saturation guard to allow one closed channel, mixing
the two channels in the reversed visitor, perturbing the mixed term
of the emitted invariant, dropping transition replay or the coefficient
check, or adding one to the loop transition. The CLI rejected non-unit
feedback in the quadratic family without emitting a proposal.

Reproduce with Makoto 0.2 tools on the path. The package guides above
include the release drivers. For the CLI and both generated packages,
use [the six source comparisons](../examples/learn-loop-infer/README.md#try-it).

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in invariants quadratic higher loop-infer loop-infer/fixtures loop-infer/polynomial \
            boxed-induction inductive-visitors; do
    dest="$out/learn-$part"
    mkdir -p "$dest"
    cp -R "examples/learn-$part/Kamotsu.toml" "examples/learn-$part/src" "$dest/"
done
for part in quadratic loop-infer loop-infer/fixtures loop-infer/polynomial \
            boxed-induction inductive-visitors; do
    pkg="$out/learn-$part"
    kamotsu --package "$pkg" check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/coverage.json"
    kamotsu --package "$pkg" test --native
done
```

The native runs checked 1,120 timing pairs with matching checksums.
Each tree workload used 16 alternating pairs. Scalar and array
workloads used three runs of 16 pairs. The table reports the median
of the individual baseline-to-candidate time ratios. Values above
one favor the candidate. Host contention was high and the clock
resolution was one millisecond. The ratios characterize these inputs
on this run, especially where the faster path has a very short batch.

| Workload | Baseline → candidate | Median ratio | Candidate wins |
| --- | --- | ---: | ---: |
| Boxed tree, root saturated | Full → left-first | 53.65× | 16/16 |
| Boxed tree, saturated after left | Full → left-first | 1.63× | 14/16 |
| Boxed chain, 257 nodes | Full → left-first | 0.94× | 7/16 |
| Right leaf suffices | Left-first → adaptive | 76.11× | 16/16 |
| Left leaf suffices | Left-first → adaptive | 1.11× | 9/16 |
| Neither subtree can be skipped | Left-first → adaptive | 0.83× | 6/16 |
| Indexed tree, saturated after left | Full → pruned | 2.10× | 14/16 |
| Indexed chain, 513 nodes | Full → pruned | 1.24× | 10/16 |
| Sparse prefix, 17 bytes | Generated → short scan | 1.68× | 38/48 |
| Dense prefix, 17 bytes | Generated → short scan | 2.05× | 37/48 |
| Growth, 29–32 steps | Generated → direct | 27.16× | 48/48 |
| Decay, 29–32 steps | Generated → direct | 19.46× | 48/48 |
| Growth, 253–256 steps | Generated → direct | 218.00× | 48/48 |
| Decay, 253–256 steps | Generated → direct | 164.54× | 48/48 |
| Quadratic model, eight steps | Refit each call → cached rule | 20.75× | 48/48 |

On both mirror shapes, trying the saturated leaf first won all 16
comparisons against trying the larger subtree first. The probe has a
cost when neither child can be pruned. Keep the cheaper static order
when it is known. Separately, the native analyzer took a median
1.40 µs per quadratic proposal over 48 batches of 16,384 calls in
memory. This excludes file I/O, printing and verification.

The first open discovery families include multiple mutually dependent
carries and products of changing variables in the update. The tree
argument uses the nonnegative saturated-sum algebra. It does not justify
dropping signed contributions or relying on the same pruning guard for
a different learned operator. Synthesizing an optimal schedule at each
node and proving a stack bound for the recursive deployments remain open.

### Stack-safe pruning and higher-degree invariants

These Makoto 0.2 packages use the existing `makoto-linear/4` profile.
The proof rules, compiler and `kamotsu learn` implementation are unchanged.

| Source package | Replayed goals | Native tests and examples | Independently verified release goals |
| --- | ---: | ---: | ---: |
| [Boxed traversal](../examples/learn-stack-boxed/README.md) | 269/269 | 15/15 | 315 |
| [Indexed traversal](../examples/learn-stack-visitors/README.md) | 583/583 | 36/36 | 753 |
| [Indexed reference](../examples/learn-inductive-visitors/README.md) | 93/93 | 17/17 | 153 |
| [Cubic and quartic fitting](../examples/learn-higher/README.md) | 262/262 | 26/26 | 328 |
| [Short-count cache](../examples/learn-higher/cache/src/short.mkt) | 299/299 | 33/33 | 364 |
| [Source discovery](../examples/learn-loop-infer/README.md) | 1,179/1,179 | 104/104 | 1,189 CLI and 1,194 analyzer benchmark |
| [Generated higher-degree loops](../examples/learn-loop-infer/higher/src/direct.mkt) | 363/363 | 47/47 | 415 |

The reports cover **2,169 distinct obligation IDs and 183 test and
example names** counting dependencies once. Indexed traversal imports
the recursive teacher. The only edit to the teacher made its existing
`add` specification public. The fitter is included in source discovery,
the generated package and the cache. Interpreter and native outcomes
matched. AddressSanitizer and ThreadSanitizer runs passed. Independent
verification replayed the eight local unreviewed S0 releases without
evidence search or cache hits. Locked rebuilds reproduced all eight
artifacts and Ofuda files. All eight source annotations matched the
checked-in outputs byte for byte.

**Tree claims.** The owned boxed visitors reuse node links as a
work stack. The indexed visitors use caller-provided buffers. The full,
left-first and right-first implementations prove the same clipped byte
totals even if they omit different subtrees. The indexed proof also
covers bypassing stack operations on an initial unary path and restoring
both scratch arrays after any exit. The [traversal guide](learn.md#choose-a-stack-safe-traversal)
gives the input and ownership contracts.

The mathematical proofs cover values and termination. Stack use was
also tested by running both iterative benchmark executables with
`ulimit -s 512`. The runs covered 131,072 levels of owned boxes,
131,073 distinct indexed nodes and a million-step unfolding of a
self-loop. The boxed audit entry point invokes a recursive teacher
and is excluded from deep runs. Skipping a boxed subtree still requires
its destruction. Iterative cleanup uses at most one rotation and one
release per node. Its `u64::MAX` loop bound covers physically
allocatable trees on the tested 64-bit backend. This last argument
uses the address space and box layout outside the source theorem.

**Discovery claims.** Five consecutive states starting at zero determine
a candidate polynomial through degree four. The checker verifies the
entire trace, the initial value and the four coefficients of the forward
difference. Induction proves equivalence for every `u16` count for the
specified additive loops, including negative coefficients. The optional
cache preserves the direct evaluator at every count. Its benchmark also
checked both models against independent formulas at all 65,536 counts.

Negative controls rejected a premature one-channel stop, a lost child
in the reversed traversal, a duplicated child, an uncleared stack slot,
a dropped prefix sum at a fork, loss of trace replay or induction, an
incorrect polynomial coefficient, an incorrect divisor and a wrong
cache index. A fourth-power increment falls outside the source grammar
and the CLI rejected it without output.

**Timings.** The seven benchmark drivers checked 992 paired observations
and 112 batches of source analysis. Each comparison used 16 alternating
pairs, except the owned boxed benchmark which ran three times for 48
pairs per case. Ratios below are medians of individual baseline times
divided by candidate times. The CPU was heavily shared. Use win counts
and repeat on the deployment workload before choosing a schedule.

| Workload | Baseline → candidate | Median ratio | Candidate wins |
| --- | --- | ---: | ---: |
| Boxed, after left child | Full → pruned | 1.16× | 31/48 |
| Boxed, only supply saturated | Full → pruned | 0.82× | 19/48 |
| Boxed, saturating leaf on left | Left-first → right-first | 0.57× | 14/48 |
| Boxed, saturating leaf on right | Left-first → right-first | 1.25× | 26/48 |
| Indexed path, 131,073 nodes | Pruned → compact | 4.68× | 11/16 |
| Indexed self-loop, one million steps | Pruned → compact | 3.46× | 11/16 |
| Cubic loop, 25–32 steps | Generated → direct | 69.50× | 16/16 |
| Quartic loop, 25–32 steps | Generated → direct | 24.95× | 16/16 |
| Cubic, 0–7 steps | Direct → prepared | 3.40× | 14/16 |
| Quartic, 0–7 steps | Direct → prepared | 9.30× | 16/16 |
| Quartic, new seed on every query | Direct → prepare and predict | 0.34× | 0/16 |

The constant-time evaluator beat the actual generated loops in all
64 comparisons at counts 25–32 and 249–256. The separate cache benchmark
varies short counts using the high bits of the generator. Compare its
arms within the same run. Median classification costs were 3.20 µs
for cubic proposals and 3.14 µs for quartic proposals, excluding file
access, emission and verification.

Reproduce with the prebuilt tools on the path, using the package
guides above for the CLI, release verification and timed runs.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in invariants quadratic higher higher/cache loop-infer loop-infer/higher \
            inductive-visitors stack-visitors stack-boxed; do
    dest="$out/learn-$part"
    mkdir -p "$dest"
    cp -R "examples/learn-$part/Kamotsu.toml" "examples/learn-$part/src" "$dest/"
done
for part in higher higher/cache loop-infer loop-infer/higher inductive-visitors \
            stack-visitors stack-boxed; do
    pkg="$out/learn-$part"
    kamotsu --package "$pkg" check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/coverage.json"
    kamotsu --package "$pkg" test --native --sanitize
done
```

At this stage arbitrary-degree polynomial discovery and checked
stack use through cleanup were open. The following milestone addresses
both within the stated limits. Coupled nonlinear carries and pruning
laws for updates that can decrease a saturated channel remain open.

### Checked cleanup and polynomial invariants of arbitrary degree

All implementations, examples, proof lemmas and benchmark drivers
in this milestone use native Makoto. They use the existing 0.2
`makoto-linear/4` profile. The learning command, proof rules and
compiler are unchanged. The new APIs are library calls and the two
standalone Makoto tools `carrycli` and `framecli`.

| Package | Replayed library obligations | Native tests and examples | Independent release replays |
| --- | ---: | ---: | ---: |
| [Height-certified boxed visitors](../examples/learn-stack-drain/README.md) | 382/382 | 15/15 | 433 |
| [Indexed visitors](../examples/learn-stack-visitors/README.md) | 774/774 | 42/42 | 965 |
| [Frame checker](../examples/learn-stack-bound/README.md) | 339/339 | 19/19 | 385 CLI, 366 benchmark |
| [Newton discovery](../examples/learn-newton/README.md) | 436/436 | 37/37 | 543 |
| [Trace-only degree discovery](../examples/learn-newton/trace/README.md) | 569/569 | 52/52 | 639 |
| [Source analyzer](../examples/learn-loop-infer/README.md) | 1,267/1,267 | 116/116 | 1,277 CLI, 1,282 benchmark |
| [Generated table updates](../examples/learn-loop-infer/series/README.md) | 550/550 | 51/51 | 636 |

The seven library reports cover **3,445 distinct obligation IDs**,
with the same goal digest for each repeated ID, and **258 distinct
tests and examples**. All seven suites matched the interpreter under
normal native execution, AddressSanitizer and ThreadSanitizer. The
trace and generated-loop packages both include the Newton library. Ten source annotations regenerated
byte for byte, including all eight earlier fixtures. The nine local
unreviewed S0 releases replayed under independent verification with
search and cache disabled. Locked rebuilds reproduced the executables
and Ofuda files.

**Tree visits and cleanup.** `forest::walk` proves both clipped
projections against `total` under full and opposite pruned orders.
Its mathematical height witness covers the complete tree, even
when the scoring budget is zero. The constructor proves this bound
incrementally. For a covered subtree each node costs two transitions
and each nonempty right link costs one more. The [drain loop](../examples/learn-stack-drain/src/forest.mkt)
consumes this work with no executable counter. Both links are empty
at release, and both the active tree and the saved frame chain are
empty at termination. A short witness, a missing detach and allowing
pruning on one saturated channel each failed verification.

`dfs::stream` keeps the active child in locals across forks. Its
reserved slots always cover the outstanding siblings. The measure
twice the remaining node count plus the live frame count handles
both a visit and a pop. An early return clears every active scratch
slot. Five schedules have identical results and scratch post-states.

The [trace theorem](../examples/learn-stack-bound/src/frames.proof.mkt)
bounds SP displacement for every finite path in a certified routine.
It checks both branch successors, call budgets and balance on return.
On the measured macOS ARM64 releases the indexed dispatcher needed at
most **256 bytes**, and the owned scoring visitor including the
empty-link destructor needed at most **128 bytes**. These bounds
depend on trusted lowering, the listing reader, correct symbol
selection, normal returns and the empty-link layout. They stop at
the heap-free runtime boundary and exclude callers, standalone
benchmark setup and the recursive audit. Five listing mutations
covering branch, call, restore, child offset and null-test errors
were rejected. Both native tree benchmarks ran with a 512 KiB stack,
including 524,288-level owned inputs and a million-step indexed cycle.

**Polynomial discovery.** A consecutive training prefix starting at
zero yields the Newton coefficients by repeated checked subtraction.
`trace::infer` removes zero high differences, reserves at least one
holdout and replays every observation. Its success contract covers
the observed states. `basis::discover` independently checks the
teacher's initial state and polynomial increment. The
[shift and summation lemmas](../examples/learn-newton/src/basis.proof.mkt)
prove agreement at every natural count, independent of table width.
Executable results are conditional on checked `i128` operations.
Incorrect update coefficients, an inconsistent suffix and overflow
are rejected. Omitting replay, the teacher check or an overflow
guard opened proof obligations.

The analyzer recognizes a nested, in-place runtime table update and
a literal table advanced by `basis::advance`. The proof establishes
the correct count on both sides of the inner loop cursor. The
[generated example](../examples/learn-loop-infer/series/src/reuse.mkt)
connects the fit to the generated code, then proves agreement when
both the full update and the optimized scalar prediction succeed.
A changed read from `j+1` to `j+2` yielded no proposal.

**Timings.** These are medians of paired baseline time divided by
candidate time. A ratio above one favors the candidate. Counts are
pairs, alternating first position. The host was under concurrent load.

| Case | Baseline → candidate | Ratio | Pairs |
| --- | --- | ---: | ---: |
| Boxed, saturation at root, disposal included | Full → fast | 1.17× | 48 |
| Boxed, only supply saturates | Full → fast | 0.91× | 48 |
| Indexed, sparse forks | Compact → stream | 2.15× | 16 |
| Indexed, erase 131,071 pending siblings | Compact → stream | 1.22× | 16 |
| Indexed, complete tree with supply saturated | Compact → stream | 0.79× | 16 |
| Degree 5, 64 training points and 4 holdouts | Refit each query → reuse inferred coefficients | 13.03× | 16 |
| Degree 511, queries at 96–103 | Full differences → scalar | 5.29× | 16 |
| Degree 96, queries at 29–32 | Generated update → scalar | 33.39× | 32 |
| Degree 96, queries at 96–99 | Generated update → scalar | 1.49× | 32 |
| Degree 7, queries at 29–32 | Generated update → scalar | 0.66× | 32 |

The scalar path skips differences that cannot affect the answer.
For a small fixed polynomial, updating all columns can be cheaper than
selecting which columns to use. The package guides include additional
timings for trace inference, coefficient reuse, classification,
checking frame budgets and cleanup in isolation.

Reproduce from the repository root with the prebuilt Makoto tools
on the path. Each linked package guide above includes the release,
policy verification and native timing commands. Run the frame check
on the two measured visitor binaries and use their actual symbols.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in invariants quadratic higher newton newton/trace loop-infer \
            loop-infer/series inductive-visitors stack-visitors stack-drain stack-bound; do
    dest="$out/learn-$part"
    mkdir -p "$dest"
    cp -R "examples/learn-$part/Kamotsu.toml" "examples/learn-$part/src" "$dest/"
done
for part in newton newton/trace loop-infer loop-infer/series stack-visitors stack-drain stack-bound; do
    pkg="$out/learn-$part"
    kamotsu --package "$pkg" check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/coverage.json"
    kamotsu --package "$pkg" test --native --sanitize
done
```

First open families include arbitrary scalar expression parsing above
cubic increments, coupled multivariate updates, arithmetic beyond
`i128`, automatic height inference from arbitrary constructors,
verified decoding and source-to-machine correspondence, and
stack bounds inside the host allocator.

### Arena allocator stack bounds and multivariate polynomial invariants

The six packages below use native Makoto with `makoto-linear/4`. They
use the existing compiler and the example CLIs `framecli` and `carrycli`.
The libraries, annotation generator, proofs, test inputs and benchmark
drivers are all Makoto.

| Package | Replayed goals | Tests and examples | Release goals |
| --- | ---: | ---: | ---: |
| [Arena visitor](../examples/learn-stack-arena/README.md) | 1,034/1,034 | 56/56 | 1,208 |
| [Stack frame checker](../examples/learn-stack-bound/README.md) | 940/940 | 36/36 | 1,011 CLI, 992 bench |
| [Consecutive predictions](../examples/learn-newton/window/README.md) | 616/616 | 46/46 | 817 |
| [Multivariate inference](../examples/learn-multivariate/README.md) | 1,130/1,130 | 65/65 | 1,237 |
| [Source discovery](../examples/learn-loop-infer/README.md) | 1,359/1,359 | 127/127 | 1,369 CLI, 1,374 bench |
| [Mixed products](../examples/learn-loop-infer/mixed/README.md) | 228/228 | 26/26 | 311 |

The totals include dependencies. The window and multivariate packages
share Newton, so the 5,307 replays cover 4,871 distinct obligation IDs
and the 356 cases cover 319 distinct test and example names. The goal
digests can depend on the package context. All six suites agreed with
the interpreter under normal native, ASan and TSan builds. The eight
local S0 releases used `--unreviewed`. Independent policy verification
replayed their evidence without search or cache hits. Locked rebuilds
matched the executables and Ofuda files byte for byte.

**Stack bounds including allocation.** [`arena::run`](../examples/learn-stack-arena/src/arena.mkt)
reserves an exact slice in an existing pool. It checks the depth and
remaining capacity before writing. Rejected calls leave the storage
intact. On success both output bytes agree with the recursive
specification at the requested depth, even on shared nodes and cycles.
Two consecutive forks select ordinary pruned DFS. Other inputs use a
streaming walk. Both paths restore the scratch slices, erase the
reservation and rewind the cursor, including when scoring stops early.

The [closed graph check](../examples/learn-stack-bound/src/listing.mkt)
links reachable routines from the chosen entry and rejects unknown
callees. [`flow::certify`](../examples/learn-stack-bound/src/flow.mkt)
checks the proposed depth and budget at each instruction.
[`flow::bound`](../examples/learn-stack-bound/src/flow.proof.mkt)
uses induction on instruction traces with matching calls and returns.
The proof includes the displacement inside each callee and establishes
zero net displacement on return from the root.

On the measured macOS ARM64 arena release the check covers 521
instructions in two functions. The maximum stack-pointer displacement
is **160 bytes** from entry, including the allocator, failure paths
and cleanup. The indexed entry checks at 256 bytes over three routines.
The separate empty-link boxed check now follows the alignment-eight
path through `_mk_heap_free` to the host `_free` stub at 128 bytes.
Closed mode rejects that external call. Provisioning the arena buffers
and host allocator internals remain outside the proof. The result
assumes the observed binary, faithful listing and symbol selection,
trusted S0 lowering and normal ABI behavior.

Eight changed listings were rejected, including an added call cycle,
an unknown target, incorrect stack releases and changes to the boxed
release path. Omitting the caller's live stack charge failed the source
proof. Mutations of the exact-fit guard, node decoder, scrub and cursor
restoration also failed checking.

**Discovery from observations and source.** [`grid::infer`](../examples/learn-multivariate/src/grid.mkt)
computes mixed forward differences across a runtime-shaped rectangular
grid. It replays the training points and checks an independent outside
observation. For example, the two-by-two grid `[1, 3, -2, 4]` gives
`1 + 2*x - 3*t + 4*x*t` and returns 52 at `(3,5)`. Finite evidence
alone cannot identify the teacher on every unseen point. Given a
matching initial surface and increment table, [`grid::integral`](../examples/learn-multivariate/src/grid.proof.mkt)
proves the recurrence at every natural count. Executable predictions
require successful checked `i128` arithmetic.

`carrycli` collects the seed `A` and increment `B + i*C` for two
parameters, allowing mixed and squared terms in each polynomial.
The generated annotation establishes `2*carry == 2*A + 2*i*B + i*(i-1)*C`.
All 12 source examples regenerated byte for byte. The [direct examples](../examples/learn-loop-infer/mixed/src/direct.mkt)
prove equivalence for every triple of `u16` inputs. A changed
coefficient failed the original postcondition. A repeated counter
factor yielded no proposal. Replacing the last consecutive prediction
with zero failed the output contract.

**Native timings.** These measurements used a shared macOS ARM64 host.
Ratios are medians of paired baseline time divided by candidate time.
The arena runs included reservation, decoding and disposal, with
three runs of 16 alternating pairs per case under a 512 KiB stack
limit. The other comparisons use 16 alternating pairs per case.

| Workload | Baseline → candidate | Median result |
| --- | --- | ---: |
| Arena, saturated at root | Full → adaptive | 2.50× |
| Arena, 1,000,000-step cycle | Full → adaptive | 1.67× |
| Arena, 131,073-node alternating path | Full → adaptive | 1.50× |
| Arena, complete 63-node tree | Full → adaptive | 1.00× |
| Four degree-seven predictions, starts 26–29 | Generated loop → rolling table | 1.83× |
| Same predictions | Repeated scalar → rolling table | 3.54× |
| Four degree-96 predictions, starts 93–96 | Repeated scalar → rolling table | 2.62× |
| `gain`, counts 25–32 and 249–256 | Generated loop → direct | 13.13× and 90.90× |
| `spread`, counts 25–32 and 249–256 | Generated loop → direct | 28.33× and 286.90× |

The multivariate evaluator won all 64 paired comparisons with
iterative prediction. Paired median speedups ranged from 2.66× to
67.12× across the four cases. The largest gain came from replacing
repeated steps with doubling on linear rows at counts 256–263.
Across all 96 pairs, including coefficient reuse, checksums agreed.
The shortest batch took 13 ms on a millisecond clock.
Classification of a multivariate loop took a median 3.02 µs.
Checking a linked graph took 0.202 µs
for 64 instructions and 2.930 µs for 1,024, excluding listing conversion.

Reproduce the checks from the repository root with Makoto 0.2 on
the path. The package guides above give the release, locked rebuild,
policy verification and timing commands. For the machine bounds use
the [frame checker instructions](../examples/learn-stack-bound/README.md#reproduce-on-macos-arm64)
with the three measured executables and confirm the symbols.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in invariants quadratic higher newton newton/window multivariate \
            loop-infer loop-infer/mixed inductive-visitors stack-visitors \
            stack-arena stack-bound; do
    pkg="$out/learn-$part"
    mkdir -p "$pkg"
    cp -R "examples/learn-$part/Kamotsu.toml" "examples/learn-$part/src" "$pkg/"
done
for part in stack-arena stack-bound newton/window multivariate loop-infer loop-infer/mixed; do
    pkg="$out/learn-$part"
    kamotsu --package "$pkg" check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/coverage.json"
    kamotsu --package "$pkg" test --native --sanitize
done
```

First open families include backing-buffer provisioning, opaque host
allocator paths, verified instruction decoding and ABI correspondence,
sparse or scattered observations, coupled polynomial feedback, scalar
source discovery with more parameters or higher powers, and arithmetic
beyond `i128`.

### Reusable boxed trees and coupled polynomial invariants

These examples use native Makoto and `makoto-linear/4` throughout.
`carrycli` and `framecli` are the example programs from the learning
guide. No compiler or `kamotsu learn` flag changes are required.

| Library | Replayed goals | Tests and examples | Independently replayed release goals |
| --- | ---: | ---: | ---: |
| [Box pool](../examples/learn-stack-reuse/README.md) | 386/386 | 12/12 | 545 |
| [Stack checker](../examples/learn-stack-bound/README.md) | 1,127/1,127 | 42/42 | 1,214 CLI, 1,197 benchmark |
| [Coupled trajectories](../examples/learn-coupled/README.md) | 1,047/1,047 | 84/84 | 1,220 |
| [Multivariate grid](../examples/learn-multivariate/README.md) | 1,221/1,221 | 74/74 | 1,338 |
| [Source analyzer](../examples/learn-loop-infer/README.md) | 1,511/1,511 | 143/143 | 1,521 CLI, 1,526 benchmark |
| [Coupled source examples](../examples/learn-loop-infer/coupled/README.md) | 246/246 | 29/29 | 328 |

These totals include dependencies. The Newton library is shared by
the coupled and multivariate packages. There were 5,538 replays across
5,102 distinct obligation IDs and 384 cases across 347 distinct
test and example names. Goal digests depend on package context.
Interpreter, normal native, ASan and TSan results agreed on all six
suites. All eight releases used `--unreviewed` under trusted stage S0.
Each passed independent policy verification without search or cache
hits. Locked rebuilds reproduced the executables and Ofuda files.

**Allocator and stack proof.** [`pool::join`](../examples/learn-stack-reuse/src/pool.mkt)
reserves a real `Box<Tree>` from an intrusive free list. On exhaustion
the pool and both child trees are unchanged. A successful allocation
preserves the two children and stores the supplied values.
`pool::consume` uses existing links for pending frames. Two scoring
schedules agree with the recursive specification on every finite tree
with a sufficient height witness. The loop conserves the sum of free,
active and pending boxes. The [termination argument](../examples/learn-stack-reuse/src/pool.proof.mkt)
charges four units per outstanding node, subtracts two per pending
frame and adds one when the active tree is empty. Every box is cleared
and returned to the pool, even after early saturation. The fast path
recycles a parent immediately if it has at most one child.

The two measured [benchmark entries](../examples/learn-stack-reuse/bench/src/main.mkt)
are closed ARM64 routines including the allocator internals. The
`branch` entry accepts independent subtrees, allocates a parent, visits
the tree and returns the boxes. Its 126 instructions have a **16-byte**
stack-pointer bound. The `batch` entry also builds the whole tree,
probes an exhausted pool, checks the outputs and repeats. Its 284
instructions have a **112-byte** bound. Both figures are relative to
entry. Neither routine calls the platform allocator.

`framecli --pool` additionally checks `batch`'s register saves, restores,
direct SP accesses and the slot addressed by `x21`. The reader rejects
a jump past the alias setup or into the restore sequence.
[`flow::byte_bound`](../examples/learn-stack-bound/src/flow.proof.mkt)
places every byte in a recorded access within the active stack frame.
The general `--closed` check proves displacement only. All 13 altered
listings were rejected in the relevant modes. Eight of the changes
preserved the SP bound and required the access checks to detect them.
Four bad source changes failed proof replay, including skipped
reclamation and premature stopping.

The checks assume the observed binary, correct entry selection,
faithful listing conversion, trusted S0 lowering and ordinary ABI
behavior. Initial provisioning and teardown of backing boxes are
separate. The older visitor that calls `_free` still has no bound
inside the host allocator. A long free list must be dismantled
iteratively before a caller drops it.

**Coupling.** [`system::discover`](../examples/learn-coupled/src/system.mkt)
fits two trajectories and requires replay of both held-out suffixes.
Given an independent teacher, `system::proves` checks the initial pair
and both increment identities to the last order, including the next
zero coefficient. Each increment can depend on both previous values
with constant signed `i8` rates and an independent polynomial in the
step count. [`system::induction`](../examples/learn-coupled/src/system.proof.mkt)
establishes equality at all nonnegative counts. Finite observations
alone do not prove the teacher's rule. The executable requires
successful checked `i128` operations. The tests exercised 132 of 132
executable lines of `system.mkt`. Five changes including a swapped
read order and a missing top coefficient failed checking.

The [source analyzer](../examples/learn-loop-infer/src/discover.mkt)
also recognizes a triangular pair. The first carry moves by a constant
stride. The second adds a quadratic in the first and the index.
Capturing the old or new state leads to different cubic invariants.
All 14 source fixtures regenerated byte for byte. Both direct evaluators
agree with both teacher outputs across every `u16` count. Moving a
read failed the original second postcondition. Unsupported feedback
on the second state yielded no proposal.

**Native timings.** The following entries are medians of per-trial
baseline time divided by candidate time. The machine was heavily
loaded during some runs. Timings are indicative.

| Workload | Baseline → candidate | Ratio | Pairs |
| --- | --- | ---: | ---: |
| Pool, 131,072 alternating nodes | Full → immediate unary reclamation | 1.58× | 48 |
| Pool, both bytes saturated at root | Full → fast | 1.98× | 48 |
| Parent and two supplied paths, 2,097,153 boxes | Full → fast | 3.00× | 48 |
| Coupled degree two, counts 64–71 | Teacher → forecast | 73.10× | 16 |
| Coupled degree four, counts 32–39 | Teacher → forecast | 2.17× | 16 |
| Coupled degree eight, 16 consecutive pairs | Repeated queries → window | 53.04× | 16 |
| Grid with both axes quadratic, counts 64–71 | Iteration → midpoint sum | 15.55× | 16 |
| Same grid, counts 256–263 | Iteration → midpoint sum | 58.10× | 16 |
| Capture before the first write, counts 25–32 | Loop → general formula | 98.74× | 18 |
| Capture after the first write, counts 25–32 | Loop → general formula | 79.80× | 18 |

Three runs of the boxed benchmark under a 512 KiB process stack
matched all 336 pairs. The shortest deep fork batch took 3 ms on a
millisecond clock. Coupled forecasts and windows won 109 of 112 pairs.
For width-three grid rows, [`progression`](../examples/learn-multivariate/src/grid.mkt)
pairs opposite increments and uses at most four logarithmic jumps.
All 144 grid pairs matched. A changed middle slope broke the proof.
The two direct source implementations beat the original loops in
all 72 three-way comparisons. Narrow arithmetic showed no consistent
advantage over the general evaluator. The source classifier took a
median 4.76 and 4.88 µs for the respective read orders. A 19-instruction
pool fixture took 3.662 µs to read and check.

Use the prebuilt Makoto tools from the repository root. The linked
guides give release, policy, locked rebuild and benchmark commands.
Run the [frame checker](../examples/learn-stack-bound/README.md#reproduce-on-macos-arm64)
on the exact releases, checking the executable hashes and entry
symbols before reusing any stack bound.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in invariants quadratic higher newton newton/trace multivariate \
            coupled loop-infer loop-infer/coupled stack-reuse stack-bound; do
    pkg="$out/learn-$part"
    mkdir -p "$pkg"
    cp -R "examples/learn-$part/Kamotsu.toml" "examples/learn-$part/src" "$pkg/"
done
for part in stack-reuse stack-bound coupled multivariate loop-infer loop-infer/coupled; do
    pkg="$out/learn-$part"
    kamotsu --package "$pkg" check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/coverage.json"
    kamotsu --package "$pkg" test --native --sanitize
done
```

First open families include the host allocator during backing storage
setup and teardown, verified instruction decoding and source-to-machine
correspondence, automatic height witnesses, nonlinear mutual feedback
in both carries, more than two coupled states, and arithmetic beyond
`i128`.

### System allocator traces and nonlinear mutual feedback

The [model selection guide](learn.md#choose-a-model-for-nonlinear-feedback)
covers four ways of handling updates that read both old carries.
The libraries, source analyzer, stack reader, tests and timing drivers
use native Makoto with the prebuilt 0.2.0 tools and `makoto-linear/4`.
The following counts include dependencies, so adding the rows would
double-count shared proofs. The native, ASan and TSan checks agreed
with the interpreter. The reported releases also passed independent
S0 verification and byte-identical locked rebuilds of the executable
and Ofuda under local `--unreviewed` policy.

| Package | Replayed | Tests and examples | Release obligations |
| --- | ---: | ---: | --- |
| [System stack checker](../examples/learn-system-stack/README.md) | 542/542 | 45/45 | 1,794 CLI and 589 benchmark |
| [System heap and reused boxes](../examples/learn-stack-reuse/heap/README.md) | 521/521 | 15/15 | 521 benchmark |
| [Polynomial laws](../examples/learn-nonlinear/README.md) | 1,487/1,487 | 106/106 | 1,602 benchmark |
| [Finite joint transitions](../examples/learn-feedback/README.md) | 591/591 | 61/61 | 689 benchmark |
| [Signed periodic laws](../examples/learn-feedback/periodic/README.md) | 2,377/2,377 | 186/186 | 2,431 benchmark |
| [Loop discovery](../examples/learn-loop-infer/README.md) | 1,707/1,707 | 155/155 | 1,717 CLI and 1,722 benchmark |
| [Generated mutual loops](../examples/learn-loop-infer/mutual/README.md) | 297/297 | 28/28 | 371 benchmark |

**Stack evidence.** [`route::bound`](../examples/learn-system-stack/src/route.proof.mkt)
inducts over a decoded execution prefix. It checks balanced returns,
fixed-depth joins including loops, tail transfers and the bytes live
at open sites. [`deallocation`](../examples/learn-system-stack/cli/src/main.proof.mkt)
composes it with the visitor trace and a conditional nested allowance.
[The reader](../examples/learn-system-stack/src/image.mkt) looks for a
return inside each selected zone without crossing an unresolved site.
This is a control-flow check. Zone selection, instruction decoding,
ABI preservation, the nonreturning fatal handler and the link between
the report and the loaded binary remain assumptions.

On the measured ARM64 system, the ten conditional allocation and
release graphs contained 253–964 instructions each. The generated
visitor uses 96 bytes, plus at most 32 for its separate empty-link
destructor. From visitor entry, the visible `free` paths give 160 B
for Nano, 224 B for ordinary XZone and 208 B for the three XZone
variants. Every graph has open sites. The strict run on the real image
returned status 1 and zero bytes. The figures above are not a complete
process stack limit. Checking the ten graphs with one shared symbol
scan won 48/48 trials. Reusing boxes across calls, including initial
provisioning and final shutdown, won 208/216 on a 512 KiB stack.

**Feedback.** [`law::induction`](../examples/learn-nonlinear/src/law.proof.mkt)
uses vanishing finite differences of the substituted residuals of both
polynomial laws. For two width-three rows and a squared difference,
five transitions suffice. The [finite learner](../examples/learn-feedback/src/orbits.proof.mkt)
instead proves full table agreement for arbitrary deterministic rules
on a complete finite domain, then reduces the distance to a repeated
state modulo its period. [`periodic::exact`](../examples/learn-feedback/periodic/src/periodic.proof.mkt)
connects signed trajectories to a count-independent polynomial teacher
without requiring a complete finite domain. It verifies the closing
edge, then proves that equal pairs remain equal at every later offset.
The separate source analyzer solves a restricted family of simultaneous
quadratic updates and rechecks both emitted loops. Changing a term that
first affects step five defeated the sample prefix and was rejected by
the coefficient check and by replay on the modified loop.

The cached polynomial, finite and signed-cycle benchmarks matched
80/80, 432/432 and 96/96 paired checksums respectively. Both direct
quadratic evaluators beat the loops in all 144 comparisons. The shared
square evaluator sometimes lost to Horner for small counts. Use the
linked per-workload results before choosing a path. These local runs
had substantial scheduling noise.

**Reproduction.** Run from the checkout root with the prebuilt tools
on `PATH`. The linked package guides include the benchmark and locked
verification commands. Use `dyld_info` and `otool` on the exact images
specified in the [allocator guide](../examples/learn-system-stack/README.md#reproduce-on-macos-arm64).

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in invariants quadratic higher newton newton/trace coupled nonlinear \
            feedback feedback/periodic loop-infer loop-infer/mutual \
            stack-reuse stack-reuse/heap stack-bound system-stack; do
    pkg="$out/learn-$part"
    mkdir -p "$pkg"
    cp -R "examples/learn-$part/Kamotsu.toml" "examples/learn-$part/src" "$pkg/"
done
for part in system-stack stack-reuse/heap nonlinear feedback feedback/periodic loop-infer loop-infer/mutual; do
    pkg="$out/learn-$part"
    kamotsu --package "$pkg" check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/coverage.json"
    kamotsu --package "$pkg" test --native --sanitize
done
```

First open families include runtime allocator selection, unexpanded
slow paths and callbacks, proof of decoding and source correspondence,
and unbounded nonperiodic feedback without a polynomial trajectory.
Other limits include missing finite transitions, additional independent
carries, time-dependent cycles and machine arithmetic beyond `i128`.

### Allocator callbacks, slow paths and feedback over many channels

Four native Makoto packages extend the previous milestone. These are
local `makoto-linear/4` runs with the prebuilt 0.2 S0 tools. The counts
include linked dependencies and overlap across packages. Each release
was independently verified under the local unreviewed policy. Locked
builds reproduced the five executables and their Ofuda byte for byte. All cases agreed with
the interpreter under ASan and TSan as well. Measured executable line
coverage was 352/401 for the walk, 228/230 for the polynomial learner
and 90/90 for the finite vector module.

| Package guide | Source goals replayed | Interpreter and checked native cases | Verified executable goals |
| --- | ---: | ---: | ---: |
| [Reserve callbacks](../examples/learn-stack-reuse/callbacks/README.md) | 548/548 | 15 | 548 |
| [Allocator walk](../examples/learn-stack-walk/README.md) | 1,739/1,739 | 77 | CLI 1,802 and benchmark 1,793 |
| [Polynomial vectors](../examples/learn-many/README.md) | 1,644/1,644 | 98 | 1,815 |
| [Finite vector feedback](../examples/learn-feedback/many/README.md) | 1,003/1,003 | 114 | 1,190 |

**Boxed trees.** Starting with a provisioned reserve, `batch` closes at
176 bytes of ARM64 SP displacement for two calls to `turn`, including
the refill handlers, failed request, scoring, recycling and return
notifications. The reserve initially contains n boxes for each n > 0.
Bulk refill needs one successful refill instead of n. All 120 native
pairs agreed under a 512 KiB stack limit. Median paired speedups were
1.45× at 31 nodes and 1.52× at 131,072. Initial provision and final
system shutdown are outside this closed entry.

**System transfer graph.** `budget::inside` applies the matched-return
theorem to linked instruction traces. It bounds live frames plus any
declared external allowance at each marked site. `budget::release`
adds the live visitor frame at release. Strict mode permits no marks.
The reader follows explicit callback alternatives, region allocation,
zone lookup, cache and freelist maintenance, lock contention and memory
advice. The supplied size-dispatch plan closes at zero bytes under its
two declared targets. The allocator's sanitizer zone address query closes
at 48 bytes through an XZone callback and a nested MFM lookup, assuming
the declared XZone target. Removing that lookup fails strict checking.
The two system batch fallback loops each require 64 live bytes plus
an independently justified bound for one complete callback. A balanced
return restores the same live depth for the next iteration.

The measured `malloc` and `free` plans cover 59 and 73 bodies, with visible bounds of 800 and 944 bytes. The consuming
visitor has 96 live bytes at `free`, giving 1,040 visible bytes including
the selected callbacks. Both allocator roots still fail strict checking.
The release plan leaves 74 calls, two tails and 95 terminals open.
An unknown hook can recurse without limit. The visible number excludes
all work beyond open sites.

Four weakened proof variants failed. Five native controls rejected
incomplete inputs, reentry or a wrong visitor. The sparse relaxation
and full scan agreed on all 336 paired sweeps over 256 hypothetical
allowances across seven plans. The sparse version won 30/48 allocation
and 24/48 release pairs. The reader, instruction decoding, image identities, callback
coverage, ABI and S0 lowering remain trusted. The guide records the
exact images and assumptions for each plan.

**Nonlinear feedback.** `many::discover` fits one Newton row per
channel and checks the simultaneous polynomial update after holdout
replay. A degree bound from the program and vanishing finite differences
give an all-count mathematical identity from the checked initial state.
Each output can use any of the old channels. Reusing certified rows won
all 64 native comparisons with interpreting or refitting the teacher.
For arbitrary deterministic transitions over a finite dictionary,
`channels` checks complete old and new vectors against the teacher.
It reuses a checked orbit for constant-time lookup of one coordinate.
All 384 pairs agreed across 3, 8 and 32 channels. Caching won all
long-horizon comparisons, but only 28/48 short ones. Preparation is
excluded from the cached times. All timings were noisy on this host.

**Reproduction.** Run from the checkout root with the prebuilt tools on
`PATH`. The four package guides above give the exact release, verification,
native benchmark and image inspection commands.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in newton newton/trace coupled many feedback feedback/many \
            stack-reuse stack-reuse/callbacks stack-bound stack-walk; do
    pkg="$out/learn-$part"
    mkdir -p "$pkg"
    cp -R "examples/learn-$part/Kamotsu.toml" "examples/learn-$part/src" "$pkg/"
done
for part in many feedback/many stack-reuse/callbacks stack-walk; do
    pkg="$out/learn-$part"
    kamotsu --package "$pkg" check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/coverage.json"
    kamotsu --package "$pkg" test --native --sanitize
done
```

First open families include deriving callback sets from the running
process, proving decoder correspondence, and bounding the remaining
hooks, diagnostics, traps and kernel entries. Feedback remains open
for incomplete dictionaries and unbounded nonpolynomial trajectories.
Runtime width depends on available storage. Checked `i128` overflow
can reject a mathematical identity at execution time.

### Hooks, diagnostic paths, separate handler stacks and unbounded feedback

Local S0 qualification used the prebuilt Makoto 0.2 tools with
`makoto-linear/4`. Counts include shared dependencies. All checks
agreed in the interpreter, checked native, ASan and TSan runs.
The verifier independently replayed each release under the unreviewed
policy. Locked builds reproduced the executable and Ofuda bytes.

| Package guide | Source obligations | Cases | Executable replay |
| --- | ---: | ---: | ---: |
| [Boxed hooks](../examples/learn-stack-reuse/hooks/README.md) | 705/705 | 26 | 705 |
| [Transfer checker](../examples/learn-stack-walk/transfers/README.md) | 2,424/2,424 | 123 | 2,526 |
| [Stack regions](../examples/learn-stack-regions/README.md) | 102/102 | 32 | 209 |
| [Two-stack example](../examples/learn-stack-walk/handlers/README.md) | 2,634/2,634 | 162 | 2,634 |
| [Sign-dependent feedback](../examples/learn-switch/README.md) | 159/159 | 22 | 202 |
| [Joint recurrence](../examples/learn-recurrence/README.md) | 282/282 | 23 | 331 |
| [Vector drift](../examples/learn-drift/README.md) | 1,321/1,321 | 126 | 1,516 |

Executable line coverage was 464/506 in the transfer library including
27/27 in `ports`, 16/16 in `regions`, 58/78 in the paired example,
60/60 in `flip`, 166/166 in `seq` and 241/250 in `drift`. The earlier
walk CLI and benchmark were also rebuilt, independently verified
(2,487 and 2,478 goals) and checked against the original plans.

**Allocator hooks and diagnostics.** On the measured ARM64 release
`framecli --closed` accepts 208 bytes from the two-turn batch entry
across 621 instructions. The proof includes missing providers, blocked
reentry, exhaustion, bounded event writes and return of the real boxes.
The separate provisioning and platform shutdown entry fails closure.
All 360 native pairs matched. Median paired speedups for whole-list
transfer were 1.69× on 31 nodes and 1.31× on 131,072. Tiny cases were
mixed.

**Transfers.** The original walker still refuses supervisor transfers
in strict mode. The additional user-stack model checks normal resumption
with the saved link and unchanged user SP and treats breakpoints as
terminal. The measured log and check plans each close at 48 user bytes
under their target assumptions. The two lock plans close at 96 and 48,
including wait or wake, the error wrapper and the diagnostic trap paths.
Memory advice closes at 32. The expanded release graph reaches 1,920
visible bytes and the boxed visitor reaches 2,016 including its live
caller. The full allocator fails default checking. In particular, 123
external user sites and three unresolved hook sites remain on release.

`ports::envelope` proves a reusable upper bound for two independent
allowances across all prefixes. Three checked endpoints replaced 256
fresh solutions. All 528 comparisons agreed. The median paired ratios
for analysis of free and malloc were 12.18× and 6.31×. Retain the
original image, decoder, ABI and callback assumptions in the guide.

**Stack placement.** `ports::separated` applies the matched-return
theorem to two independent normalized graphs. `joint::placement`
combines both displacement proofs with `regions::prefix` to preserve
the guard gap and exclude address underflow. The example uses a
projection of the wait wrapper and an explicit 80-byte example handler.
The installed XNU handler and actual stack mappings are outside this
evidence. All 96 layout and 48 joint benchmark pairs agreed.

**Unbounded trajectories.** `flip` learns two positive gaps selected
by the sign of the unbounded state. It proves the constant-time parity
formula for all initial values and counts and matches signed overflow.
`seq` fits a shared second-order recurrence to a simultaneous two-state
linear teacher. It proves all counts from the checked seed, then halves
the count at each jump. `drift` proves the accumulated signed update
for every start, seed vector and count by tracking the net increments
of complete control periods. Carries do not influence control selection.
The sign, recurrence and drift drivers agreed in 64, 128 and 528 paired
comparisons. Skipping steps helped the longer workloads most consistently.
Setup, short queries and wide vectors have different costs. The linked
measurements report both wins and losses on a busy shared host.

**Reproduction.** From the checkout root, use the prebuilt tools on
`PATH`. See each guide above for the release, policy, verify, locked
comparison and native timing commands. The transfer guide requires
the recorded arm64e images and visitor.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in feedback drift recurrence switch stack-reuse stack-reuse/hooks \
            stack-bound stack-regions stack-walk stack-walk/handlers; do
    pkg="$out/learn-$part"
    mkdir -p "$pkg"
    cp -R "examples/learn-$part/Kamotsu.toml" "examples/learn-$part/src" "$pkg/"
done
for part in drift recurrence switch stack-reuse/hooks stack-regions stack-walk stack-walk/handlers; do
    pkg="$out/learn-$part"
    kamotsu --package "$pkg" check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/coverage.json"
    kamotsu --package "$pkg" test --native --sanitize
done
```

First open families include validating callback bindings against running
registrations, unresolved diagnostic and cancellation calls, resumable
exceptions and signals, actual kernel handlers and nested interrupts,
and proof of decoder and image correspondence. Unrestricted nonlinear
updates, partial control tables and arbitrary-precision executable
arithmetic remain open. The recurrence teacher and accelerated path
can encounter intermediate overflow at different steps.

### XNU handler bodies, cross-image callbacks and nonlinear feedback

Native Makoto packages, tested with the existing `makoto-linear/4`
profile and an isolated S0 toolchain. Counts include dependencies and
overlap. Each row's tests and examples agreed in the interpreter,
native build, ASan and TSan. The five local unreviewed releases
verified from source and reproduced their executables and Ofuda in
locked rebuilds.

| Package and replay guide | Library goals | Tests and examples | Release goals |
| --- | ---: | ---: | ---: |
| [Pinned XNU image](../examples/learn-stack-kernel/README.md) | 2,821/2,821 | 142 library, 143 driver | 2,917 |
| [Makoto callback providers](../examples/learn-stack-plugins/README.md) | 79/79 base, 99/99 scan, 89/89 index | 23 driver | 635 |
| [Cross-image comparator](../examples/learn-stack-plugins/external/README.md) | Uses the existing walker | 125 | 2,491 |
| [Simultaneous expression graphs](../examples/learn-iterate/README.md) | 754/754 | 15 | 928 |
| [Writable tape](../examples/learn-tape/README.md) | 537/537 | 26 | 689 |

**Handlers.** [`dispatch::inside`](../examples/learn-stack-kernel/src/dispatch.proof.mkt)
bounds each prefix from handler entry with preexisting live bytes and
explicit costs for open sites. The reader checks 16 sysent slots and
seven helper bodies. On the pinned T6020 kernel the getpid, getppid,
getpgrp and issetugid projections pair with checked user wrappers.
These leaf handlers add zero kernel bytes. The other 12 refuse
closure. For example, wait2 uses 192 visible bytes with 30 unresolved
direct sites. Advice uses 448 with seven. All 12 jump-table entries
are included. Sharing the LC_FUNCTION_STARTS scan won 79/80 pairs,
median paired ratio 9.66×. Portable coverage was 215/440 library
lines and 17/153 driver lines. The separate run on the pinned image
covered all 16 entries and rejected ten one-byte perturbations.
Two false stack claims failed the source proof checks.

**Callbacks.** The bounded boxed batch reaches 176 bytes across the
two providers. At 31 nodes indexed lookup won 34/36 pairs, median
4.33×. The large case was inconclusive. The comparator checker
follows a real `blraaz` across two images. Under its two-target
hypothesis it closes at 64 bytes. Removing either listing or leaving
the target open fails. The sparse and dense solvers tied on median
time for this small graph.

**Feedback.** A runtime expression graph can now feed products,
comparisons and conditional values back to any number of old-state
channels. Selection uses two training transitions and one holdout.
[Induction](../examples/learn-iterate/src/dag.proof.mkt) handles all
counts and starts for matched roots and supported commutative swaps.
It covers successful checked runs. The shared evaluator beat recursive
expansion in 30/32 final pairs. Library coverage was 281/318 lines.
The [tape model](../examples/learn-tape/src/tape.proof.mkt) uses
complete local observations. The mathematical head may reach any
integer address. The executable certifies each committed prefix,
including emissions, finite workspace, blank exterior and the side
of exhaustion. Direct lookup beat scanning at 192 rows by a median
13.01×. Six-row scanning was faster. Coverage was 228/233 library
lines. Five expression and three tape proof mutations were rejected.

Reproduce from the repository root with the 0.2 tools on PATH.
Use the linked guides for native timings, required image digests,
individual mutation controls, local verify and locked byte comparisons.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in stack-bound stack-walk stack-reuse stack-plugins stack-plugins/scan \
            stack-plugins/index stack-plugins/bench stack-plugins/external \
            stack-kernel stack-kernel/bench iterate iterate/bench tape tape/bench; do
    pkg="$out/learn-$part"
    mkdir -p "$pkg"
    cp -R "examples/learn-$part/Kamotsu.toml" "examples/learn-$part/src" "$pkg/"
done
for part in stack-plugins stack-plugins/scan stack-plugins/index stack-plugins/bench \
            stack-plugins/external stack-kernel stack-kernel/bench iterate tape; do
    pkg="$out/learn-$part"
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/coverage.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
for part in stack-plugins/bench stack-plugins/external stack-kernel/bench iterate/bench tape/bench; do
    kamotsu --package "$out/learn-$part" build --release --native-proofs --unreviewed
done
```

First open families include machine-checked image translation, actual
runtime registrations, exception entry and return, interrupt nesting,
scheduler transfers, open callees and usable live kernel stack bounds.
The expression selector requires a supplied pool. Arbitrary rewrites,
generalization from incomplete tape observations, unbounded executable
resources and a general halting decision are outside these results.

### Guarded XNU stack bounds and incomplete feedback observations

These counts describe the original guarded and sparse packages.
The next milestone reruns both after adding complete branch sets
and continuation across ticks.

All four libraries and their drivers use native Makoto with
`makoto-linear/4`. The results below include dependencies. Each
release replays the library goals, so counts overlap. Line coverage
is local to the library. The portable examples ran in the interpreter,
native checked builds, ASan and TSan. The image-specific cases run
separately in the local release drivers.

| Package | Library proved | Tests | Lines | Release verified | Rejected proof mutations |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Guarded handler routes](../examples/learn-stack-routes/README.md) | 1,732/1,732 | 108 | 217/670 | 1,894/1,894 | 3 |
| [Ordinary identity returns](../examples/learn-stack-identity/README.md) | 1,510/1,510 | 60 | 97/213 | 1,596/1,596 | 3 |
| [Sparse nonlinear trajectories](../examples/learn-iterate/partial/README.md) | 1,161/1,161 | 25 | 255/276 | 1,255/1,255 | 5 |
| [Incomplete tape rules](../examples/learn-tape/partial/README.md) | 1,232/1,232 | 42 | 299/303 | 1,400/1,400 | 5 |

The twelve T6020 slots that had open callees now have twenty
guarded cases. `routes::audit` proves the slot, observation predicates,
capacity, local and transfer rules, and recorded stack access bounds
on the exported graph. `routes::reusable` lifts this to every matched
prefix and restores entry depth on a root return. Linked targets
include the pthread provider and its kernel callbacks. The largest
case uses 896 additional bytes. All positive allowances failed one
byte lower. Disabling guards failed for every plan. The unrestricted
result remains four closed slots of sixteen. The separate identity
proof covers all modeled ordinary returns in slots 24, 25, 43 and 47
at 48 bytes and all prefixes up to a diagnostic. Placement and owner
evidence exclude both diagnostics in its guarded case.

The route driver passed 109 tests with 51/242 portable lines and
the identity driver passed 61 with 11/157. Sixteen route launches
under a 512 KiB stack agreed on all 384 checksum pairs. Reusing a
graph across twelve caller capacities reduced reconstructions from
3,840 to 320 per batch. Over 192 pairs, graph export took 21,692 ms
rebuilding and 1,803 ms reusing. Four identity launches agreed on
48 pairs with a median paired gain of 4.24× for shared validation.
These measure checker throughput on a busy arm64 host.

`sparse::learn` tests runtime banks of simultaneous nonlinear updates
against exact observed cells, including unordered logs, hidden channels,
missing ticks and multiple seeds. A known `sparse::estimate` requires
a fitting witness and agreement of every fit at the requested cell.
Treat an inconclusive evaluation separately from a contradiction.
The driver passed 27 examples and tests with 41/197 portable lines.
Five-channel fitting took 83 ms per batch versus 5 ms with shared
evaluation. Seven-channel consensus took 83 versus 7 ms. All 48
pairs agreed. Single-channel timings were inconclusive.

`patch::run` commits only supported local actions. The proof covers
agreement with any consistent teacher through the completed prefix,
preservation under consistent extension and equality at all horizons
for equivalent rule logs and indexed or linear lookup. The driver
passed 44 examples and tests with 70/225 portable lines. All 336
pairs agreed. The median paired ratio for indexing was 8.44× at
160 rows and 0.51× at five. Zero index slots select scanning.

Reproduce from the root with the 0.2 tools on PATH. Each linked
guide gives the native workload, image requirements where applicable,
mutation checks and commands for independent verification and a locked
rebuild. All four local unreviewed S0 releases replayed without proof
search or cache and reproduced the executable and Ofuda byte for byte.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in learn-stack-bound learn-iterate learn-tape learn-stack-routes learn-stack-identity learn-iterate/partial learn-tape/partial; do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
for part in learn-stack-routes learn-stack-identity learn-iterate/partial learn-tape/partial; do
    lib="$out/$part"
    mkdir -p "$lib/bench"
    cp -R "examples/$part/bench/src" "examples/$part/bench/Kamotsu.toml" "$lib/bench/"
    if test -f "examples/$part/bench/Kotowari.toml"; then
        cp "examples/$part/bench/Kotowari.toml" "$lib/bench/"
    fi
    for pkg in "$lib" "$lib/bench"; do
        kamotsu --package "$pkg" fmt --check
        kamotsu --package "$pkg" proof-coverage --report "$pkg/proof.json"
        kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
    done
    kamotsu --package "$lib/bench" build --release --native-proofs --unreviewed
done
```

First open proof families include a machine-checked translation of the
images and guarded edges, evidence for actual invocation state, deeper
VM, diagnostic and scheduler paths, exceptions and available live
kernel stack. Sparse inference needs supplied alternatives for unknown
initial states and transitions. Noisy measurements, missing actions
beyond a certified prefix and identifying arbitrary programs from
finite evidence remain outside these results.

### Bounds for all modeled handler paths and learning with noise

This milestone extends the guarded and sparse cases above. All new
checkers, models, proofs, examples and benchmarks use native Makoto
with `makoto-linear/4`. Counts include dependencies. The release
column includes its library. Library and driver coverage count only
local executable lines reached by portable tests. File and clock
workloads run separately in the release binaries.

| Library and workload | Library goals | Library tests | Lines | Driver tests | Driver lines | Release verified |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [All twelve handler graphs](../examples/learn-stack-routes/paths/README.md) | 2,358/2,358 | 136 | 434/931 | 138 | 39/231 | 2,522/2,522 |
| [Guarded regression](../examples/learn-stack-routes/README.md) | same | same | same | 137 | 51/242 | 2,520/2,520 |
| [Identity diagnostics](../examples/learn-stack-diagnostics/README.md) | 871/871 | 26 | 93/459 | 27 | 3/173 | 971/971 |
| [Continuing a nonlinear trajectory](../examples/learn-iterate/README.md) | 806/806 | 19 | 310/352 | 20 | 36/264 | 1,007/1,007 |
| [Sparse exact readings](../examples/learn-iterate/partial/README.md) | 1,245/1,245 | 33 | 302/323 | 35 | 41/205 | 1,345/1,345 |
| [Intervals and outliers](../examples/learn-iterate/noisy/README.md) | 1,294/1,294 | 32 | 287/308 | 34 | 70/218 | 1,386/1,386 |
| [Noisy tape rules](../examples/learn-tape/noisy/README.md) | 1,711/1,711 | 57 | 291/292 | 64 | 119/237 | 1,889/1,889 |

**Handlers.** `routes::explore` selects the entry alone. The worklist
rejects any forced branch, accounts for the expanded pthread bindings
and checks both successors at every conditional. `paths::verify` checks
flow and a two-way index between normalized transfers and the outstanding
costs. The handler table in the linked guide records the result at each
slot. The local allowances range from 32 to 912 bytes. The largest
includes the extra 16-byte frame below the aligned page query. Every
one-byte reduction and every site array shortened by one failed on the
pinned images. Fourteen independent changes to private copies also failed.

For every matched prefix, the active transfer holds at most its
recorded caller reserve. The budget includes the greater of the local
cap and each sum of reserve and independently justified callee cost.
The minimum budget for these inputs is reusable while all the graph
and cost evidence stays fixed. The regression rejects substituting a
target, omitting the outer frame, dropping a reserve, binding a different
entry and strengthening the inclusive room guarantee to strict inequality.
All five mutations left obligations open (`K0201`).

**Strict closure fails for all twelve handlers.** Direct sites and traps
still need evidence. There are no unresolved indirect calls within the
twelve reviewed projections. The larger identity projection includes
571 rows per slot, both failure routes, 21 linked nonrecursive calls,
one recursive call and 16 open sites. An independently checked projected
walk reaches a cycle retaining another 496 bytes per traversal.
`spine::exceeds` and `spine::impossible` rule out a fixed bound in
that abstraction. `spine::matched` and `spine::allowance` give the
conditional check `live + 736 + 496 * limit + external <= capacity`.
Three mutations of transfer credit, recursive cost and strict closure
were rejected. This does not establish that repeated reentry is feasible
at runtime.

**Feedback.** `dag::resume` requires the row to equal the mathematical
state for the starting tick, seed and program. It advances through gaps
without restarting. Resuming from tick zero unconditionally or accepting
a decreasing tick failed proof replay. Both sparse learners reuse the
state across adjacent readings of the same episode, restarting when the
tick decreases or the seed changes. `robust::learn` minimizes the number
of missed closed intervals within a supplied budget, retaining evidence
of ties. `robust::predict` computes the tight interval over every
survivor, including non-minimal fits. Missing readings contribute no
penalty. The result is conditional on the candidate bank and complete
initial states. Arithmetic failure cannot serve as evidence against a
candidate.

`votes::learn` checks strict majorities for complete tape actions
at keys with enough observations. It recovers the correct action under
at most f corruptions in at least 2f+1 votes when honest observations
agree and the minimum group size is met. Missing or disputed actions
pause before a write. An independent teacher can validate the learned
prefix. A majority alone cannot certify the teacher. Six sparse, nine
interval and five tape mutations failed proof replay, including stale
seeds, an incorrect resume tick, excluding an endpoint, a manufactured
unique winner, a narrowed prediction range and admitting a tied vote.

**Release measurements.** All reported pairs matched checksums.
These are local timings on a shared arm64 host. The image drivers
measure verification work. Their illustrative stack costs are separate
from the proof evidence.

* Across 64 pairs, summarizing the twelve site lists and then checking
  65,536 layouts per slot took 105 ms total versus 1,135 ms for
  rescanning. Reusing guarded results won all 384 pairs. Shared
  validation of four identity entries gave a 4.00× median paired
  speedup over 48 pairs.
* The direct continuation benchmark compares eight requests at
  two-tick intervals against replaying each from the seed. Continuing
  won 63/64 pairs. All four direct workloads matched 256 pairs. For sparse
  exact observations the median paired speedup was 3.26× for fitting
  and 2.93× for estimation on forward logs. For the noisy learner a
  forward pass used 27 updates per candidate instead of 148. Median
  batch time in the reported run fell from 187.5 to 13.5 ms. Grouped
  fits took 14.5 versus 320 ms. Short or reverse-ordered logs showed
  no consistent benefit.
* Reusing a checked tape index instead of voting at each step gave
  median paired speedups of 19.59× for the full trace and 20.15×
  until a disputed key. Five workloads covered 240 pairs.

**Reproduction.** Start at the repository root with the same immutable
Kamotsu 0.2 tools on PATH. Use fresh copies. Each linked guide gives
the release commands, policy, workload and input checks, including
the image identities needed for the three file-based drivers.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in learn-stack-bound learn-stack-routes learn-stack-routes/paths \
    learn-stack-routes/bench learn-stack-diagnostics learn-stack-diagnostics/bench \
    learn-iterate learn-iterate/bench learn-iterate/partial learn-iterate/partial/bench \
    learn-iterate/noisy learn-iterate/noisy/bench learn-tape learn-tape/partial \
    learn-tape/noisy learn-tape/noisy/bench; do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
    if test -f "examples/$part/Kotowari.toml"; then
        cp "examples/$part/Kotowari.toml" "$out/$part/"
    fi
done
for part in learn-stack-routes learn-stack-routes/paths learn-stack-routes/bench \
    learn-stack-diagnostics learn-stack-diagnostics/bench learn-iterate learn-iterate/bench \
    learn-iterate/partial learn-iterate/partial/bench learn-iterate/noisy \
    learn-iterate/noisy/bench learn-tape/noisy learn-tape/noisy/bench; do
    pkg="$out/$part"
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/proof.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
    case "$part" in
        */bench|*/paths) kamotsu --package "$pkg" build --release --native-proofs --unreviewed ;;
    esac
done
```

The portable interpreter, native, ASan and TSan results agreed.
Independent verification against the published sources accepted the
S0 binaries and Ofuda without cache or search. Locked rebuilds
reproduced each pair of artifacts byte for byte.

**First open families.** These include a checked translation from the
pinned images to both graph semantics, proof of runtime callback bindings
and exception behavior, bounds for outstanding call subtrees, a runtime
reentry invariant and the actual live kernel stack at entry. Unknown
seeds, candidates outside the bank, unbounded executable arithmetic and
recovering a teacher in the presence of arbitrarily corrupted majorities
remain open.

### Diagnostic reentry and learning with unknown initial states

All three libraries, proofs, tests and drivers are native Makoto under
`makoto-linear/4`. The proof and test counts include dependencies. Line
coverage counts local executable lines in portable runs. Driver results
overlap the libraries. The interpreter, native, ASan and TSan runs
agreed for every reported case.

| Package | Library proof replay | Library cases | Lines | Driver cases | Driver lines | Verified release |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Counter and reentry](../examples/learn-stack-diagnostics/reentry/README.md) | 1,451/1,451 | 44 | 133/155 | 45 | 40/171 | 1,544/1,544 |
| [Shared nonlinear update](../examples/learn-iterate/latent/README.md) | 1,327/1,327 | 30 | 256/274 | 32 | 108/177 | 1,458/1,458 |
| [Hidden tape state](../examples/learn-tape/latent/README.md) | 961/961 | 48 | 193/196 | 55 | 54/123 | 1,073/1,073 |

**Reentry.** The unrestricted diagnostic graph above still admits
arbitrarily many laps. The new conditional result uses a 32-bit
counter and a fixed comparison limit. The phase checker requires
an increment and a completed check before every retained transfer.
The four 571-row projections passed individually and as a group.
Removing either marked event failed certification. `nest::trace`
checks the matched history, saved links and counter evidence.
`nest::below` accounts for wrapping the comparison limit.
`nest::finite` derives the reentry bound by induction over matched
prefixes. `nest::universal` covers every initial counter using its
maximum word value as the conservative input.

For first incremented depth D and fixed limit L, the allowance is
`max(0,L-D)` extra laps unless L is the maximum word, in which case
the comparison rejects every return. `nest::safe` bounds every
permitted prefix by live stack plus 864 bytes, 496 per admitted
reentry and the external charge. This includes a 128-byte helper
allowance. A regular root return restores entry SP. The result
assumes one stable counter, the marked writes and guard rule,
preservation by returning callees and the specified bounds on
active external work. Six changes to a temporary package left seven
open obligations. They covered counter wrap, premature admission,
the helper charge, a saved return link, equality at the limit and
capacity equality.

**Unknown initial states.** `infer::separable` proves the sum of
episode minima is a lower bound on any assignment of initial states
for the given program. The returned witnesses attain it.
`infer::joint` compares that cost across programs. The forecast
requires a unique program and unique state for the queried episode.
The choice in a different episode can remain ambiguous. Eight faulty
variants failed proof replay.

`latent::learn` fits complete tape configurations and rule tables
from sparse emissions. A strict cutoff retains ties. The separation
proof guarantees recovery within a bank if there are at most f
errors and every rival differs from the true candidate in more
than 2f observed positions, given sufficient budget and a conclusive
run. Six faulty variants failed proof replay.

**Native measurements.** The linked guides give complete drivers,
call counts, hardware assumptions and repetition rules. All paired
checksums matched. The following are local arm64 timings on a shared
host.

* The stack checker compared 144 pairs. The constant-time formula
  beat counting increments by 51.14× at the median paired ratio.
  Reusing one phase check across 8 or 32 layouts gave median paired
  speedups of 8× and 32×. The image reader runs outside timing.
* Each trajectory launch compared 48 pairs. In the reported run,
  median batch times fell from 172.5 to 18 ms for four episodes and
  from 651.5 to 16 ms for six. All three launches favored factoring
  on those workloads. This includes state reuse across ticks.
* The tape driver compared 192 pairs. Grouped replay gave median
  paired speedups of 15.01× for tied positions and 2.56× for the
  unique case versus per-reading replay. Single readings and
  single-episode fits had no reliable advantage.

**Reproduce from the repository root** with the pinned Kamotsu 0.2
tools. Keep the two `latentbench` releases in separate package trees.
Use the individual guides for the release input, policy and independent
verification commands.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in learn-stack-diagnostics/reentry learn-iterate/latent learn-tape/latent; do
    parent="${part%/*}"
    p="$out/$part"
    b="$p/bench"
    mkdir -p "$b"
    cp -R "examples/$parent/src" "examples/$parent/Kamotsu.toml" "$out/$parent/"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$p/"
    cp -R "examples/$part/bench/src" "examples/$part/bench/Kamotsu.toml" "$b/"
    if test -f "examples/$part/bench/Kotowari.toml"; then
        cp "examples/$part/bench/Kotowari.toml" "$b/"
    fi
    for pkg in "$p" "$b"; do
        kamotsu --package "$pkg" fmt --check
        kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
        kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
    done
    kamotsu --package "$b" build --release --native-proofs --unreviewed
done
```

Independent verification regenerated and replayed all three local S0
releases against the published sources without cache or proof search.
The locked rebuilds matched each executable and Ofuda byte for byte.

**First open families.** Establish the counter and return semantics
from the image and runtime, bound the helper and opaque subtrees
including hidden reentries, and establish the available kernel stack.
The general unguarded counterexample remains. The trajectory solver
requires independent per-episode choices from finite sets. Shared
constraints across episodes, unrestricted state synthesis, arbitrary
missing transition rules and recovery beyond the separation assumptions
remain open.

### Diagnostic helper paths and learning without a list of initial states

These four native Makoto packages extend the preceding milestone. No
compiler change is needed. The package guides link executable examples,
machine-checked contracts and native timing drivers.

* [Diagnostic helpers](../examples/learn-stack-diagnostics/helpers/README.md)
  checks the 146-row admission model and a graph of supplied callees.
  `gate::ordinary` forces the normal path through the fresh comparisons.
  `ledger::records` derives every completed admission and zero residual
  displacement for the concatenated history. `flow::from_entry`
  generalizes the earlier single-entry proof. `ledger::inside` and
  `outside` account for active nested and direct calls at any prefix,
  including local loops, return links and stack access extents.
  With seed zero, limit four, 32 live bytes and a nested peak of 64
  bytes, the example accepts 2,448 bytes and rejects 2,447.
* [Reversible nonlinear feedback](../examples/learn-iterate/recover/README.md)
  selects a shared `F` from a supplied expression pool for
  `u(t+2) = F(u(t+1)) - u(t)`. Invert one adjacent pair per
  episode to score sparse interval readings with outliers. For a
  single episode with no trusted pair, cancel competing recovered
  starts and count support in a second pass. Fewer than half of
  pairs may be bad. Two feasible programs prevent a unique result.
* [Product-and-sum feedback](../examples/learn-iterate/unordered/README.md)
  derives the two offsets and every possible ordered integer start
  from exact `i32` observations at ticks one and two. The symmetry
  proof shows why later measurements cannot distinguish swapped starts.
  A partial observation at tick zero can resolve the ambiguity.
* [Writable tapes](../examples/learn-tape/recover/README.md)
  reconstructs the initial control, feasible head positions and
  constraints on first reads. For a decoded trace, acceptance is
  equivalent to compatibility for every concrete start. The query
  checks consensus across possible translations of the head.

| Package | Library goals | Driver goals | Cases incl. dependencies | Library lines | Driver lines |
| --- | ---: | ---: | ---: | ---: | ---: |
| helpers | 3,629 | 3,690 | 121 / 124 | 303/329 | 72/110 |
| recover (recurrence) | 839 | 970 | 20 / 25 | 379/425 | 82/174 |
| unordered | 188 | 287 | 8 / 11 | 78/78 | 61/121 |
| recover (tape) | 1,023 | 1,155 | 44 / 48 | 225/233 | 64/126 |

All listed goals replayed. Drivers include their library dependencies.
Interpreter, checked native, ASan and TSan results agreed. Portable
coverage excludes running the timed entry points. The release runs
exercise those separately. A combined negative control left 15 open
goals in the diagnostic checks. The three learners caught 10, 8 and 6
faulty variants respectively. Separate verification of the four local
S0 releases replayed all obligations against the published sources with
no cache or search. Locked rebuilds matched executable and Ofuda bytes.
These runs used the unreviewed specification flag and trusted backend.

**Native measurements on the shared arm64 host**

* Groups of 32 reduced full helper path checks from 1,048,576 to
  32,768 and graph checks from 262,144 to 8,192. Median batch times
  changed from 259 to 5 ms and from 618 to 6 ms respectively.
  All 192 pairs matched over six launches with groups of 8 and 32.
  Scheduling noise made some time ratios exceed the work reduction.
* Ordered recurrence scoring reduced the median for 4,096 fits from
  253.5 to 13.5 ms. For 257 noisy pairs, voting reduced the median
  from 174 to 4 ms per 384 fits. Short, descending and small vote
  workloads had inconsistent gains. All 240 pairs matched.
* Adaptive bisection took 24, 92 and 172 ms per 524,288 fits across
  three gap ranges. Fixed-width search took 392, 350.5 and 351.5 ms.
  All 144 pairs matched.
* For 128-byte traces, active-control lookup gave median paired
  speedups of 6.18×, 14.78× and 32× at 8, 64 and 256 controls.
  The one-byte case was flat. All 384 pairs matched.

Host contention caused large variations. Use the package guides for
batch sizes, methodology and limits on interpreting wall time.

**Reproduce from the repository root** with the pinned Kamotsu 0.2
tools. This stages just the required manifests, modules and policy
files. The package guides give additional timing and mutation details.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timer.toml"
for part in learn-stack-bound learn-stack-diagnostics learn-stack-diagnostics/reentry learn-tape
do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
for part in learn-stack-diagnostics/helpers learn-iterate/recover learn-iterate/unordered learn-tape/recover
do
    p="$out/$part"
    b="$p/bench"
    mkdir -p "$b"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$p/"
    cp -R "examples/$part/bench/src" "examples/$part/bench/Kamotsu.toml" "$b/"
    if test -f "examples/$part/bench/Kotowari.toml"; then
        cp "examples/$part/bench/Kotowari.toml" "$b/"
    fi
    for pkg in "$p" "$b"; do
        kamotsu --package "$pkg" fmt --check
        kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
        kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
    done
    kamotsu --package "$b" build --release --native-proofs --unreviewed
    case "$part" in
        learn-stack-diagnostics/helpers) name=helperbench ;;
        learn-iterate/unordered) name=pairbench ;;
        *) name=recoverbench ;;
    esac
    bin="$b/target/release/$name"
    shasum -a 256 "$bin" "$bin.ofuda" > "$b/first.sha256"
    kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
    shasum -a 256 -c "$b/first.sha256"
    kamotsu --package "examples/$part/bench" verify --policy "$out/timer.toml" --unreviewed "$bin.ofuda" "$bin"
    (ulimit -s 512 && "$bin") > "$b/run.txt"
done
```

**First open families.** The graph theorem still needs evidence for
the deployed kernel's normalization, actual callee bindings and bodies,
counter stability, unmodeled reentry and available stack. The normalized
dispatch without admission constraints retains its unbounded cycle.
Learning from isolated noisy scalars with no adjacent pair, arbitrary
noninvertible feedback and global disambiguation of colliding emissions
remain open. Checked arithmetic or insufficient workspace can make a
fit inconclusive.

### Pinned diagnostic frames and isolated observations

These native Makoto packages extend the previous helper and recovery
work. They use the existing compiler and `makoto-linear/4` profile.

**Actual file and proof scope.** The [pinned implementation](../examples/learn-stack-diagnostics/pinned/README.md)
checks 610 source positions in the four entry bodies and shared
routines on the same T6020 file, then the 146-word admission helper.
`envelope::frame` links the raw stack adjustments and recorded accesses
to both ends of a caller step on any matched path. `linked` checks
the marked call destination. `body::lift` translates projected
instruction edges into the preceding gate model. `body::stack`
derives the charge from the actual adjustments and proves the
ordinary restoration and the direct access bound. `envelope::admission`
combines this charge with the dispatch and an explicit allowance for
active subtrees. The offline driver checks the full file under a
512 KiB process stack and rejects 25 single-byte changes in a private buffer.
A separate copy with eight weakened checks left nine goals open.

**Learning with no adjacent samples**

* [`bridge::learn`](../examples/learn-iterate/gaps/README.md) solves
  for the missing integer between two trusted quadratic observations
  separated by two ticks. For each supplied offset, the two sign
  flags describe exactly the starting pairs consistent with both
  observations and the additional interval miss budget. The worked
  example identifies an unobserved odd tick even though all supplied
  observations are even and one is corrupt.
* [`switching::learn`](../examples/learn-iterate/distant/README.md)
  uses two passes to infer a seed interval, then derives the feasible
  switch delays for a chosen seed. The one-or-two increment law has
  an unknown threshold. Completeness and construction cover every
  integer seed and threshold. It needs no seed or threshold list.
  The fit requires all supplied intervals to be consistent.
* [`skip::learn`](../examples/learn-iterate/spaced/README.md)
  operates on a finite bank of feedback graphs. It checks exact
  interval loss for every initial state, minimizers and ties.
  Forecasts must agree across **all** in-budget fits. Repeated
  squaring handles arbitrarily ordered readings through `usize::MAX`
  without walking the intervening trajectory.

| Package | Library goals | Driver goals | Cases incl. dependencies | Library lines | Driver lines |
| --- | ---: | ---: | ---: | ---: | ---: |
| pinned | 4,420 | 4,521 | 160 / 163 | 257/296 | 22/144 |
| gaps | 369 | 415 | 12 / 15 | 201/220 | 24/79 |
| distant | 325 | 417 | 13 / 17 | 104/104 | 39/105 |
| spaced | 414 | 472 | 12 / 13 | 161/168 | 41/107 |

Every listed obligation replayed. Driver counts include the linked
library. Interpreter, native, ASan and TSan results agreed. Portable
line counts exclude the timed release runs and image-dependent tests.
The learner controls caught nine, seven and nine deliberately faulty
edits respectively. All four local unreviewed S0 releases used the
trusted native backend. Locked rebuilds matched both files byte for
byte. Separate verification against the published sources used no
cache or proof search.

**Measurements.** These are local results from a heavily shared
arm64 host. The package guides include the timing protocols and
the short cases where the faster schedules had mixed results.

* The offline driver reduced complete file validations per 256 requests
  from 256 to 32 or 8. All 96 paired batches agreed. Grouped medians
  were 4 ms and 1 ms. One sample was below clock resolution, so the
  count of validations is the more reliable comparison.
* For ordered quadratic readings the winning sign took 65 updates
  in place of 1,088. The median for 4,096 fits fell from 148.5 to
  3 ms. Decreasing ticks saved less work. All 108 pairs matched.
* The two-pass threshold solver took a median 3 ms for 4,096 fits
  with 128 samples, both at seven-tick and trillion-tick gaps. The
  pairwise reference took 406 and 350.5 ms. All 180 pairs matched.
* The finite-state benchmark matched all 144 pairs. With five
  observations offset by 4,080 ticks the per-state transition and
  map read count fell from 20,445 to 147. At tiny ticks the direct
  schedule had a slightly lower median.

**Reproduction.** Run the [pinned commands](../examples/learn-stack-diagnostics/pinned/README.md#reproduce)
for the helper, including the input digest check. For the three
learners run from the repository root with the same Makoto 0.2 tools.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/timer.toml"
for part in gaps distant spaced
do
    p="$out/$part"
    b="$p/bench"
    src="examples/learn-iterate/$part"
    mkdir -p "$b"
    cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
    cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
    for pkg in "$p" "$b"; do
        kamotsu --package "$pkg" fmt --check
        kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
        kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
    done
    kamotsu --package "$b" build --release --native-proofs --unreviewed
    bin="$b/target/release/${part}bench"
    shasum -a 256 "$bin" "$bin.ofuda" > "$p/first.sha256"
    kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
    shasum -a 256 -c "$p/first.sha256"
    kamotsu --package "$src/bench" verify --policy "$out/timer.toml" --unreviewed "$bin.ofuda" "$bin"
    (ulimit -s 512 && "$bin") > "$p/run.txt"
done
```

**First open families.** The XNU checks rely on the reviewed transfer,
memory and addressing semantics. They leave the other direct and
nested external subtrees, interference, hidden reentry, stack switches
and available stack capacity open. No unconditional live kernel claim
follows. Learning arbitrary nonlinear laws from incomplete observations
without any model family remains open. The quadratic method needs a
trusted two-tick separation and may be inconclusive on checked overflow.
The threshold model has no outlier budget. The finite-state model
ranges only over the supplied graphs.

### Direct and nested diagnostic frames and feedback without supplied models

**Scope of stack evidence.** The [call checker](../examples/learn-stack-diagnostics/calls/README.md)
uses the pinned dispatch and admission proofs above. It verifies the
site-to-entry bindings, then checks local SP displacements and recorded
stack footprints over all projected prefixes. An incoming read can use
the exact suspended depth at the direct call. Writes receive no credit.
The work queue rejects mismatched joins. A second independent pass
checks every labeled edge and return. All 15 direct and 23 nested
sites passed. Only two in each set had no reachable further transfer
under the projection. No positive allowance is inferred for the
remaining work. A zero-allowance request rejected the file. With
a hypothetical 64 bytes for each outstanding subtree the extra
reserve was 400 bytes including the nested admission cost. Ten
deliberately incorrect changes in disposable copies failed replay.

| Package | Library goals | Driver goals | Library / driver cases | Library lines | Driver lines |
| --- | ---: | ---: | ---: | ---: | ---: |
| calls | 265 | 5,064 | 13 / 176 | 156/173 | 126/395 |
| discover | 373 | 432 | 20 / 25 | 201/206 | 33/92 |
| induce | 471 | 573 | 17 / 22 | 206/215 | 114/165 |
| infer-states | 381 | 442 | 16 / 18 | 194/194 | 43/115 |

The driver totals include library proofs and cases. All listed goals
replayed. Interpreter, checked native, ASan and TSan runs agreed.
Portable line counts exclude release timings and the file-dependent
checks. All four releases used unreviewed local S0 specifications and
a trusted native backend. Independent verification regenerated the
goals and replayed the evidence without search or cache. Locked
rebuilds reproduced both artifacts for each release.

After the locked rebuild, grouping 64 layout queries into two
validations took a median 2 ms compared with 286 ms for fresh
checks. Using eight validations took 8 ms compared with 210 ms
for fresh checks. All 64 post-build pairs agreed. Shared-host
timings varied considerably.

**Learning from observations.** The three native Makoto packages
take samples and scratch space. No candidate pool is supplied.

* [`law::learn`](../examples/learn-iterate/discover/README.md)
  learns a minimum-degree integer polynomial from sorted exact
  transitions. `minimum` and `feedback` cover fitting integer Newton
  laws of width at most the number of distinct inputs. `ambiguity`
  supplies a higher-degree counterexample on every unobserved input.
  Trimming trailing zero coefficients reduced the stage count on
  256 quadratic samples from 33,411 to at most 1,533. All 108
  reference and optimized checksum pairs agreed.
* [`partition::learn`](../examples/learn-iterate/induce/README.md)
  grows a two-variable interval decision tree. The proofs check
  routing, feasibility and the exact interval of permitted constant
  outputs per leaf. Tests include incompatible observations, ambiguous
  outputs and limited workspace. All 108 native pairs agreed. The
  median paired speedup for 32 exact stripes was 3.57×.
* [`orbit::learn`](../examples/learn-iterate/infer-states/README.md)
  infers the transient, cycle and possible emissions of a binary
  machine from irregular ticks and a disagreement budget. Committed
  predictions hold for all fitting orbits of equal or smaller size.
  The period-11 histogram fit used 2,948 state lookups instead of
  22,748. Across four cases all 72 pairs matched.

**Reproduction.** From the repository root with Makoto 0.2 on PATH,
follow the [image and frame checks](../examples/learn-stack-diagnostics/calls/README.md#reproduce).
For the learners run the commands below. All builds use temporary
copies. The policy and file digests are outside the source packages.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/timer.toml"
for part in discover induce infer-states
do
    src="examples/learn-iterate/$part"
    p="$out/$part"
    b="$p/bench"
    mkdir -p "$b"
    cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
    cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
    for pkg in "$p" "$b"; do
        kamotsu --package "$pkg" fmt --check
        kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
        kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/tests.log" 2>&1 || { cat "$pkg/tests.log"; exit 1; }
        cat "$pkg/tests.log"
        if grep -q 'result differs' "$pkg/tests.log"; then exit 1; fi
    done
    kamotsu --package "$b" build --release --native-proofs --unreviewed
    case "$part" in
        infer-states) bin="$b/target/release/statesbench" ;;
        *) bin="$b/target/release/${part}bench" ;;
    esac
    shasum -a 256 "$bin" "$bin.ofuda" > "$p/first.sha256"
    kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
    shasum -a 256 -c "$p/first.sha256"
    kamotsu --package "$src/bench" verify --policy "$out/timer.toml" --unreviewed "$bin.ofuda" "$bin"
    for trial in 1 2 3; do
        (ulimit -s 512 && "$bin") > "$p/run$trial"
    done
done
```

**First open families.** The local stack theorem assumes faithful
instruction projection, a stable counter contract and restoration on
resumed external transfers. Outstanding work includes transitive
budgets for the 34 sites, alias and interrupt effects, hidden reentry
and an actual available stack bound. The learners make inductive
assumptions about transition type, noise and state. The arithmetic
learner can reject on checked overflow, the tree may be unbalanced
and a larger orbit may disagree. An unconstrained teacher cannot be
identified from finitely many observations alone.

### Transitive frame bounds and learning without an update family

**Current stack result.** The [extended call checker](../examples/learn-stack-diagnostics/calls/README.md#following-calls-beyond-the-first-body)
supersedes the one-layer counts above. The first layer left 34 of 38
sites open. Checking children closes one more direct site and the
[frame-pointer proof](../examples/learn-stack-diagnostics/calls/README.md#checking-a-restore-from-the-frame-pointer)
closes one more nested site. It checks the signed difference between
FP and SP on every path before using a restore. Returning calls
must preserve the caller's FP. The four-layer run checked 1,896
links and 940 of 950 body contexts, up from 916 without the retry.
Ten opaque contexts remain charged from entry. Each of the 32 open
sites has a checked path to an independent transfer obligation.

The chain proof accumulates retained bytes on any active prefix.
The classifier verifies witnesses for the terminal conditions and
proves their propagation through every certified parent. At four
layers, the maximum known peak and the maximum stack still live on
a frontier are both 1,488 bytes above the caller allowance. This
includes the 128-byte helper for nested sites. No unconditional
bound follows. A combined zero-allowance check must fail.

| Package | Library goals | Driver goals | Library / driver cases | Library lines | Driver lines |
| --- | ---: | ---: | ---: | ---: | ---: |
| calls | 944 | 6,038 | 38 / 203 | 449/486 | 296/860 |
| freeform | 450 | 515 | 25 / 29 | 227/237 | 73/136 |
| consensus | 409 | 474 | 20 / 22 | 234/236 | 36/120 |
| envelope-fit | 473 | 530 | 18 / 21 | 114/122 | 29/91 |

Driver proof and case counts include dependencies. The portable
line counts exclude timing and file runs. All listed goals replayed.
The interpreter, checked native, ASan and TSan results agreed.
All four locked builds reproduced their executable and Ofuda bytes.
Independent verification against each source package replayed the
evidence without cache or search. These are unreviewed local S0
releases with the trusted native backend. In a disposable chain
checker, eight incorrect edits left nine obligations open. In the
restore checker, four incorrect edits left six obligations open. All
733 earlier frame and chain goal IDs still replay in the 944-goal
library.

Four post-build launches of the [native stack benchmark](../examples/learn-stack-diagnostics/calls/README.md#native-benchmarks)
agreed on 128 pairs. Visiting children first reduced the median for
256 graph solves from 6 to 3.5 ms. Combining 38 reports once per
262,144-query batch reduced the median from 41 ms to below timer
resolution. Grouping 64 one-layer layouts into two validations took
a median 2 ms versus 446 ms for repeated validation. The host was
contended. Timings measure only the offline checker.

**Learning guarantees and measurements.** The
[combined example and commands](../examples/learn-iterate/compare-feedback/README.md)
check all three methods on one process. All 1,347 goals replayed,
including dependencies. All 69 cases agreed in all four modes, covering
29/38 driver lines. Six of those cases are specific to this driver.
The exact and sparse methods give the same five-step answer. Only
the scalar method estimates a missing transition.

* [`mapstate::learn`](../examples/learn-iterate/freeform/README.md)
  accepts variable-length byte states. Every deterministic completion
  of an accepted table agrees with a committed answer. When the
  learner abstains, two completions can disagree. Native measurements
  cover linear scans, indexing and cycle skipping. The 128-state
  chain had a median paired speedup of 33.92×. All 108 pairs matched.
* [`deduce::solve`](../examples/learn-iterate/consensus/README.md)
  learns from sparse reports with trusted sources and delays. It
  checks a consistent total update by replay and proves agreement
  across all total deterministic updates within the global error
  budget. Tests include a nonlinear teacher at tick 54 with 21
  corrupt reports out of 96. The full solve improved by 2.75× in
  paired trials. Direct scans handle up to six reports and cancellation
  handles larger cases. All 54 pairs matched.
* [`slope::infer`](../examples/learn-iterate/envelope-fit/README.md)
  infers the smallest compatible Lipschitz bound. The endpoint and
  midpoint estimates extend all observations with that bound.
  Binary search cut worst-case comparisons from 1,024 to 11 in
  the largest workload. All 216 pairs matched.

**First open families.** An unknown downstream transfer, restoration
on resumed external exits, hidden reentry, aliasing, interrupts and
available stack still need independent evidence. The result assumes
the projected instruction semantics and the earlier counter contract.
Exact learning assumes stable fully observed states and an open
domain. The conservative sparse solver can abstain when a solution
exists. Scalar estimates on unobserved inputs require the teacher to
satisfy the inferred slope bound. The finite observations do not
imply it.

**Reproduction.** Run the [stack commands](../examples/learn-stack-diagnostics/calls/README.md#reproduce)
including the digest check. For learning, run these commands from
the repository root using the same pinned Makoto 0.2 tools.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/timer.toml"
for part in freeform consensus envelope-fit
do
    src="examples/learn-iterate/$part"
    p="$out/$part"
    b="$p/bench"
    mkdir -p "$b"
    cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
    cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
    for pkg in "$p" "$b"; do
        kamotsu --package "$pkg" fmt --check
        kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
        kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/tests.log" 2>&1 || { cat "$pkg/tests.log"; exit 1; }
        cat "$pkg/tests.log"
        if grep -q 'result differs' "$pkg/tests.log"; then exit 1; fi
    done
    kamotsu --package "$b" build --release --native-proofs --unreviewed
    case "$part" in
        envelope-fit) bin="$b/target/release/envelopefitbench" ;;
        *) bin="$b/target/release/${part}bench" ;;
    esac
    shasum -a 256 "$bin" "$bin.ofuda" > "$p/first.sha256"
    kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
    shasum -a 256 -c "$p/first.sha256"
    kamotsu --package "$src/bench" verify --policy "$out/timer.toml" --unreviewed "$bin.ofuda" "$bin"
    trials=3
    if [ "$part" = envelope-fit ]; then trials=6; fi
    trial=1
    while [ "$trial" -le "$trials" ]; do
        (ulimit -s 512 && "$bin") > "$p/run$trial"
        trial=$((trial+1))
    done
done
```

### Individual transfer limits and learning with missing elapsed times

**Stack coverage.** The [per-transfer checker](../examples/learn-stack-diagnostics/calls/README.md#obligations-for-the-remaining-32-sites)
keeps the 38 original roots and all 1,896 links. It verifies the least
incoming charge at all 950 jobs by checking both the inequalities and a
predecessor attaining equality. Forward labels and reverse reports give
the same peak of 1,488 bytes. The inventory includes 4,051 transfers
and ten whole-body obligations across the four layers. With 2,000
bytes above the caller charge, 24 obligations have 512 bytes left and
4,037 have greater headroom. The driver checks the capacity boundary
for every obligation and rejects an empty provider table. All 32 open
roots still depend on independently verified work. The six other
roots require no additional transfer allowance in this projection.

All 160 stack benchmark pairs agreed across four runs of the locked
release. Computing incoming charges in parent order reduced median
time per 1,024 checks from 49.5 to 13 ms. The optimized implementation
was faster in 24 of 32 pairs. All runs reproduced the same aggregate
port counts, thresholds and closure results.

All 944 prior library goal IDs still replay. Eight incorrect changes
in a disposable copy opened eight goals. The
[portable provider program](../examples/learn-stack-diagnostics/calls/providers/README.md)
checks one closed graph per transfer and reuses the resulting threshold
across sixteen capacities. Its declarations are synthetic. All 32 paired
checksums matched. Median time for 65,536 queries fell from 256 to 6 ms.

**New learners.** The [three-way comparison](../examples/learn-iterate/compare-time/README.md)
uses the same nonlinear process with different timing evidence.

* [`lapse`](../examples/learn-iterate/untimed/README.md) decides
  forced positive reachability and recurrence on complete ordered
  snapshots without a gap bound. It supplies one compatible schedule
  and proves ambiguity at every positive exact horizon on an open
  state space. Both schedules checked 12,150 ordered pairs over 243
  logs. All 144 timing pairs matched. The median paired speedup for
  the longest distinct prefix was 173.77×.
* [`gap`](../examples/learn-iterate/jitter/README.md) searches
  all total deterministic updates on one to eight states. It learns
  durations or forecasts from independently uncertain delays with
  an error budget. The benchmark recovered gaps 2 and 4 and both
  tick-17 forecasts despite an incorrect report. All 108 timing
  pairs matched. Early termination cut the wide-window scoring
  bound from 6,462,500 to at most 293,750 transitions.
* [`cadence`](../examples/learn-iterate/clockfit/README.md)
  learns a finite transition table from complete single-step data.
  It calibrates one or more observations sharing a delay, including
  arbitrary positive elapsed times. All 144 timing pairs agreed.
  For 255 product states the optimized implementation used 1,020
  successor steps versus 65,790 for the reference.

| Package | Library goals | Driver goals | Library / driver cases | Library lines | Driver lines |
| --- | ---: | ---: | ---: | ---: | ---: |
| calls | 1,520 | 6,704 | 59 / 224 | 693/745 | 296/999 |
| providers | same as calls | 1,598 | 59 / 60 | 693/745 | 48/118 |
| untimed | 386 | 486 | 20 / 26 | 147/154 | 76/145 |
| jitter | 548 | 608 | 17 / 20 | 234/236 | 27/117 |
| clockfit | 553 | 631 | 15 / 17 | 165/175 | 43/126 |
| compare-time | three dependencies | 1,505 | 52 / 58 | see above | 37/50 |

Driver counts include dependencies. All goals replayed. All tests
and examples agreed in the interpreter, checked native, ASan and
TSan runs. Interpreter line coverage excludes file runs and timed
workloads. Each locked rebuild reproduced the binary and Ofuda.
Independent verification regenerated the evidence goals against the
published sources without cache or search. These are unreviewed
local S0 specifications with the trusted native backend. The host
was contended, so the timings are descriptive.

**First open families.** XNU needs authenticated external behavior
and binding evidence covering every possible target, including
out-of-interval exits and restoration, rejected bodies and continuations
beyond the cutoff. Instruction projection, external effects, the
counter and runtime stack availability remain premises. The learner
proofs require full-state observations of a deterministic update.
Hidden states, dependent but unequal delays and unknown starting
labels on noisy reports remain outside these guarantees.

**Reproduce.** Use the pinned 0.2 tools. Follow the
[call driver commands](../examples/learn-stack-diagnostics/calls/README.md#reproduce)
including the full file digest gate, the
[portable provider checks](../examples/learn-stack-diagnostics/calls/providers/README.md#reproduce)
and the [joint example commands](../examples/learn-iterate/compare-time/README.md#run-the-comparison).
From the repository root run each timing suite as described in
[untimed](../examples/learn-iterate/untimed/README.md#reproduction),
[jitter](../examples/learn-iterate/jitter/README.md#reproduction) and
[clockfit](../examples/learn-iterate/clockfit/README.md#verification-and-reproduction).

### Strict stack admission and hidden state with missing elapsed times

**Strict admission.** On the same pinned four-layer projection, the
[route checker](../examples/learn-stack-diagnostics/calls/strict/README.md)
verifies an individual path from each of 12 direct and 20 nested
roots to an unresolved transfer. These transfers already need independent
evidence before applying the layer cutoff. Three other direct and
three other nested roots are closed. Each chosen path preserves its
terminal identity and the exact amount held for that terminal. The
strict API withholds a finite bound if the selected job is open or
if any check fails.

`seal::closed` covers arbitrary prefixes from a closed entry.
`seal::lower` propagates one continuation cost across a checked route.
`seal::balanced` and `seal::no_uniform_bound` give a finite, restoring
continuation in the model that exceeds any proposed room. Consequently
no finite uniform stack bound for the 32 follows from the existing
projection alone. This does not establish that the concrete system
can take those paths. Weakening the retained-byte equality to an
inequality in a temporary package left one of 19 `seal::witness`
obligations open.

**Hidden feedback.** [Compare the three learners](../examples/learn-iterate/compare-hidden/README.md)
on a single many-to-one sensor. With just ordered symbols, `veiled`
proves a minimum state count and constructs compatible histories
with arbitrary emissions at any positive tick. With a known sensor,
`latent` considers every deterministic hidden update on 1–8 states
and minimizes sensor errors along a single trajectory with independently
uncertain gaps. It reconstructs witnesses for a forced next emission
and two conflicting next states. With complete single-tick calibration,
`latentgap` checks partial observations and covers every positive shared
sampling interval by a finite-orbit argument. The comparison exercises
the full noisy search in its release entry point and uses a shorter
two-witness replay in checked builds.

| Package | Library goals | Integrated goals | Library / integrated cases | Library lines | Driver lines |
| --- | ---: | ---: | ---: | ---: | ---: |
| calls/strict | 1,883 | 7,121 | 71 / 236 | 147/164 | 296/1,102 |
| hidden-order | 567 | 696 | 25 / 30 | 262/281 | 96/174 |
| hidden-jitter | 1,041 | 1,103 | 28 / 30 | 194/195 | 18/128 |
| hidden-clock | 598 | 656 | 13 / 14 | 190/198 | 38/108 |
| compare-hidden | three learners | 2,233 | 66 / 72 | see above | 46/85 |

All proof goals replayed. Integrated counts include dependencies.
Line coverage is per local package in the interpreter. All examples
and tests agreed in the interpreter, checked native, ASan and TSan.
Locked rebuilds reproduced the executables and Ofuda. Independent
source verification accepted every regenerated goal without cache
or search. These are unreviewed stage S0 specifications with a trusted
native backend.

**Native measurements.** All 192 stack and 306 learning pairs matched
under 512 KiB process stack limits. The 256-solve strict batch dropped
from a median 58.5 ms to 21.5 ms by propagating in reverse link order.
Sorting 512 readings with 511 labels reduced 256 fits from 519 to
16.5 ms. Incremental replay with early exits reduced the wide-window
noisy trial from 11,625 to 1,871 µs. Reusing powers of the transition
table reduced 128 shared-clock solves over 64 states from 1,744.5 to
5 ms. The host was contended. The order-only reference was sometimes
faster on small alphabets.

**First open families.** The concrete 32 sites still require provider
bounds or checked path exclusions, plus evidence for restoration,
reentry, asynchronous work and available stack. The portable
certificates do not discharge those runtime premises. The independent
gap solver still has exponential dependence on state count and needs
a known sensor. The calibrated solver requires one common interval
and observations covering every one-step update. With no extra
evidence the order-only ambiguity theorem limits what can be inferred.

**Reproduce.** Follow the [stack commands](../examples/learn-stack-diagnostics/calls/README.md#reproduce)
and the [joint comparison](../examples/learn-iterate/compare-hidden/README.md#run-the-comparison).
The [order](../examples/learn-iterate/hidden-order/README.md#reproduction),
[independent-gap](../examples/learn-iterate/hidden-jitter/README.md#reproduce)
and [shared-clock](../examples/learn-iterate/hidden-clock/README.md#verification-and-reproduction)
benchmarks each include staging, proof, sanitizer, locked rebuild,
verification and timing commands.

### Closed downstream subtrees and learning unknown sensor maps

**Stack coverage.** The [downstream checker](../examples/learn-stack-diagnostics/calls/downstream/README.md)
substitutes an existing, independently closed report at an inventory
entry only when the immediate body key matches, its incoming credit
fits the current retained depth and the return convention permits it.
Replacements always refer to the original certificates. `suffix::joined`
composes arbitrary active prefixes before and inside the provider.
`suffix::below` separates the suspended first caller from the
downstream report. Matched transfers include the provider's entire
subtree. The mutation using the owner's peak as caller credit left
one of nine `suffix::payment` obligations open.

The same four-layer offline projection discharged 324 transfer
records, including 152 nonzero provider peaks. The remainder comprises
3,727 transfers and ten opaque bodies. The six closed sites remain
closed, and all 32 others retain unresolved alternatives. Of those,
28 have a positive known downstream peak. Across all 32, an independent
positive additional allowance `F` beyond the new frontier gives a
downstream bound of `max(1296, 1280 + F)` bytes after the first
transfer. Suspended source and upstream frames are separate. A
zero-allowance closure request fails at each of the 32 sites.

**Learning.** [Compare the three experiments](../examples/learn-iterate/compare-blind/README.md)
on one log with unknown states, sensors and sampling times.
`blind::learn` certifies minimum state count and minimum substitutions
at that size with arbitrary positive gaps. `unsensed::agreement`
quantifies over each indexed sensor assignment, hidden update,
trajectory and delay schedule. `shutter` learns separate one-step
transitions and intersects signed 64-bit emission intervals along every
representative sampled trajectory. Its finite-orbit proof covers all
positive common delays. In the comparison `main::forced` proves a
value occurring more often than the error budget must occur in every
feasible sensor map. `main::alphabet` restricts a two-state map to
the two orders of the two required values. Weakening the frequency
test to include equality left one of seven goals open.

| Package | Library goals | Integrated goals | Library / integrated cases | Library lines | Driver lines |
| --- | ---: | ---: | ---: | ---: | ---: |
| calls/downstream | 2,287 | 7,638 | 81 / 246 | 272/302 | 296/1,298 |
| blind-order | 410 | 526 | 21 / 24 | 184/198 | 99/180 |
| blind-jitter | 1,465 | 1,538 | 38 / 40 | 151/178 | 12/130 |
| blind-clock | 986 | 1,049 | 21 / 22 | 279/295 | 35/98 |
| compare-blind | three learners | 2,967 | 80 / 86 | see above | 51/106 |

Goals include dependencies and all replayed. The interpreter, checked
native, ASan and TSan runs agreed, including the stated example
outcomes. Line coverage counts local source in the interpreter.
The larger joint search and file projection ran separately in native
releases. Independent verification regenerated and replayed all
integrated proof objects against published sources without cache or
search. These are unreviewed stage S0 specifications with a trusted
native backend.

**Measurements.** The first timing driver exceeded a 512 KiB process
stack. After moving its reusable report, temporary frame and index
arrays to the heap, four launches at 512 KiB reproduced the same
aggregate file results. All 224 stack pairs matched. Across 32 pairs
the median duration of 32 complete substitution passes was 411.5 ms
by repeated scanning and 2 ms with the closed-job index. All 324
learning pairs agreed. Preparing occurrence counts reduced 512 fits
at 128 observations from 194 to 32 ms. The noisy wide-window joint
trial fell from 15,250 to 1,144.5 µs. Reusing transition powers and
sensor bands reduced eight 64-state solves from 1,193 to 4 ms. Host
contention caused large timing variation.

**First open families.** Independent provider bounds or proof of
infeasibility for the remaining handoffs, plus restoration, runtime
capacity, reentry and asynchronous effects, remain open. There is no
unconditional XNU safety proof. The order-only proof establishes
optimality on success. Completeness of the selector with adequate
storage is tested. Independent-window enumeration remains exponential
in state count and sensor alphabet size. Arbitrary state names are
ambiguous under relabeling. Shared-clock inference still needs
one-tick calibration. Its witnesses need not uniquely identify the clock.

**Reproduce.** Run the [stack suite](../examples/learn-stack-diagnostics/calls/README.md#reproduce),
[joint example](../examples/learn-iterate/compare-blind/README.md#run-the-comparison),
[order benchmark](../examples/learn-iterate/blind-order/README.md#reproduction),
[independent-gap benchmark](../examples/learn-iterate/blind-jitter/README.md#reproduce)
and [shared-clock benchmark](../examples/learn-iterate/blind-clock/README.md#verification-and-reproduction)
with the pinned tools from the repository root. Each recipe stages
the packages separately and checks the frozen rebuild and Ofuda.

### Exhausting closed providers and learning larger hidden machines

**Stack coverage.** [Closure](../examples/learn-stack-diagnostics/calls/closure/README.md)
uses the same local summaries, 950 jobs, 1,896 links and all 4,061
inventory records. It discharges **22 more** of the previous 3,737,
bringing the total to 346. Both search schedules agreed on every
selection and label. There are 119 jobs with finite summaries. All
32 previously open entry sites remain open.

`saturate::step` preserves available space down an active chain.
`saturate::maximal` rules out membership of a rejected job in any
closed subset by induction on a strictly decreasing rejection rank.
`saturate::unavailable` excludes an eligible target in any such subset
for **each** remaining record, even under other provider choices or
mutual dependencies. Changing the strict comparison to allow equal
rank left the `earlier` goal open. The maximum rejection rank was 3.
The **3,705 remaining transfers and ten opaque bodies** still require
independent evidence. This is a maximality result for the given graph.
The first open family is evidence about the missing bodies, actual
callback bindings and permissible continuations, together with their
connection to the live execution and stack capacity. The file mapping
and projection remain trusted.

**Hidden feedback.** [The combined example](../examples/learn-iterate/compare-wide/README.md)
learns a 65-state orbit from 130 binary samples, recovers a masked zero
and passes the resulting calibration to the irregular-gap learner.
With a fixed tail it forces 1. With every gap uncertain it checks
reconstructed witnesses for both 0 and 1. Each implementation uses
runtime-sized scratch. There is no fixed bit width for a packed
transition table.

| Package | Library goals | Integrated goals | Cases, library / driver | Library lines | Driver lines |
| --- | ---: | ---: | ---: | ---: | ---: |
| calls/closure | 2,768 | 8,184 | 89 / 254 | 247/271 | 296/1,423 |
| wide-order | 313 | 386 | 15 / 17 | 79/84 | 58/134 |
| wide-clock | 593 | 643 | 14 / 15 | 181/185 | 21/84 |
| wide-jitter | 724 | 847 | 12 / 14 | 227/233 | 7/151 |
| wide-search | 208 | 351 | 12 / 16 | 168/180 | 107/180 |
| compare-wide | — | 1,776 | — / 47 | — | 94/123 |

Integrated counts include dependencies. All goals replayed under
`makoto-linear/4`. All 7,638 prior driver obligation IDs are present
among the 8,184, with 546 new IDs. The changed package regenerated
all goal digests. All cases agreed in the interpreter, checked native,
ASan and TSan. Line counts are from the interpreter. Larger checks
run in separate native releases. The locked rebuilds reproduced
the executables and Ofuda. Independent verification regenerated the
goals, accepted the evidence without proof search or cache and
reproduced each executable. These are unreviewed stage S0 releases
with a trusted backend.

**Scope.** The exact solver proves a minimum among deterministic
hidden systems under a shared positive clock. Interval forecasts
cover canonical sampled orbits up to the supplied cap. With known
transitions, independent gaps and a substitution budget, unknown
emissions require transient states with increasing ranks. The joint
uncalibrated search certifies every returned trajectory and sensor
band. It does not prove global optimality or search completeness.
A mutation admitting excessive delays left one of eleven
`wander::consistent` goals open. The driver compared both schedules
to direct enumeration of small machines on all 32 five-bit traces
at fixed and variable gaps. The next proof task is completeness of
the pruned joint search under its visit budget. Physical clock and
unobserved transitions need separate identifiability assumptions.

**Native measurements.** The four-solve closure batch fell from
393 to 13.5 ms at the median and won 31 of 32 pairs. For 4,096
exact readings, reverse Z reduced symbol comparisons from 4,194,304
to 6,142 and found 2,049 hidden states. For 2,048 interval readings
at cap 96, suffix reuse reduced intersections from 10,892,234 to
196,608. The 129-state noisy calibrated workload had a median
paired speedup of 6.36×. The 129-state uncalibrated search reduced
attempted visits from 1,081,666 to 130. Timing varied on this shared
macOS arm64 host. Workload sizes, exact assumptions and timings
appear in the individual reports.

**Reproduce.** Follow the [stack suite](../examples/learn-stack-diagnostics/calls/README.md#reproduce),
[exact orbit](../examples/learn-iterate/wide-order/README.md#reproduction),
[interval clock](../examples/learn-iterate/wide-clock/README.md#verification-and-reproduction),
[calibrated gaps](../examples/learn-iterate/wide-jitter/README.md#reproduce),
[joint search](../examples/learn-iterate/wide-search/README.md#reproduction)
and [comparison](../examples/learn-iterate/compare-wide/README.md#checks-and-reproduction)
recipes with the pinned Makoto 0.2 tools and isolated package copies.

### Joint search completeness and residual stack contracts

**Joint search.** The [certified learner](../examples/learn-iterate/wide-search/complete/README.md)
uses the same `wander::explains` predicate for its own fit and any
competing orbit, including the competitor's exact schedule and sensor
map. `refute::complete` excludes an entire interval of model sizes
by induction over the remaining certificate cells. It requires a
child or a disjoint reading on the actual ancestor chain. A sibling
obligation covers every further cycle entry and every needed delay.
`window::truncate` maps each rival visit to the first `n` allowed
ticks without changing the destination. `packing::safe` excludes
smaller sizes than a disjoint packing. `packing::maximum` also proves
the packing optimum. `refute::minimum` combines the proofs. On status
1 all rivals exceed the cap. On status 2 none are smaller, and the
returned fit satisfies the original predicate. No claim is made for
invalid input, an internal validation failure or exhausted storage.

The release checks both modes and three state caps on 2,187 interval
logs against independent enumeration of successor tables, emission
maps and gap assignments. Each of three launches checked all 13,122
answers including replay. The packing control checked all 65,536
four-row endpoint tuples. The window control checked 132,314 windows
per launch. A disposable mutation suppressing a required alternative
at `usize::MAX` left one of six `refute::has` goals open. The
standalone joint example passed 1,451/1,451 goals. An open family is
a proved a priori bound on required producer storage and progress to
a definitive answer under that bound. The existing small-workspace
`wander::learn` API still certifies positive witnesses alone.

**Stack evidence.** The [requirement checker](../examples/learn-stack-diagnostics/calls/remaining/README.md)
accounts for all 3,715 residual obligations without adding provider
assumptions. It verifies that 2,682 records can be represented by
602 destination requirements, preserving the smallest available
credit and largest retained charge. It keeps 1,033 requirements
separate. For each record, `terms::bound` proves how a provider
bound valid for all uses would suffice. `terms::independent` shows
that finite balanced abstract histories alone imply no uniform
finite allowance. Weakening the incoming credit check left one
of 26 `terms::one` goals open. All 8,184 prior driver IDs remain
present, with 225 new IDs and regenerated goal digests.
The first open family is still actual provider evidence, bindings
and runtime capacity. **No additional XNU record was discharged.**
The 1,635 requirements count possible shared contracts. The proof
does not establish those contracts or their minimal number.

| Package | Library goals | Integrated goals | Cases, library / driver | Library lines | Driver lines |
| --- | ---: | ---: | ---: | ---: | ---: |
| calls/remaining | 2,938 | 8,409 | 95 / 260 | 108/116 | 296/1,535 |
| wide-search/complete | 1,449 | 1,606 | 36 / 39 | 209/245 | 155/251 |
| wide-search/packing | 659 | 723 | 22 / 23 | 160/174 | 29/86 |
| wide-search/window | 389 | 499 | 19 / 23 | 35/35 | 52/112 |
| wide-jitter | 987 | 1,127 | 15 / 17 | 320/326 | 7/193 |
| compare-wide | — | 2,039 | — / 50 | — | 94/123 |

All goals replayed on `makoto-linear/4`. Counts include dependencies.
Each case agreed across the interpreter, checked native execution,
ASan and TSan. Line counts describe interpreter coverage. Larger
datasets and timing loops run in the separate release processes.
Locked builds reproduced binary and Ofuda bytes. Independent
verification regenerated the evidence goals, accepted replay without
cache or search and reproduced the binaries. These are unreviewed
local builds with the stage S0 backend trusted.

**Performance.** Maximum packing reduced the rejected-cell count
from 1,360 to zero on the disjoint rejection, 572 to zero on the
long-gap fit and 792 to 780 on the two-band fit. Across 108 pairs,
median paired speedups were 69.93×, 6.51× and 1.28×. The last workload
did not show a consistent benefit across launches. On calibrated
transitions, sharing one propagation per source and skipping full
cycles beat the previous fast implementation in 211 of 216 pairs.
The 97-state noisy forward transition bound fell from 1,608,939
to 16,587. The 32-pass requirement batch took 443.5 ms by scan
and 1 ms indexed at the median across 32 pairs. The shared host
had large scheduling fluctuations. The operation counts are more
repeatable than wall-clock ratios.

**Reproduce.** Use the pinned tools and isolated copies from the
[stack](../examples/learn-stack-diagnostics/calls/README.md#reproduce),
[joint](../examples/learn-iterate/wide-search/complete/bench/README.md#reproduce),
[packing](../examples/learn-iterate/wide-search/packing/README.md#verification-and-reproduction),
[window](../examples/learn-iterate/wide-search/window/README.md#reproduction),
[calibrated](../examples/learn-iterate/wide-jitter/README.md#reproduce)
and [combined](../examples/learn-iterate/compare-wide/README.md#checks-and-reproduction)
recipes. Native timed runs used a 512 KiB process stack limit.

### Interpreter checks for tree folds

The interpreter now borrows projected children, checks nested input
shapes iteratively and resumes eligible direct child calls from saved
scalar locals. Statement accounting, explicit call limits and dynamic
contract checks still apply. Option tests against `None` and matches
ignoring their payloads read the tag. The seven acceptance fixtures
replayed 317/317 with unchanged obligation IDs and goal digests. The
pinned Norito catalogue at `00df9543` replayed 2,804/2,804.

```sh
cargo test --release --locked --offline -p makoto-interp
cargo test --release --locked --offline -p kamotsu --test learn
cargo test --release --locked --offline -p kamotsu --lib commands::learn
```

For the same store source, builds `b9f1a053…191ca1b8` and
`74a5f17b…5dd43f46` both replayed 266/340. The 340 ordered IDs,
classes, goal digests and verdicts were identical. The number of
unadmitted definitions fell from three to one. The first open goal is
`kvstore::view#d.refinement.1`. The open set comprises 25 postconditions,
19 example obligations, ten refinements, nine preconditions, six
assertions, three invariant preservation checks and two invariant entry
checks. The one-worker and twelve-worker exports matched. The independent
reader reconstructed the replay base and all 340 ordered goal digests.
A complete release on those builds stopped at K0207 on `kvstore::replay`.
Build `002da40a…60082bc2` also replayed 266/340 with caching disabled.
The full release refused the history measure `depth_of(u)` with K0207
before publishing a binary. The first open refinement concerns the map
view. A proof of termination alone would still leave the data and
rollback obligations to be checked.

On that same source, build `94ce9314…8aa18a9b` admitted all three
recursive definitions. All 340 ordered IDs, classes, translations and
verdicts matched build `002da40a…60082bc2`. The definitions enter every
goal digest, so adding the emitted decrease proof changed all 340
digests. Native replay remained at 266/340 with no admission error.
The compiler could now start proof selection for the full package.
The first open goal was still `kvstore::view#d.refinement.1`.

With Lean hidden, this build verified two local S0 library releases.
The history example proved 4/4 obligations including the termination
edge and `replay(7, None) == 7`. The focused byte-copy library proved
39/39 including the three `push_byte` examples. The ledgers and axiom
lists were empty. Clean locked rebuilds matched all seven and 42 files
respectively. A non-strict history invariant failed admission with
K0207. Returning the wrong expected value or appending the wrong byte
prevented release with K0301.

A focused package copied the real `push_byte` body, contract and three
examples. With Lean hidden it replayed 11/11 goals, verified independently
and reproduced the lock and release bytes. Removing the reservation
left only `kvstore::push_byte#s0.precondition.1` open, at `vec_push`.
The focused release failed with K0301. The current
[regression](../crates/kamotsu/tests/services_acceptance.rs) also proves
the item inside the complete package and checks the omitted reservation.

The [byte copy](../examples/0.2/kvstore/src/kvstore.mkt) now establishes
the empty prefix, the equation for appending one source byte and the
full prefix at loop exit. A [sequence lemma](../examples/0.2/kvstore/src/kvstore.proof.mkt)
derives equality from equal lengths and equal bytes at every valid index.
The copy loop, invariant and postcondition are unchanged. In the linked
package, item selection proved 25/25 goals for `copy_bytes` and 3/3 for
`same_bytes`. Replacing the appended byte with zero left just
`kvstore::copy_bytes#s7.invariant_preserved.2` open in that function.

Build `e2ec7d29…3c95cfdf` checked the frozen store source
`sha256:86718281c394f7890223c54dc718ab4921845f1cc1e4851ce38f842b82d45096`
before the additional standard-library and rollback contracts. Native
replay reached **284/355**, with no unadmitted definitions. Release
failed with K0301 and published no executable. The first open goal was
`kvstore::view#d.refinement.1`. The 71 open goals comprised 24
postconditions, 19 examples, ten refinements, nine preconditions,
six assertions, two invariant preservation checks and one entry check.

Compare against the 340-goal run by ID. Within `copy_bytes`, the five
statement numbers 6, 9, 11, 18 and 20 became 7, 10, 17, 24 and 28.
This accounts for 12 changed IDs. The other 328 IDs and digests were
unchanged. The original goal classes and relative order matched and
all 266 previous successes replayed. The prefix entry and preservation
checks and the successful return postcondition closed. All 15 new
goals replayed. With Lean hidden the two focused releases again
verified and reproduced their locks and release files. Both typed
readers accepted 43 certificates and agreed on 312 controls. Independent
reconstruction matched the 43 statements and every released digest.
The original seven fixtures and the pinned Norito library preserved all
3,121 ordered IDs, classes, digests and verdicts.

The source countdown walk preserves the operands of ten map and set
operations, including a recursive call nested inside an insertion value.
The existing scalar rule now admits `include_entries` and `chain_valid`.
No collection operation contributes a decrease fact. A focused release
used a map insertion containing `countdown(n - 1)` under `n > 0` and the
assertion `countdown(0) == 0`. Build `74a5f17b…5dd43f46` replayed both
goals with Lean hidden, verified independently and reproduced the lock
and release bytes. Changing the result to 1 blocked release with K0301.
Passing `n` unchanged blocked definition admission with K0207.
The independent printer matched both original statements and the released
digests. Both independent typed readers accepted these two certificates
and the 502 from `amount` and agreed on 256 controls. The
[projection audit](native-proof-soundness.md) rejected ten compiled Rust
mutations, ten changed Lean traversals and thirteen source-shape changes.
All 100 Ukehi tests and 22 selected Kamotsu tests passed.

The [linked countdown](../crates/ukehi/src/countdown/linked.rs) checks
the history measure twice, on validated Core and on the generated
declaration. The compiler emits a branch equation for the reached
`Some` case. Specializing the option guard gives the node's nonnegative
depth and invariant. Splitting on the next link establishes the strict
decrease of `depth_of`. The production definition applies
`Makoto.Termination.embedLast` to that decrease. With `Makoto.V2`
imported by the [audit](../formal/lean/audit/NativeProof/kvstore_decrease.py),
Lean 4.30.0 and `leanchecker` accepted the emitted declarations.
Reversing the comparison or weakening the invariant failed. The
ordinary termination goal still needs its own replayable evidence.

The [map proofs](../formal/lean/audit/NativeProof/StoreView.lean.inc)
use the original statements of `kvstore::{view,restore,replay,origin}#d.refinement.1`.
The observer looks up each ID in the linked goal list. The driver checks its
digest against the reviewed inventory and inserts the complete statement as
the Lean theorem type. The proof for `include_entries` covers the base,
insertion and out-of-domain cases. The resulting view has finite support
and every present key and value contains only bytes. Each restoration
preserves these properties. For an admitted history, every recursive call
remains in the emitted domain and undoing the entire list reaches the
reported origin. Lean and `leanchecker` checked all four statements.
All four remained open in the native 266/340 measurement. The native
checker cannot use these separate Lean proofs as witnesses.

The [history helper proofs](../formal/lean/audit/NativeProof/StorePush.lean.inc)
cover the termination obligation of `replay`, four goals of `next_depth`
and eight of `push_node`. Two check table validity after taking and
replacing the undo head. Native replay used the explicit nonempty result of
`push_node` to prove `kvstore::put#s61.postcondition.3` in a focused run.
The first run proved four of five `push_node` goals. Establishing the
depth comparison on the saved head before assigning the link closed the
open refinement. All eight goals now replay for that item. Assigning
`None` in place of the saved history leaves a nonempty list and preserves
the depth invariant, but opens `kvstore::push_node#s12.postcondition.2`.

The same audit checks [origin preservation](../formal/lean/audit/NativeProof/StoreOrigin.lean.inc)
using the emitted `restore`, `replay`, `view` and `origin` definitions.
When a new history node records the old value and the previous history,
either inserting or removing just that key preserves the origin. Undo
preserves it when the resulting view equals the restored table and the
stack becomes the recorded tail. The replay step requires the exact
emitted domain. A wrong saved value or a change at a second key prevents
restoration of the prior table. These proofs do not show that every
compiled mutation and allocation failure establishes the required premises.

Run the following checks from a frozen tree. The last command measures
native replay separately from statement generation and the interpreter.

```sh
cargo test --locked --offline -p makoto-front --lib kvstore_runs_the_owned_examples
cargo test --locked --offline -p makoto-front --lib string_clone_preserves_utf8
cargo test --locked --offline -p kamotsu --test reviews store_review_covers
cargo test --locked --offline -p kamotsu --test services_std owned_string_
cargo test --locked --offline -p makoto-front --lib owned_spec_projections
cargo test --locked --offline -p ukehi --lib inherent_view
cargo test --locked --offline -p ukehi --lib render::recursive
cargo test --locked --offline -p ukehi --lib countdown::collections_tests
cargo test --locked --offline -p ukehi --lib countdown::linked
cargo test --locked --offline -p kamotsu --test linked_countdown
cargo test --locked --offline -p kamotsu --lib -- native_proof::lower::tests closed_constructor finite_collections guarded_data
cargo test --locked --offline -p kamotsu --test services_acceptance -- kvstore_push_byte_requires_capacity kvstore_copy_bytes_checks_each_prefix kvstore_push_node_keeps_the_previous_history
(cd formal/lean && lake env python3 -B audit/NativeProof/countdown_projection.py --mutations --compiled)
(cd formal/lean && lake build Makoto.V2 Makoto.Proof.Seq Makoto.Proof.Termination &&
  lake env python3 -B audit/NativeProof/text_contracts.py --kvstore &&
  lake env python3 -B audit/NativeProof/kvstore_decrease.py)
python3 -B formal/lean/audit/NativeProof/statement_syntax.py --controls
kamotsu --package std/text proof-coverage --report "$out/text.json"
kamotsu --package examples/0.2/kvstore review
kamotsu --package examples/0.2/kvstore proof-coverage --report "$out/kvstore.json"
```

### Trait contracts and instance dispatch

The [source fixtures](../crates/kamotsu/tests/services_soundness.rs) exercise
non-generic traits on nominal types. With Lean hidden on Apple ARM64, S2-07
replayed 3/4 obligations. Only `reading#d.impl_contract.1` remained open.
Relaxing the implementation's input bound from 10 to 1,000 gave 4/4.
A separate setter promised only an upper bound on its final value. This left
exactly `set#d.impl_contract.2` open even though its body assigned the exact
value. Promising equality closed all four goals. Both corrections passed
independent verification and a clean locked rebuild of the executable, Ofuda,
evidence and lock with frozen compiler `1951baf3…ed90986`. Replacing the first
refinement witness with zero weights and recomputing its digest failed replay.
These were local S0 rehearsals using `--unreviewed`. This executable also
passed both signed Norito regression tests, covering 2,747 and 2,804 goals,
including independent verification, locked rebuilds, rehashed zero weights
and false source edits to the frame offset and text writer.

On frozen build `3fc92e1c…beba20a`, a generic caller used a proved reflexivity
law for an order defined on a record field. The non-strict comparison closed
3/3 goals. The strict comparison closed 2/3 and left the original law open,
even with `ensures true` in the implementation. Adding a precondition restricting
the argument to rank zero instead left an entry assertion open.
The corrected version passed release, independent verification and a clean
locked rebuild. The S2-07 witness mutation and S2-38 dispatch tests also
passed on this build. All eight S2-22 Core digests and the embedded arithmetic
checker's 53,016 canonical Core bytes retained their existing digests.

For the three corrected examples, the independent Lean printer reproduced
all 11 statements and their released goal, evidence and base digests. The
Rust and Lean certificate readers agreed on 134 controls and accepted all
11 released objects. The [audit boundary](native-proof-soundness.md#trait-refinement-under-profile-4)
describes which source-level steps remain trusted.

S2-38a closed 5/6. Only the addition in `near_top<main::Big>` overflowed.
S2-38b returned zero under the interpreter and in the native executable.
The latter has no source obligations. On build `3fc92e1c…beba20a`, ordered
IDs, classes, goal digests and replay results matched the baseline for all
3,672 obligations. This covered the original seven programs (317), the
unpatched three-library export from `libraries/sources.toml` (2,804),
`fees` (151), `settlement` (6) and `split` (394).

The [`sorted` package](../examples/0.2/sorted) now instantiates the algorithms,
specification functions and lemmas at both `u64` and `key::Key`. The
interpreter printed `3` and `1` on separate lines. Unbounded quantifiers in
private proofs still produced unknown checks. Both indices of `slice_swap`
must be in bounds. Its postcondition reads both values from the entry slice,
including when the two indices coincide. Ukehi emitted 484 statements.
Weakening `Key::cmp` changed both `impl_contract` statements and left all
205 generic `u64` statements unchanged. With Lean hidden, the isolated
`Key::cmp` run on build `fd35e166…f17c910` replayed 4/4. The weakened
version replayed 3/4, leaving only `cmp#d.impl_contract.2` open. Deleting
the `le_trans` proof stopped both check and release with E0431.
Full coverage on that build replayed 452/484 with no unadmitted definitions.
Both `binary_search` instances together replayed 72/72, and `insertion_sort`
replayed 111/120. The first open goal,
`sorted::count<key::Key>#d.termination.1`, reported an unsupported sequence
operation. Across the 32 open goals, ten reported binder collisions, eight
unsupported sequence operations, six nested quantifiers, five record or enum
expressions or values and three branch limits.

The [recursive translation](../crates/kamotsu/src/native_proof/recursive.rs)
can now separate a predicate's local quantifier from the copy in its
defining equation after a scope collision. A forced recursive replay of
`forall |i in 0..k| i + 1 <= k` failed on the earlier build and passed
with distinct binders. Removing a witness row failed replay, and changing
`i + 1` to `i + 2` stayed open even with rebound evidence. A follow-up run
of that selector on the ten affected `sorted` goals reached three nested
quantifiers, two branch limits and five record or enum expressions.
All ten remained open. Full coverage on frozen build `6bcde699…6fbfdd1`
confirmed 452/484 with ten unsupported record or enum terms, nine nested
quantifiers, eight sequence operations and five branch limits. The first
open goal was still the termination check on `count<key::Key>`. The
canonical instance ordering changed definition digests relative to the
first build. With that ordering fixed, comparing the inputs before and
after the scope repair gave byte-identical definitions and 484 statements.

On the same frozen build, the positive bound passed a local `--unreviewed`
release, independent verification and a byte-identical locked rebuild of
the executable, Ofuda, evidence and lock. The ordinary portfolio selected
`expanded`. The forced replay test above exercises `recursive`. The
changed bound refused release with K0301. The independent statement
printer matched the released goal, evidence and base digests. The two
certificate readers agreed on 231 controls and accepted the released
certificate.

The independent statement printer matched 22 controls including qualified
instances with type and length arguments, plain and generic inherent views,
seven Rust constructor fixtures and six unbound refusals.

Run these checks from a frozen source tree with its own Cargo target directory.

```sh
cargo test --locked --offline -p makoto-front --lib trait_
cargo test --locked --offline -p makoto-front --lib -- mono::tests derives::tests slice_swap
cargo test --locked --offline -p ukehi --lib equation_and_opened_predicate
cargo test --locked --offline -p kamotsu --lib predicate_equation_retains_its_own_bound_index
cargo test --locked --offline -p kamotsu --test services_acceptance -- sorted_
work=$(mktemp -d)
cp -R examples/0.2/sorted "$work/sorted"
k=$(command -v kamotsu)
(
    export PATH=/usr/bin:/bin ELAN_HOME="$work/no-elan" KAMOTSU_JOBS=2 KAMOTSU_EVIDENCE_CACHE=off
    "$k" --package "$work/sorted" proof-coverage --report "$work/sorted.json"
    "$k" --package "$work/sorted" prove --native-proofs --item 'key::<key::Key as cmp::Ord>::cmp'
)
cargo test --locked --offline -p ukehi --lib trait_refinement
cargo test --locked --offline -p kamotsu --lib std_link_tests
cargo test --release --locked --offline -p kamotsu --test services_soundness -- --include-ignored s2_07 s2_38 trait_
cargo test --release --locked --offline -p kamotsu --test native_proofs trait_executable -- --ignored
cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored
python3 -B formal/lean/audit/NativeProof/statement_syntax.py --controls
python3 -B formal/lean/audit/NativeProof/statement_syntax.py --package "$PKG" --ofuda "$OFUDA"
python3 -B formal/lean/audit/NativeProof/evidence_read.py --ofuda "$OFUDA"
```

For the last two commands set `PKG` to each disposable package and `OFUDA`
to its verified archive. The audit commands require the pinned Lean modules.

### NiuePay compatibility

On 2026-12-13 the revised reconciliation package increased from 816
to 844 obligations. Build `7e367121…22213633` replayed 7,119
obligations under each profile across the 11 libraries. The 22 releases
passed independent verification and byte-identical clean locked rebuilds.
Both profiles produced the same ordered IDs, classes and replay results.
Only `limits` differed in Core. Reproduce with
`python3.12 -B scripts/check-niuepay.py ../niue-payments/niue-makoto --tool target/release/kamotsu --jobs 2`.

On that source, `7e367121` missed the elapsed speed gate at 0.978×
optimized Rust columns. The [release inlining change](../crates/makoto-cgen/benchmarks/reconciliation/README.md#revised-reconciliation-library-on-2026-12-13)
in `7f2d9dfc…24417d4a` preserved the verified Core and reached 1.126×
paired median speedup, winning 100 of 120 trials on Apple ARM64.
The 17,867,493 checks passed on each build. These timings cover the
one-million-receipt kernel. The generated machine code remains outside
the scope of the S0 source certificate.

#### Linked NiuePay batch on 2026-12-13

The [independent ARM64 audit](../formal/native/reconciliation/README.md)
uses the actual timed executable from a second run of `7f2d9dfc`.
The fresh verifier accepted **844/844** obligations with no assumptions.
The three reachable Core bodies account for 574 of them. The linked
function has **182/182 instructions** in the lift, ten entry paths and
47 iteration paths. The Lean model establishes the first refused row,
its uncommitted update and all seven exact prefix sums. It composes
the benchmark's 16 chunk calls. The separate adapter and timed closure
checks cover **77 and 281 instructions** respectively. The closure
extracts all 16 range pairs and checks both result fields at each call.
The elapsed paired medians were 1.137× and 1.128× against Rust columns
in two runs of 120 unfiltered trials each on a heavily loaded host.
The [benchmark notes](../crates/makoto-cgen/benchmarks/reconciliation/README.md#keep-and-check-the-measured-executable)
give the CPU result and clock range.

The [Linux procedure](../crates/makoto-cgen/benchmarks/reconciliation/linux.md)
reused the same emitted C on ARM64 and x86-64. Each guest passed
17,867,493 checks, agreed with both Rust references on every chunk of
the million-row ledger, and detected all 8,208 expected discrepancies
in the altered reference run. Guest times do not enter the speed gate.

Use the matching frozen tool pair in `TOOLS` and Lean 4.30.0 in `LEAN_BIN`.
The input is the revised 844-goal checkout and both output paths must be new.

```sh
python3.12 -B crates/makoto-cgen/benchmarks/reconciliation/run.py \
  ../niue-payments/niue-makoto/money/reconciliation --services --tools "$TOOLS" \
  --archive batch-run --samples 120 --thread-cpu --mutations
python3.12 -OB formal/native/reconciliation/verify.py --archive batch-run \
  --tools "$TOOLS" --lean-bin "$LEAN_BIN" --output batch-check --mutations
```

#### Core and machine agreement for NiuePay on 2026-12-13

The [independent execution check](../formal/native/reconciliation/README.md#from-core-to-instruction-bytes)
now reduces the linked bytes in Lean. The original release closes
**844/844** source goals with zero assumptions. Its three reachable Core
bodies contain **234** executable sites and eight bounds checks. The
interpreter checks all ten entry paths and 47 iteration paths against
the 182 decoded instructions. It also executes 13 faulting instruction
changes and 11 changed programs that return an incorrect result on a
specific input. The [Core controls](../formal/native/reconciliation/core_tests.py)
exercise five unsupported changes and eight semantic counterexamples.

The opt-in [wrapping helper](../crates/makoto-cgen/benchmarks/reconciliation/carry.mkt)
keeps the contract and closes **839/839** source goals with zero assumptions.
The same 825 goals outside `add_wide` retain their identities, dependencies
and goal digests. The helper shares one goal, retires 18 and adds 13.
The release has **230** executable sites, eight bounds checks, 179 linked
words, ten entry paths and 22 iteration paths. Its code uses five pairs
of ADDS and ADCS. LLVM agreed with both Lean decodings, including all
46 and 40 branch destinations respectively. Both primary builds passed
17,867,493 checks with zero mismatches.
The alternate helper also
rejected all 19 source mutations. The [joint proof](../formal/native/reconciliation/Bridge.lean)
compares the common outcomes of both Core programs and both linked batches.
Lean 4.30.0 and leanchecker accepted all 17 joint modules. This remains
a local, unreviewed S0 rehearsal.

On one Apple M1 Ultra the original led Rust columns in six of seven
[workloads](../crates/makoto-cgen/benchmarks/reconciliation/mixes.md#results-on-2026-12-13)
in two runs of 120 pairs per workload. Full-width sums took 1.8700× and
1.8697× Rust's thread CPU time. The alternate helper reduced that ratio to
1.0714×, but lost the primary retail gate with 35/120 elapsed wins.
Keep the original as the retail default. The carry trial ran on a heavily
loaded host. All 2,520 distribution pairs are retained without filtering.
Linux checks above refer to the original kernel only.

Start with the original `batch-run` above. The published measurements use
the archived executable. Pass `--rebuilt` to the original `mixes.py` command
for a fresh relink. Use new output directories for every invocation.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
audit=formal/native/reconciliation
fixture=../niue-payments/niue-makoto/money/reconciliation
python3.12 -OB "$bench/mixes.py" batch-run --out original-mixes --samples 120
python3.12 -OB "$bench/carry.py" batch-run carry-package --mutants "$fixture/rejection/mutants.py"
python3.12 -OB "$bench/run.py" carry-package --tools "$TOOLS" --thread-cpu \
  --archive carry-run --samples 120 --mutations
python3.12 -OB "$bench/mixes.py" carry-run --carry --out carry-mixes --samples 120
python3.12 -OB "$audit/carry_verify.py" --base batch-run --archive carry-run \
  --tools "$TOOLS" --lean-bin "$LEAN_BIN" --output carry-check --mutations
python3.12 -OB "$audit/compare_batches.py" --base batch-run --archive carry-run \
  --tools "$TOOLS" --lean-bin "$LEAN_BIN" --output paired-check
```

[Full reproduction](../formal/native/reconciliation/README.md#comparing-the-two-releases)
also checks the altered receipts and LLVM disassembly. The first open
proof families are correspondence of the Core translator to language
semantics, agreement of the ARM64 subset with an external ISA model,
concrete memory and pointer provenance, the Rust adapter and closure
lifts, and construction of the captured columns. The outer timing loop
and the Linux executables still need separate qualification. No production
goal rule or proof profile changed.

#### Payment validation and byte-backed execution on 2026-12-13

The [payment fixture](../crates/makoto-cgen/benchmarks/reconciliation/payment.md)
specializes the common zero-waiver check. Two deliberate changes to
the diagnostic for an invalid amount passed the initial 898-goal source
contract. The revised postconditions specify error precedence, identify
the exhausted receipt counter and require an actual balance overflow.
The emitted C, object and linked batch instructions stayed byte-identical.
This opt-in library uses the same `7f2d9dfc…24417d4a` compiler pair,
`makoto-linear/4` and unreviewed S0 stage. No production proof rule changed.

The final source verifier accepted 1,162/1,162 obligations with zero open
and zero assumed. There were 14 for `add_wide`, 512 for `record_one` and
366 for `record_batch`. Against the 844-goal original, 399 goals were
unchanged, 315 surviving IDs had a changed goal, class or dependency,
130 IDs disappeared and 448 were added. A clean locked build reproduced
1,165 files including the lock. The native checker rejected 25 changed
sources. Separate inventory and projection checks rejected 23 source
and receipt edits. The regenerated C, object and all 16 Mach-O sections
matched. The whole executable hashes differed on relink. The batch
function digest was
`552280f212008dc3776b6ee8376b908a7703efad72420eb72348055a2b6daf76`
in both executables.

The [execution audit](../formal/native/reconciliation/README.md#payment-validation-and-column-bytes)
compares all six implementations, three Core translations and three
linked ARM64 routines. Lean 4.30.0 and leanchecker accepted all 24 modules.
The new path covers 249 executable Core sites,
eight bounds checks, 187 decoded words, 39 branches, ten entry paths and
20 iteration paths. The wrapper and timed closure still contain 77 and
281 instructions. The input model checks both address additions and
all eight little-endian reads for each wide column. The one-call theorem
allows disjoint local writes. The million-row theorem assumes 16 successful
calls on stable columns. The controls cover nine Core changes, 17 changed
instruction words and 13 changes to the memory models.

The chained million-row benchmark passed 17,867,493 checks and led the
original optimized Rust columns implementation in 81/120 elapsed trials
with median paired speedup 1.1264×. In two runs of 120 pairs per workload
it beat that reference on all seven profiles. The [second Rust
control](../crates/makoto-cgen/benchmarks/reconciliation/matched.rs)
uses the same payment shortcut. See the [paired results](../crates/makoto-cgen/benchmarks/reconciliation/payment.md#results-on-13-december-2026)
for both references. With both implementations using that shortcut, Makoto led on retail,
95% payment, late mismatch and late overflow in both runs. The combined
elapsed gate remains open for balanced, 95% maintenance and carry-heavy
batches. Both Linux ARM64 builds passed 17,867,493 checks and detected
the expected 8,208 wrong results in the changed control.

Use the original and carry runs from the preceding section. Run on new
paths with the matching frozen tools and Lean outside the native tool path.

```sh
python3.12 -OB "$bench/pay.py" --checkout "$fixture" pay-package
python3.12 -OB "$bench/run.py" pay-package --tools "$TOOLS" --thread-cpu \
  --samples 120 --mutations --archive pay-run
python3.12 -OB "$audit/pay_verify.py" --base batch-run --carry carry-run \
  --archive pay-run --tools "$TOOLS" --lean-bin "$LEAN_BIN" --output pay-check
python3.12 -OB "$audit/compare_decode.py" --image pay-run/measure \
  --lean-bin "$LEAN_BIN" --output pay-llvm
python3.12 -OB "$audit/carry_run_tests.py" --pay --base batch-run \
  --archive pay-run --output pay-controls.json
python3.12 -OB "$audit/column_tests.py" --imports pay-check \
  --lean-bin "$LEAN_BIN" --output column-controls
```

The first open proof families are source-to-Core correspondence, agreement
with an external ARM64 instruction model, pointer provenance and byte-level
execution of descriptor, frame and output memory, and the Rust adapter and
closure lifts. Linux checks remain empirical. See the [source audit](native-proof-soundness.md)
and [ARM64 inventory](arm64-qualification-inventory.md) for scope.

#### NiuePay batch capacity on 2026-12-14

The [capacity experiment](../crates/makoto-cgen/benchmarks/reconciliation/capacity.md)
checks the two receipt counters and five high words once per slice. Each
row can increase a counter or high word by at most one. A failed capacity
test selects the checked loop. The source guarantees the same validation
order and totals for the accepted prefix, including on rejection. The
fixture is an opt-in, unreviewed S0 library using the same frozen
`7f2d9dfc…24417d4a` tool pair and `makoto-linear/4`.

Independent replay accepted **1,635/1,635** goals with zero assumptions
and zero open. Of these, 10 were for `has_room`, 14 for `add_room`,
288 for `record_room`, 527 for `record_batch`, 512 for `record_one`
and 14 for `add_wide`. Relative to the payment fixture, 1,052 IDs kept
their classes and dependencies but changed both goal and evidence hashes.
The new inventory retires 110 batch IDs and adds 583 IDs. Two clean
locked rebuilds reproduced 1,638 files each. Regenerated C, object and
all 16 Mach-O sections matched. The relinked whole-file digests differed.
Both linked batch bodies have SHA-256
`8652be63d4cb0b9f010a14bcbb80fa44d3019305fe16099b977f179ab9bedf52`.

The verifier rejected **38** changed programs. The independent checks
rejected 21 projection changes and seven additional archive changes,
including evidence and manifest changed together. A change confined
to the linker's UUID remained admissible. The memory tests accepted
three original modules and rejected 21 edited models. The earlier payment
proof now checks 25 modules including record memory. Its Linux x86-64
run also completed, matching all 35 ARM64 result lines and finding all
8,208 seeded discrepancies.

The [Darwin ARM64 qualification](../formal/native/reconciliation/README.md#batch-capacity)
covers 452 executable Core sites, 16 bounds checks, 290 linked words,
69 branches and two loop heads. Lean 4.30.0 and leanchecker accepted
all 39 modules built from fresh source. The 34-, 37- and 39-module
runs agreed on every shared Lean source and dependency report.
Interpreter reduction covers 13 fast
and 20 checked row paths. The proof checks first refusal and prefix
accounting, including low-word carries. The record model covers all
96 bytes and preservation of disjoint input columns over 16 calls.
The [trace](../formal/native/reconciliation/RoomTrace.lean) connects the
actual returning CPU to the six paired caller stores or the invalid-shape
bypass. [Ledger completion](../formal/native/reconciliation/RoomLedger.lean)
constructs all 16 successful executions from any million valid rows in
the initialized and separated column model, starting with zero totals.
Success and the bounds on the sums are derived.

For the capacity variant, both Linux AArch64 and x86-64 guests passed
17,867,493 checks and detected the 8,208 seeded discrepancies. All 35
result lines agreed. All seven exported functions matched each target's
C object in both programs. The respective batch bodies were 1,228 and
1,687 bytes. The [offline reader](../crates/makoto-cgen/benchmarks/reconciliation/room_linux.py)
checks the two retained runs without executing a guest binary.

The chained million-row experiment passed 17,867,493 checks, with a
median paired speedup of 1.2875× over the original optimized Rust columns
on one M1 Ultra (71/120 elapsed wins). Across two runs of 120 pairs per
workload, the elapsed gate passed on seven workloads against that Rust
reference, six after matching payment validation and five with both
optimizations in Rust. The [5,040 pairs](../crates/makoto-cgen/benchmarks/reconciliation/capacity.md#results-on-14-december-2026)
include the late-overflow losses and the split maintenance result.
With both optimizations in the chained Rust implementation, the median
paired speedups were 1.0207× (94/120 wins) and 1.0186× (93/120 wins).
The host was heavily loaded. The joint performance gate remains open.

Use the preceding three archives, matching tools and new output paths.
Keep Lean outside the native tool path. Only the maintainer checks need
the separate `LEAN_BIN`.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
audit=formal/native/reconciliation
fixture=../niue-payments/niue-makoto/money/reconciliation
python3.12 -OB "$bench/room.py" --checkout "$fixture" room-package
python3.12 -OB "$bench/run.py" room-package --tools "$TOOLS" --thread-cpu \
  --samples 120 --mutations --archive room-run
python3.12 -OB "$audit/room_run.py" --archive room-run --tools "$TOOLS" \
  --base batch-run --payment pay-run --output replay.json
python3.12 -OB "$audit/room_tests.py" --archive room-run --tools "$TOOLS" \
  --base batch-run --payment pay-run --output projection-controls.json
python3.12 -OB "$audit/input_tests.py" --archive room-run --tools "$TOOLS" \
  --base batch-run --carry carry-run --payment pay-run
python3.12 -OB "$audit/room_verify.py" --archive room-run --tools "$TOOLS" \
  --base batch-run --carry carry-run --payment pay-run \
  --lean-bin "$LEAN_BIN" --output room-proof
python3.12 -OB "$audit/column_tests.py" --imports room-proof \
  --lean-bin "$LEAN_BIN" --output memory-controls
python3.12 -OB "$bench/room_controls.py" room-run --room --out edges
python3.12 -OB "$bench/room_chain.py" room-run --out chain
python3.12 -OB "$bench/room_chain.py" room-run --replay chain --require-faster
python3.12 -OB "$audit/chain_tests.py" room-run chain
```

To [check the retained results](../formal/native/reconciliation/room_archive.py)
offline, use `python3.12 -OB "$audit/room_archive.py" --archive target/services-02/7f2d9dfc-room`.
This checks archived inputs and recomputes the observations. Use the
fresh checks above for the source certificates and Lean proofs.

First open proof families include source-to-Core correspondence,
agreement with an external ARM64 instruction model, untagged descriptor
and stack accesses, pointer provenance, and the Rust adapter and
closure lifts. Linux tests and timings remain empirical. See the
[source audit](native-proof-soundness.md) and [ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay reservation proofs on 2026-12-16

The [reservation proofs](../formal/native/reconciliation/README.md#reservation-proofs-for-the-bounded-caller)
derive the earlier opening and partial cleanup conditions for the
`7f2d9dfc` Apple ARM64 relink. The first null return stops subsequent
requests and releases exactly the acquired prefix. The modeled caller
reloads both error words and selects the error branch before
batch processing. Empty input skips allocation. On success the
192-byte header copy establishes the opening condition used in the
million-row proof.

The extension adds 20 modules and 100 dependency reports to the
previously verified 577 files. The combined comparison covers 638
files, 208 modules and 838 reports. Controls reject 31 altered
proofs, eight changes to code or addresses, four invalid build
setups, two changed reports and seven malformed dependency logs.
The separate native release still proves 1,796 of 1,796 goals with
no open or assumed entries and matches 1,799 locked files.

Use the [lifetime commands](#niuepay-bounded-column-destruction-on-2026-12-16)
to rebuild `fresh-proof` from trusted sources with Lean 4.30.0.
Keep `v` set to the extracted `7f2d9dfc-delta-lifetime` directory.

```sh
audit=formal/native/reconciliation
obs="$v/bridge/push/refill/boundary/observed"
python3.12 -OB "$audit/acquire_tests.py" --lifetime "$v" --observed "$obs"
python3.12 -OB "$audit/acquire_verify.py" --lifetime "$v" --base fresh-proof \
  --observed "$obs" --lean-bin "$LEAN_BIN" --output fresh-acquire --jobs 4
python3.12 -OB "$audit/acquire_controls.py" --lifetime "$v" --observed "$obs" \
  --rebuilt fresh-acquire --lean-bin "$LEAN_BIN" --jobs 3
```

First open proof families include the full nested helper execution,
ownership and provenance of allocator results, the physical producer
and bookkeeping reloads, and independent ISA correspondence. The
model requires 1,200 stack bytes plus external callees. This local
S0 check leaves source proof rules, signed Norito coverage and
timing results unchanged. See the [source audit](native-proof-soundness.md)
and [ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay reservation paths on 2026-12-16

The [reservation replay](../formal/native/reconciliation/README.md#reservation-from-entry-to-the-caller-branch)
checks the input states previously assumed at success and partial
failure in the `7f2d9dfc` Apple ARM64 relink. It uses affine values
over three intervals of unsigned input length and fixed synthetic
allocation addresses. Each positive interval covers success and
eight possible first null returns. All 19 paths return from reservation
with the caller's register saves and opening ledger intact.
The model checks all 193 `scratch` instructions and visits 327 of
379 positions in scope across five functions. The deepest modeled
call uses 1,200 bytes below entry SP before external allocator use.

The allocation observer agrees at equal capacity on 32 failures and
17 successful reservations. Three invalid widths are excluded.
The controls reject 41 instruction edits and 256 nonuniform
comparisons. All 127 sampled singleton runs match their interval
traces and byte counts. Use a trusted checkout and Python 3.12 with
`v` set to the extracted `7f2d9dfc-delta-lifetime` directory.

```sh
audit=formal/native/reconciliation
obs="$v/bridge/push/refill/boundary/observed"
python3.12 -OB "$audit/reservation_replay.py" --observed "$obs" --controls \
  --output reservation.json
python3.12 -OB "$audit/reservation_tests.py" --observed "$obs"
```

For a fresh comparison add `--fresh fresh-observed` to the replay
command after the [relink step](#niuepay-bounded-column-destruction-on-2026-12-16).
First open proof families include a Lean derivation of the headers
and error payload under a general allocation contract, the physical
producer and bookkeeping reloads, and independent ISA correspondence.
This executable audit leaves the 188-module proof count and the
native source certificate unchanged. See the [source audit](native-proof-soundness.md)
and [ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay bounded column destruction on 2026-12-16

The [destruction proof](../formal/native/reconciliation/README.md#bounded-column-destruction)
follows the 41-word `Columns` destructor of the `7f2d9dfc` Apple
ARM64 relink. It derives the earlier `Bridge.Released` condition
from the post-loop headers and a contract for `_free`. Both success
and ledger refusal issue exactly one request per nonzero capacity
in column order. For a separate output the final stores preserve
the modeled post-cleanup bytes in every former allocation. From
an assumed valid partial reservation of zero through seven columns,
cleanup requests just that prefix and the caller reloads the
sentinel and both error words with its ledger unchanged.

The instruction model checks 256 masks at each of four call sites,
including synthetic landing-pad entries. All 41 words are visited
across the 1,024 runs. A separate Rust observer checks 5,248
releases in 1,296 drops, including 2,176 at length zero. Controls
reject 2,432 bit changes, 123 other image and execution changes,
61 altered Lean claims and seven malformed dependency logs.
The independent transcript tests reject 36,741 event changes and
208 batch changes.

Twenty-two new modules add 96 dependency reports. Compare 577 proof
files including all 510 inherited files, for 188 modules and 738
reports with Lean 4.30.0 and `leanchecker`. The frozen native release
separately proves 1,796 of 1,796 source goals with no assumed or
open entries. Its locked rebuild matches 1,799 files.

Set `v` to the extracted `7f2d9dfc-delta-lifetime` directory. Use a
trusted checkout, matching Apple ARM64 Rust, LLVM and Python 3.12,
Lean binaries in `LEAN_BIN`, frozen native release tools in `TOOLS`
and fresh output paths.

```sh
audit=formal/native/reconciliation
prior="$v/bridge"
base="$prior/push/refill/boundary/projection/seeded/capture/stack/caller/arm/validation"
python3.12 -OB "$audit/lifetime_archive.py" --archive "$v"
python3.12 -OB "$audit/lifetime_tests.py" --archive "$v"
python3.12 -OB "$audit/boundary_probe.py" --run "$base/delta-run" --output fresh-observed
python3.12 -OB "$audit/refill_probe.py" --image fresh-observed/project \
  --output fresh-generator.json --controls
python3.12 -OB "$audit/push_probe.py" --image fresh-observed/project \
  --output fresh-push.json --refill fresh-generator.json --controls
python3.12 -OB "$audit/bridge_image.py" --image fresh-observed/project --controls
python3.12 -OB "$audit/bridge_probe.py" --run "$base/delta-run" --output fresh-bridge.json --controls
python3.12 -OB "$audit/lifetime_image.py" --image fresh-observed/project --controls
python3.12 -OB "$audit/lifetime_probe.py" --run "$base/delta-run" --output fresh-drops.json --controls
python3.12 -OB "$audit/lifetime_verify.py" --archive "$prior" --image fresh-observed/project \
  --lean-bin "$LEAN_BIN" --output fresh-proof --jobs 4
python3.12 -OB "$audit/lifetime_controls.py" --archive "$v" \
  --rebuilt fresh-proof --lean-bin "$LEAN_BIN" --jobs 3
python3.12 -OB "$audit/lifetime_archive.py" --archive "$v" --rebuilt fresh-proof \
  --observed fresh-observed --generator fresh-generator.json --replay fresh-push.json \
  --compiled fresh-bridge.json --drops fresh-drops.json
python3.12 -OB "$audit/delta_run.py" --archive "$base" --tools "$TOOLS" --output native-replay.json
```

The first open proofs must derive reservation success and partial
failure states from the grow calls, including the error payload,
and connect the generator cache, receipt slot and bookkeeping
reloads to the physical caller. Allow 1,088 bytes below aligned
entry SP for the failure path plus external callees. The proof
assumes ownership, provenance, separate writable output and the
external deallocator contract. Loader execution, panic and
unwinding, compiler correspondence and independent ISA semantics
remain open. This local S0 relink adds no timings or signed Norito
entries. See the [source audit](native-proof-soundness.md) and
[ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay shared memory across bounded calls on 2026-12-16

The [shared-memory proof](../formal/native/reconciliation/README.md#shared-memory-across-bounded-calls)
follows sequential column stores through the adapter, Makoto batch
and return in the `7f2d9dfc` Apple ARM64 relink. It feeds the updated
ledger and buffers into the next batch. For the million-row retail
case the successful path delivers all twelve tuple words and
restores the saved registers, SP and return address, subject to
the allocation, reservation and destructor assumptions below.

Reassembly now covers 290 of 290 distinct caller positions. The
last 42 words include transfers to panic handlers and the unwinder.
Handler execution remains open. A separate compiled harness checks
328,115,250 reserved bytes including 108,950 spare bytes over 352
adapter calls. The adapter rejects 13 invalid requests before
entering the kernel. The other 339 calls reach Makoto.
All 117 unchanged refusals repeat from the committed count without
committing another row. All 35 successful ranges agree with their
two-part runs. Controls reject 61 caller changes, 13,792 adapter
and kernel bit changes, 2,280 continuation edits, 1,320 transcript
changes and 36 altered Lean goals.

Seventeen new modules add 75 dependency reports. Compare 510 proof
files, including all 458 inherited files, for 166 modules and
642 reports with Lean 4.30.0 and `leanchecker`. The frozen native
release separately proves 1,796 of 1,796 source goals with no
assumed or open entries. Its locked rebuild matches 1,799 files.

Set `v` to the extracted `7f2d9dfc-delta-bridge` directory. Use a
trusted checkout, matching Apple ARM64 tools, LLVM, Python 3.12,
Lean binaries in `LEAN_BIN`, frozen release tools in `TOOLS` and
fresh output paths.

```sh
audit=formal/native/reconciliation
prior="$v/push"
base="$prior/refill/boundary/projection/seeded/capture/stack/caller/arm/validation"
python3.12 -OB "$audit/bridge_archive.py" --archive "$v"
python3.12 -OB "$audit/bridge_tests.py" --archive "$v"
python3.12 -OB "$audit/boundary_probe.py" --run "$base/delta-run" --output fresh-observed
python3.12 -OB "$audit/refill_probe.py" --image fresh-observed/project \
  --output fresh-generator.json --controls
python3.12 -OB "$audit/push_probe.py" --image fresh-observed/project \
  --output fresh-push.json --refill fresh-generator.json --controls
python3.12 -OB "$audit/bridge_image.py" --image fresh-observed/project --controls
python3.12 -OB "$audit/bridge_probe.py" --run "$base/delta-run" --output fresh-bridge.json --controls
python3.12 -OB "$audit/bridge_verify.py" --archive "$prior" --image fresh-observed/project \
  --lean-bin "$LEAN_BIN" --output fresh-proof --jobs 4
python3.12 -OB "$audit/bridge_controls.py" --archive "$v" \
  --rebuilt fresh-proof --lean-bin "$LEAN_BIN" --jobs 3
python3.12 -OB "$audit/bridge_archive.py" --archive "$v" --rebuilt fresh-proof \
  --observed fresh-observed --generator fresh-generator.json --replay fresh-push.json \
  --compiled fresh-bridge.json
python3.12 -OB "$audit/delta_run.py" --archive "$base" --tools "$TOOLS" --output native-replay.json
```

The [destruction follow-up](#niuepay-bounded-column-destruction-on-2026-12-16)
checks cleanup under an external deallocator contract. Open proof
families include reservation, ownership, pointer provenance and
the connection from the relative generator cache, receipt slot and
scalar control model to one physical caller execution. Growth, panic and unwinding,
compiler correspondence and independent ISA semantics remain open.
This local S0 relink adds no timings or signed Norito entries.
See the [source audit](native-proof-soundness.md) and
[ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay bounded column stores on 2026-12-16

The [store proof](../formal/native/reconciliation/README.md#bounded-column-stores)
connects the reused receipt slot to the bytes consumed by the
Makoto batch in the `7f2d9dfc` Apple ARM64 relink. It reassembles
all 143 helper words and brings caller coverage to 213 distinct
positions out of 290. It checks the 192-byte header copy, clears,
receipt field decisions, indexed stores and length updates. With
valid storage and sufficient capacity, the batch loop reads back
the generated rows and matches the committed prefix and read-ahead
of the scalar caller. At a first full column the model records the
earlier writes and stops before allocator execution.

The interpreter checks 105,203,052 helper instructions per scratch
pattern on one million retail rows. All 50,000,000 live bytes agree
with the generator replay. Four boundary inputs add 196,606 rows
per pattern. The 160 synthetic returns and 80 growth stops cover
131 distinct helper words. Twelve post-growth words remain unexecuted.
Controls reject 4,576 one-bit edits, 25 structural changes, 42 altered
executions, 22 edited report fields, 55 changed comparisons, five
incorrect inputs, 286 visit changes and twelve changed Lean goals.

The frozen native release proves 1,796 of 1,796 goals with zero
assumed and zero open. The locked rebuild matches 1,799 files.
Twelve new Lean modules add 41 dependency reports. Compare 458
proof files, including all 421 inherited files, for 149 modules
and 567 dependency reports with Lean 4.30.0 and `leanchecker`.

Set `v` to the extracted `7f2d9dfc-delta-push` directory. Use a
trusted checkout with matching Apple ARM64 tools, LLVM, Lean
binaries in `LEAN_BIN`, frozen release tools in `TOOLS` and fresh
output paths.

```sh
audit=formal/native/reconciliation
prior="$v/refill"
base="$prior/boundary/projection/seeded/capture/stack/caller/arm/validation"
python3.12 -OB "$audit/push_archive.py" --archive "$v"
python3.12 -OB "$audit/push_tests.py" --archive "$v"
python3.12 -OB "$audit/boundary_probe.py" --run "$base/delta-run" --output fresh-observed
python3.12 -OB "$audit/refill_probe.py" --image fresh-observed/project \
  --output fresh-generator.json --controls
python3.12 -OB "$audit/push_image.py" --image fresh-observed/project --controls
python3.12 -OB "$audit/push_probe.py" --image fresh-observed/project \
  --output fresh-push.json --refill fresh-generator.json --controls
python3.12 -OB "$audit/push_verify.py" --archive "$prior" --image fresh-observed/project \
  --lean-bin "$LEAN_BIN" --output fresh-proof --jobs 4
python3.12 -OB "$audit/push_controls.py" --archive "$v" \
  --rebuilt fresh-proof --lean-bin "$LEAN_BIN"
python3.12 -OB "$audit/push_archive.py" --archive "$v" --rebuilt fresh-proof \
  --observed fresh-observed --generator fresh-generator.json --replay fresh-push.json
python3.12 -OB "$audit/delta_run.py" --archive "$base" --tools "$TOOLS" --output native-replay.json
```

The [shared-memory follow-up](#niuepay-shared-memory-across-bounded-calls-on-2026-12-16)
checks preservation across the adapter. Open families include
reservation, the remaining Rust control flow, allocation and
pointer provenance, compiler correspondence and independent ISA
semantics. This local S0 relink adds no timings or signed Norito
entries. See the
[source audit](native-proof-soundness.md) and [ARM64 inventory](arm64-qualification-inventory.md).


#### NiuePay bounded receipt generation on 2026-12-16

The [bounded generator audit](../formal/native/reconciliation/README.md#bounded-receipt-generator)
checks both previously pinned ranges of the `7f2d9dfc` Apple ARM64
relink. It reassembles 29 setup and 84 loop instructions and binds
twelve constant lanes. The proof covers the generator arithmetic,
optional fourth draw, tariff bounds, zero-divisor exclusion, both
byte layouts and projection from a reused 160-byte slot. For arbitrary
seeds and representable lengths the caller reads to the end of the
batch containing the first refusal. The committed prefix can be
shorter. The proved internal seed follows the producer's stopping
point. A retry must start at the committed prefix.

The separate interpreter checks 42,340,245 instructions for each
of two initial scratch patterns on the retail input. Its 3,020,062
draws, state sequence, all 50 million live column bytes and seven
totals agree with earlier observations. Four boundary cases add
196,606 rows per pattern. Controls reject 3,616 code and 768 data
bit changes, 20 structural changes, 25 altered executions, 18 edited
fields, 13 comparison changes and five altered Lean theorems.

The frozen native replay proves 1,796 of 1,796 goals with zero
assumed and zero open. The locked rebuild matches 1,799 files.
Nine new modules add 35 dependency reports, bringing the independent
Lean 4.30.0 and `leanchecker` build to 137 modules and 526 reports.
Compare 421 proof files, including all 393 inherited files.

Set `v` to the extracted `7f2d9dfc-delta-refill` directory. Use a
trusted checkout with matching Apple ARM64 tools, LLVM, Lean
binaries in `LEAN_BIN`, frozen release tools in `TOOLS` and fresh
output paths.

```sh
audit=formal/native/reconciliation
prior="$v/boundary"
base="$prior/projection/seeded/capture/stack/caller/arm/validation"
python3.12 -OB "$audit/refill_archive.py" --archive "$v"
python3.12 -OB "$audit/refill_tests.py" --archive "$v"
python3.12 -OB "$audit/boundary_probe.py" --run "$base/delta-run" --output fresh-observed
python3.12 -OB "$audit/refill_image.py" --image fresh-observed/project --controls
python3.12 -OB "$audit/refill_probe.py" --image fresh-observed/project \
  --output fresh-replay.json --controls
python3.12 -OB "$audit/refill_verify.py" --archive "$prior" --image fresh-observed/project \
  --lean-bin "$LEAN_BIN" --output fresh-proof --jobs 4
python3.12 -OB "$audit/refill_controls.py" --archive "$v" \
  --rebuilt fresh-proof --lean-bin "$LEAN_BIN"
python3.12 -OB "$audit/refill_archive.py" --archive "$v" \
  --rebuilt fresh-proof --observed fresh-observed --replay fresh-replay.json
python3.12 -OB "$audit/delta_run.py" --archive "$base" --tools "$TOOLS" --output native-replay.json
```

The [store follow-up](#niuepay-bounded-column-stores-on-2026-12-16)
checks the push and live header updates. Open families include
preservation across reservation and the adapter,
allocation and pointer provenance, full compiler correspondence and
independent ISA semantics. These generator words belong to a relink.
No new timings or signed Norito entries result. See the
[source audit](native-proof-soundness.md) and [ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay bounded caller controls on 2026-12-15

The [ARM64 caller audit](../formal/native/reconciliation/README.md#relinked-bounded-caller)
covers a fresh Apple ARM64 link of the `7f2d9dfc` bounded caller.
The Makoto batch has the same 354 words as the measured kernel.
The 77-word Rust adapter differs only at BL word 71. The release
gate remains 1,796 of 1,796 proved, zero assumed and zero open.
Six new modules add 29 dependency reports. The combined Lean 4.30.0
and `leanchecker` build covers 128 modules and 491 reports. Compare
393 proof files, including 374 inherited files.

The scalar model uses 74 reassembled control words. It covers the
reservation limit, bounded countdown, global committed prefix,
read-ahead and status checks. The relocated adapter proof checks
the descriptor lengths and return under its register and memory
assumptions. The timed caller asserts success. The separate retry
exercise starts at the first refused row. A retry with fresh storage
and any valid width returns the same refusal at offset zero, given
successful allocation and the same input and ledger.

The instrumented process checks 52 cases. All 32 null returns preserve
the ledger, read no receipts and release every preceding allocation.
The peak requested payload is 3,276,750 bytes. The fresh observation
covers 50 million live bytes, 262 cases and 229 retries. Four changed
proofs fail at the intended theorem. Three instruction readers reject
47,264 single-bit changes, including edits in byte-pinned regions.
The binding and observation readers reject 47 further edits.
No new speed measurements enter this qualification.

Set `v` to the extracted `7f2d9dfc-delta-boundary` directory. Run
from a trusted checkout using fresh output paths, the matching
Apple ARM64 tools, Lean 4.30.0 and LLVM. Keep the pinned native
compiler and verifier in `TOOLS`.

```sh
audit=formal/native/reconciliation
prior="$v/projection"
base="$prior/seeded/capture/stack/caller/arm/validation"
python3.12 -OB "$audit/boundary_archive.py" --archive "$v"
python3.12 -OB "$audit/boundary_tests.py" --archive "$v"
python3.12 -OB "$audit/boundary_probe.py" --run "$base/delta-run" --output fresh-observed
python3.12 -OB "$audit/boundary_verify.py" --archive "$prior" --image fresh-observed/project \
  --output fresh-proof --lean-bin "$LEAN_BIN" --jobs 4
python3.12 -OB "$audit/boundary_controls.py" --archive "$v" \
  --rebuilt fresh-proof --lean-bin "$LEAN_BIN"
python3.12 -OB "$audit/boundary_archive.py" --archive "$v" \
  --rebuilt fresh-proof --observed fresh-observed
python3.12 -OB "$audit/delta_run.py" --archive "$base" --tools "$TOOLS" --output native-replay.json
```

The [generator follow-up](#niuepay-bounded-receipt-generation-on-2026-12-16)
addresses both generator ranges. Open families include header mutation
and call preservation across the whole Rust control flow,
allocator semantics, pointer provenance and agreement with an
independent ISA model. Keep the earlier timing comparisons separate
from this relink. See the [source audit](native-proof-soundness.md)
and [ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay bounded projection on 2026-12-15

The [optional caller](../crates/makoto-cgen/benchmarks/reconciliation/projection.md)
applies the frozen `7f2d9dfc` Makoto batch directly to reusable columns
on Apple ARM64. The source gate remains 1,796 of 1,796 proved, zero
assumed and zero open. The [proof extension](../formal/native/reconciliation/README.md#bounded-receipt-projection)
adds eight modules and 39 dependency reports. The combined Lean 4.30.0
and `leanchecker` qualification has 122 modules, 462 reports and 374
files, including the 349 inherited files.

For arbitrary opening totals, valid widths, representable input lengths
and successful reservations, the model decodes the reusable columns
and returns the exact serial prefix, first status and seven sums.
The producer can read to the end of the first failing batch. Retrying
the refused suffix immediately returns the same error with no change
to totals. The proof connects the linked seed to the original result.
It makes no erasure claim about the old values outside a live slice.

The independent execution check covers 50 million live bytes, 262
ledger cases, 229 retries, eight failed reservations and a first-row
refusal with a maximum caller length. Controls include five targeted
Lean failures, six changed callers and 16 altered study inputs.
For one million generated retail receipts, reserved vector payload
fell from 212,428,800 to 3,276,750 bytes. The 40-block crossover gave
a 2.3604× median paired thread CPU speedup over the original Makoto
caller and 2.3215× for the same change in Rust. The bounded Rust/Makoto
ratio was 1.0051× with a pointwise interval of 0.9707–1.0217×. Elapsed
time exceeded twice the thread CPU time in 95 of 160 trials. Keep these
caller timings separate from the 26,280 earlier kernel comparisons.

Set `v` to the extracted `7f2d9dfc-delta-projection`. Use trusted local
sources, fresh output paths, Lean 4.30.0 with `leanchecker`, LLVM and
the pinned Apple ARM64 toolchain. Supply the matching frozen Makoto
tools in `TOOLS` for native replay.

```sh
audit=formal/native/reconciliation
bench=crates/makoto-cgen/benchmarks/reconciliation
base="$v/seeded/capture/stack/caller/arm/validation"
python3.12 -OB "$audit/projection_archive.py" --archive "$v"
python3.12 -OB "$bench/projection_stats_test.py"
python3.12 -OB "$bench/projection_cases.py" --run "$base/delta-run" --study "$v/study"
python3.12 -OB "$bench/projection.py" --run "$base/delta-run" --observe fresh-observation.json
python3.12 -OB "$audit/projection_verify.py" --archive "$v/seeded" \
  --lean-bin "$LEAN_BIN" --output fresh-projection --jobs 4
python3.12 -OB "$audit/projection_controls.py" --archive "$v" \
  --rebuilt fresh-projection --lean-bin "$LEAN_BIN"
python3.12 -OB "$audit/projection_archive.py" --archive "$v" \
  --rebuilt fresh-projection --observed fresh-observation.json
python3.12 -OB "$audit/delta_run.py" --archive "$base" --tools "$TOOLS" --output native-replay.json
```

First open proof families include Rust source and new linked caller
correspondence, allocation and pointer provenance, preservation across
unmodeled calls, and instruction semantics against an independent ISA
model. Repeat the measurements on an isolated host and on native Linux.
See the [source audit](native-proof-soundness.md) and
[ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay linked receipt generator on 2026-12-15

The [generator proof](../formal/native/reconciliation/README.md#linked-receipt-generator)
extends the opt-in deferred benchmark on the frozen Apple ARM64 image
at `7f2d9dfc`. The native source result remains 1,796 of 1,796 proved
with zero assumed and zero open. This additional Lean 4.30.0 and
`leanchecker` audit adds 16 modules and 47 dependency reports for a
total of 114 modules and 423 reports. The 300 earlier proof files
rebuild identically. There are 349 files in the new proof directory.

The [image check](../formal/native/reconciliation/SeedImage.lean.in)
reassembles the 133 instructions and checks six constant lanes. The
[loop proof](../formal/native/reconciliation/SeedLoop.lean) relates
arbitrary incoming generator words to the receipt stream. The
[linked execution](../formal/native/reconciliation/SeedDriver.lean)
uses the actual fixed seed and one million iterations. It starts after
successful allocation and preserves the generated 160 MB through normal
return. The [two-run proof](../formal/native/reconciliation/SeedIsolation.lean)
shows that all seven totals are independent of initial scratch and old
memory. The first absent timestamp still contains the initial scratch
word at offset 176. Raw receipt bytes must stay private.

A separate interpreter executed 60,340,253 modeled instructions.
The independent reference agreed on every receipt byte, all one million
post-receipt generator states, the instruction counts and final scratch.
It counted 800,218 payments, 199,782 maintenance receipts, 20,062
waivers and 3,020,062 draws. The reader rejected 4,256 single-bit code
changes and 384 single-bit constant changes. Controls also cover 25
proof reader changes, 16 image changes, 19 report changes, 17 altered
executions and four targeted failures in Lean.

Set `v` to the extracted `7f2d9dfc-delta-seeded`. Use a trusted checkout,
Lean 4.30.0 with `leanchecker`, LLVM, rustc and fresh output paths.

```sh
audit=formal/native/reconciliation
run="$v/capture/stack/caller/arm/validation/delta-run"
python3.12 -OB "$audit/seed_archive.py" --archive "$v"
python3.12 -OB "$audit/seed_tests.py" --archive "$v"
python3.12 -OB "$audit/seed_probe.py" --run "$run" --report "$v/probe.json" --independent --controls
python3.12 -OB "$audit/seed_probe.py" --run "$run" --output new-seed.json
python3.12 -OB "$audit/seed_verify.py" --archive "$v/capture" \
  --lean-bin "$LEAN_BIN" --output fresh-seed --jobs 4
python3.12 -OB "$audit/seed_archive.py" --archive "$v" --rebuilt fresh-seed --observed new-seed.json
python3.12 -OB "$audit/seed_tests.py" --archive "$v" --rebuilt fresh-seed --lean-bin "$LEAN_BIN"
```

First open proof families include agreement with an external ARM64
model, the scratch projection and pointer provenance, allocator and
relocation behavior, and preservation across intervening calls. Timing
independence, native Linux comparisons and whole-service behavior remain
open. No timing samples or source proof changes are part of this audit.
See the [soundness audit](native-proof-soundness.md) and
[ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay receipt construction on 2026-12-15

The [driver proof](../formal/native/reconciliation/README.md#receipt-array-to-closure)
extends the opt-in Apple ARM64 deferred path at frozen revision
`7f2d9dfc`. The native S0 gate remains 1,796 of 1,796 proved, zero
assumed and zero open. This work changes neither the native proof
profile nor the timed executable. The separate Lean 4.30.0 and
`leanchecker` audit adds 20 modules and 86 dependency reports for
98 modules and 376 reports in total. All 239 previous proof files
rebuild identically. The combined proof directory contains 300 files.

The [seeded proof](../formal/native/reconciliation/CaptureInitialized.lean)
constructs the input bytes for one million receipts for every 64-bit
seed. With [one edit](../formal/native/reconciliation/CaptureFault.lean)
from any of the thirteen benchmark classes at any position, execution
reaches the assertion with the exact index, status and seven sums of
the original prefix. The generator fixes the account and revision.
On other valid payments, two edits can leave the receipt unchanged.

The model reads one million original receipts, builds the eight
vectors, copies the 192-byte header and resolves the selected closure
through its vtable. Normal execution returns the seven totals exactly
when all original receipts are valid. Otherwise the prefix determines
the first invalid receipt, its status and the assertion arguments.
Retrying that receipt leaves the totals unchanged. A separate 160 MB
input allocation is preserved on either exit in the model.

The instruction reader rejects all 8,288 single-bit edits to 259 words.
The controls reject 40 further changes to the reader inputs and proof
evidence and 38 to the probe inputs and results. Seven source edits
also fail the targeted proofs in Lean. Two fresh Rust and C
probes agree byte for byte. Checks cover the 50 million live column
bytes, 61 growth checkpoints, 576 edge cases and 12 refusal and retry
pairs at and around chunk boundaries and at the final receipt.
A separate run checks all 26 combinations of defect and original
kind plus two valid payments unchanged by their edits.

Set `v` to the extracted `7f2d9dfc-delta-capture`. From a trusted checkout
use new output paths for the fresh builds. The proof needs Lean 4.30.0,
`leanchecker` and LLVM. The probe needs the measured Apple ARM64 tools.

```sh
audit=formal/native/reconciliation
run="$v/stack/caller/arm/validation/delta-run"
python3.12 -OB "$audit/capture_archive.py" --archive "$v"
python3.12 -OB "$audit/capture_tests.py" --archive "$v"
python3.12 -OB "$audit/capture_probe.py" --run "$run" --report "$v/probe.json" --independent --controls
python3.12 -OB "$audit/capture_probe.py" --run "$run" --output new-probe.json
python3.12 -OB "$audit/capture_verify.py" --archive "$v/stack" \
  --lean-bin "$LEAN_BIN" --output fresh-capture --jobs 4
python3.12 -OB "$audit/capture_archive.py" --archive "$v" --rebuilt fresh-capture --observed new-probe.json
python3.12 -OB "$audit/capture_tests.py" --archive "$v" --rebuilt fresh-capture --lean-bin "$LEAN_BIN"
```

The first open proof families are correspondence of the generator
model to the compiled draws and stores, successful allocation and
relocation, preservation across intervening calls, and agreement of
the trusted instruction semantics with a hardware model. The Linux measurements and service behavior
remain open. See the [soundness audit](native-proof-soundness.md)
and [ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay deferred stack on 2026-12-15

The [stack proof](../formal/native/reconciliation/README.md#deferred-stack-bytes)
extends the opt-in Apple ARM64 caller at frozen revision `7f2d9dfc`.
The native S0 source gate remains 1,796 proved, zero assumed and
zero open. The separate Lean 4.30.0 and `leanchecker` qualification
covers 78 modules and 290 dependency reports. The 187 files from
the earlier caller proof rebuild identically.

The 144-byte batch frame now uses the same byte memory as the
160-byte adapter and 176-byte closure. This covers all 35 SP-related
instructions in the batch. At return each x19 through x30 agrees with
its final eight-byte slot. No branch skips a paired restore. The
adapter reloads its own saved FP and LR from the resulting memory.
The proof includes the unchanged x22 through x28 and carried x21
on all 16 calls. It preserves the seven-sum result and first-refusal
theorems under the existing input and ABI premises. Changing a byte
of a checked word breaks agreement with its fixed expected value.
These checks run in the interpreter during qualification.

The [fourth measurement](../crates/makoto-cgen/benchmarks/reconciliation/delta.md#fourth-measurement)
adds 7,440 pairs for 26,280 distinct pairs overall. Makoto passed
28/31 elapsed gates against matched Rust and 30/31 against per-row
Rust. Both matched chains had adjusted intervals above parity. All
15 additional matched seed intervals included parity on elapsed time.
The host was heavily loaded during those trials. Keep this variant
opt-in.

The [receipt extension](#niuepay-receipt-construction-on-2026-12-15)
derives the capture and vector backing from readable receipt fields.
Validating the tagged instruction, flag and register semantics
against a hardware model remains open. The Mach-O
reader, compiler translations and ABI mapping remain trusted. The
assertion handler, native Linux timings and end-to-end service remain
outside this qualification. See the [soundness audit](native-proof-soundness.md)
and [ARM64 inventory](arm64-qualification-inventory.md).

Set `v` to the extracted `7f2d9dfc-delta-stack`. Use a trusted checkout,
local Lean and LLVM, a new output path and the original frozen Makoto
tool pair for the last command.

```sh
audit=formal/native/reconciliation
python3.12 -OB "$audit/stack_archive.py" --archive "$v" --independent
python3.12 -OB "$audit/stack_tests.py" --archive "$v"
python3.12 -OB "$audit/stack_verify.py" --archive "$v/caller" --lean-bin "$LEAN_BIN" --output fresh-stack --jobs 4
python3.12 -OB "$audit/stack_archive.py" --archive "$v" --rebuilt fresh-stack
python3.12 -OB "$audit/delta_run.py" --archive "$v/caller/arm/validation" --tools "$TOOLS" --output fresh-replay.json
```

#### NiuePay deferred caller on 2026-12-15

The [caller audit](../formal/native/reconciliation/README.md#deferred-caller-and-first-refusal)
connects the actual 281-word Rust closure and 77-word adapter to the
354-word deferred batch. The separate native source gate for the frozen
S0 release remains 1,796 proved, zero assumed and zero open. Lean and
`leanchecker` check 61 modules with 247 dependency reports, including
the 31 modules of the earlier ARM64 qualification.

From zero totals and a million rows, this caller returns normally
exactly when every row is valid. The 16 calls share one memory. Every
normal result has all seven sums in the 96-byte Rust tuple. At transfer
to the assertion entry the two recorded pairs and prefix ledger
identify the first invalid row. The proof requires a 480-byte private
stack. It includes the restored x21 literal on the first two calls,
the linked return addresses and the low status byte. Of 8,992 single-bit
edits to the closure, 8,950 failed the procedural reader and 42 preserved
the MOVZ literal by changing its width. Lean checks 27 selected edits,
the combined width changes and a range gap.

The [third measurement](../crates/makoto-cgen/benchmarks/reconciliation/delta.md#third-measurement)
added 3,840 paired trials for 18,840 distinct pairs in total. Across
the 16 comparisons common to all three studies, Makoto passed 13
every time against matched Rust and 16 against per-row Rust on elapsed
time. The new matched pass count was 14/16. Every new matched interval
included parity. Keep this version opt-in.

The [stack extension](#niuepay-deferred-stack-on-2026-12-15)
now connects the private batch frame's tagged saves and spills to
stack bytes. Deriving the capture and backing from the surrounding
driver remains open. Mach-O extraction,
the Core and instruction translations, register projection and the
Rust layouts remain trusted. Handler execution and native Linux
timing remain open. See the [soundness audit](native-proof-soundness.md)
and [ARM64 inventory](arm64-qualification-inventory.md).

Set `v` to the extracted `7f2d9dfc-delta-caller`. Use trusted local
tools and a fresh output directory. Add `--independent` to the first
command to also regenerate the 21 million holdout rows.

```sh
audit=formal/native/reconciliation
python3.12 -OB "$audit/caller_archive.py" --archive "$v"
python3.12 -OB "$audit/caller_tests.py" --archive "$v"
python3.12 -OB "$audit/caller_verify.py" --archive "$v/arm" --lean-bin "$LEAN_BIN" --output fresh-caller
python3.12 -OB "$audit/caller_consistency.py" --archive "$v"
```

#### NiuePay deferred ARM64 execution on 2026-12-14

The [linked proof](../formal/native/reconciliation/README.md#deferred-arm64-execution)
checks the opt-in S0 release below. The 354-word batch agrees with LLVM
at every instruction, including 67 branches. Lean and `leanchecker`
passed 31 modules with 146 dependency reports. Both paths, empty and
malformed inputs, the first refusal and retry are covered. Under the
input and separation hypotheses the model reads the selected physical
rows and returns the reference record through all 96 output bytes.
The projected 16 calls from zero over a million rows return normally
exactly for valid rows. The [controls](../formal/native/reconciliation/deferred_tests.py)
reject 367 changes to retained inputs. Ten separate instruction edits
yield seven changed results and three model faults.

The [second campaign](../crates/makoto-cgen/benchmarks/reconciliation/delta.md#repeat-campaign)
passed 30/31 elapsed comparisons against matched Rust and 31/31 against
per-row Rust. The matched miss moved from retail to maintenance. Only
29/31 passed both times. The two campaigns contain 14,880 comparison
pairs plus a shared 120-pair primary. All 624 snapshots regenerated
from the 21 million independent rows agreed. Keep the variant opt-in.

The [next qualification](#niuepay-deferred-caller-on-2026-12-15)
derives the callee byte view, caller preservation and returned Rust
tuple for this image. The source and instruction models still rely on
the trusted translations. Native Linux service timing and quieter
matched runs remain open.

Set `v` to the extracted `7f2d9dfc-delta-arm` directory. Use a fresh
output directory and trusted tools as in the
[reproduction notes](../formal/native/reconciliation/README.md#recheck-the-linked-study).

```sh
audit=formal/native/reconciliation
python3.12 -OB "$audit/deferred_archive.py" --archive "$v" --independent
python3.12 -OB "$audit/deferred_tests.py" --archive "$v"
python3.12 -OB "$audit/deferred_verify.py" --archive "$v/validation" --lean-bin "$LEAN_BIN" --output fresh-proof
python3.12 -OB "$audit/deferred_timing.py" --previous "$v/validation" --campaign "$v/retest"
```

#### NiuePay deferred maintenance on 2026-12-14

The [opt-in S0 package](../crates/makoto-cgen/benchmarks/reconciliation/delta.md)
keeps the public contracts and original checked fallback. The frozen
`7f2d9dfc` verifier accepted 1,796/1,796 obligations with zero assumed
or open. There are 1,059 identical propositions, 208 changed propositions
on shared IDs, 366 removed IDs and 529 new IDs against count-first.
The clean locked rebuild reproduced 1,799 files. Each of 54 changed
sources reopened obligations in the edited routine.

The [typed proof](../formal/native/reconciliation/README.md#deferred-maintenance)
checks both paths, dispositions for invalid shapes, first refusal,
the seven totals, partition independence and retry. All 14 modules
and 69 dependency reports passed. The Core pattern covers 484 sites,
including both sets of eight bounds checks. The additional boundary
run checked 2,406 snapshots and the separate 21-million-row run checked
624 snapshots.

On Apple M1 Ultra, matched Rust also deferred both maintenance fields.
Makoto passed both chained trials, 13 of 14 independent distribution
comparisons and 15 of 15 additional ledgers. The repeat retail comparison
missed the elapsed gate under high load. Keep the variant opt-in.
The [linked follow-up](#niuepay-deferred-arm64-execution-on-2026-12-14)
adds physical column and record checks and an instruction proof for the
354-word batch. Physical caller composition and native Linux service
timing remain open.

With `v` set to the extracted `7f2d9dfc-delta` archive, use the matching
trusted compiler and Lean 4.30.0 as described in the
[reproduction notes](../formal/native/reconciliation/README.md#recheck-the-deferred-maintenance-study).

```sh
audit=formal/native/reconciliation
bench=crates/makoto-cgen/benchmarks/reconciliation
python3.12 -OB "$audit/delta_archive.py" --archive "$v" --independent
python3.12 -OB "$audit/delta_run.py" --archive "$v" --tools "$TOOLS" --output replay.json
python3.12 -OB "$audit/delta_verify.py" --archive "$v" --lean-bin "$LEAN_BIN" --output proof
python3.12 -OB "$bench/delta_runs.py" "$v/delta-run" --replay "$v/study" --markdown
python3.12 -OB "$bench/seed_timing.py" "$v/delta-run" --delta --rust-delta --replay "$v/hold-delta"
```

#### NiuePay Rust caller on 2026-12-14

The [Rust caller audit](../formal/native/reconciliation/README.md#rust-caller-and-returned-tuple)
extends the count-first S0 experiment on frozen `7f2d9dfc` tools.
It covers 281 caller words, 77 adapter words and 299 batch words in
the measured Apple ARM64 image. All 16 calls, 32 assertion branches,
the 464-byte stack split and the returned tuple are checked in the
model. For the stated initialized million-row inputs and ABI premises,
a normal return exists exactly when every row is valid. Every modeled
normal return yields the seven sums. The first wrong count or status
selects the assertion block even with no later observations.
The six measured callers share
the same plan. The composed ledger proof here uses count-first.

The audit covers **73 Lean modules and 267 named dependency checks**.
Of 8,992 single-bit caller changes the Python reader rejected 8,950.
The other 42 switch an unshifted MOVZ width and leave its value
unchanged. Lean checks 27 selected changes, all 42 width changes
together and a range gap. The underlying native package is unchanged
at 1,633/1,633 with an empty assumption ledger.

Use trusted local tools and a fresh proof directory. Keep Lean off
the native tool path. The retained data reader neither runs the
measured executables nor loads archived Lean objects.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
audit=formal/native/reconciliation
v=target/services-02/7f2d9dfc-closure
python3.12 -OB "$audit/closure_archive.py" --archive "$v"
python3.12 -OB "$audit/closure_verify.py" --archive "$v/validation" --tools "$TOOLS" \
  --lean-bin "$LEAN_BIN" --output checked
python3.12 -OB "$bench/count_runs.py" "$v/validation/count-run" --replay "$v/local" --markdown
python3.12 -OB "$bench/p4_native_tests.py" --archive "$v/validation" --count --pair "$v/p4"
python3.12 -OB "$bench/p4_smoke.py" "$v/p4" --replay "$v/smoke"
```

The two additional Apple runs add 1,920 paired comparisons against
matched Rust. Chained median elapsed speedups were 1.0210× and
1.0103×. Independent slices passed **6/7 and 3/7**. All six runs
missed the maintenance-heavy gate. Host contention was substantial.
The [Linux x86-64 kit](../crates/makoto-cgen/benchmarks/reconciliation/linux.md#count-first-linux-x86-64-measurement)
reproduced all 13 files in two builds. Its two emulated runs check
the harness only. Native Linux performance remains open.

First open proof families include source-to-Core correspondence,
one untagged execution deriving the ABI assumptions and private
memory projection, construction of the captured vectors, assertion
handler behavior and Linux instruction proofs. See the
[soundness audit](native-proof-soundness.md) and
[ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay count-first reconciliation on 2026-12-14

The [count-first variant](../crates/makoto-cgen/benchmarks/reconciliation/count.md)
changes two fast-path routines in the grouped library. The count read
moves before kind. Maintenance checks the amount before the count and
flags. This is an opt-in S0 experiment on frozen `7f2d9dfc` tools,
`makoto-linear/4`. The proof rules, external checkout and defaults
are unchanged.

Native verifier replay accepted **1,633/1,633** with zero open, assumed,
partial or intrinsic entries. Compared by ID with grouped, 1,250
propositions were identical. Another 231 shared IDs changed proposition,
124 in `record_room` and 107 in `record_batch`. All 152 retired and 152
added IDs belong to `record_room`. The locked rebuild reproduced 1,636
files including the lock, the emitted C and the object. All 16 Mach-O
sections and the linked 1,196-byte batch matched. Relinking changed the
whole-file digest. All 43 changed sources failed on their own obligations.

The [maintainer audit](../formal/native/reconciliation/README.md#count-first-reconciliation)
covers six releases, 62 Lean modules and 216 named dependency checks.
For count-first it covers 450 Core sites, 16 bounds checks, 299 ARM64
words, 69 branches and 33 loop paths. The call at word 71 now has
a Lean proof alongside the other 76 adapter words. The trace locates
the CPU reaching the six stores at words 284–289 or bypassing them
at 290. The ledger theorem reads the resulting bytes between all 16
calls on one million valid rows. Controls include 31 Core changes,
14 machine changes, five trace changes and 325 independent reader tests.

The boundary suite checked 4,674 batches. A further 21 million rows
gave 624 matching snapshots, including 96 refusals and their split
replays. Both Linux guests matched all 35 output lines. On Apple M1
Ultra the chained median elapsed speedup over matched Rust ranged
from 1.0152× to 1.0171× across four runs. Separate slices passed
**4/7, 6/7, 6/7 and 6/7**. All four missed on 95% maintenance.
The strict gates remain open. Host contention limits these results.

Use trusted tools from the matching frozen build. Keep Lean and elan
off the native tool path. Set `LEAN_BIN` to the Lean 4.30.0 bin
directory for the separate maintainer audit. Use fresh output paths.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
audit=formal/native/reconciliation
v=target/services-02/7f2d9dfc-validation
python3.12 -OB "$audit/count_archive.py" --archive "$v"
python3.12 -OB "$audit/count_run.py" --archive "$v" --tools "$TOOLS" --output count-replay.json
python3.12 -OB "$audit/count_verify.py" --archive "$v" --tools "$TOOLS" \
  --lean-bin "$LEAN_BIN" --output checked
python3.12 -OB "$audit/count_trace_tests.py" --proof checked --lean-bin "$LEAN_BIN"
python3.12 -OB "$bench/seed_checks.py" "$v/count-run" --count --replay "$v/seeds" --independent
python3.12 -OB "$bench/room_linux.py" --archive "$v" --count
python3.12 -OB "$bench/count_pair.py" "$v" --replay "$v/paired" --markdown
for study in "$v" "$v/recheck"; do
  python3.12 -OB "$bench/count_runs.py" "$v/count-run" --replay "$study" --markdown
done
```

The timing readers exit 2 with `--require-faster`. First open proof
families are source-to-Core translation, correspondence with an
external ISA model, derivation of pointer tags and separation from
one untagged execution, the surrounding Rust capture and assertion
paths, and Linux machine proofs. Native Linux timing remains open.
See the [soundness audit](native-proof-soundness.md) and the
[ARM64 inventory](arm64-qualification-inventory.md).

#### NiuePay grouped maintenance on 2026-12-14

The [grouped implementation](../crates/makoto-cgen/benchmarks/reconciliation/grouped.md)
uses guarded subtraction to validate maintenance amounts. It computes
three pure checked addition results before matching any of them. The
contracts and first-error order remain unchanged. This is an opt-in
`makoto-linear/4` library for the same frozen `7f2d9dfc` tools,
unreviewed S0. It does not change native proof rules or the external
NiuePay checkout.

Independent native replay accepted **1,633/1,633** obligations, with
zero open or assumed. The 915 shared IDs include 857 unchanged and 58
changed propositions. The retired 720 and added 718 are all in the two
edited functions. The batch kept all 527 propositions. The clean
locked rebuild reproduced 1,636 files including the lock, regenerated
C and the identical object. The 16 Mach-O sections and all 1,120 bytes
of the batch matched after relinking. Whole-file hashes differed.
All 43 intentionally incorrect source variants failed with obligations
in their edited functions. The input tests rejected 113 changes and
checked all 2,464 single-bit mutations of the 77-word adapter.

The [maintainer audit](../formal/native/reconciliation/README.md#grouped-maintenance)
checks five releases, 54 Lean modules and 166 named theorem dependencies.
For this image it checks 450 executable Core sites, 16 bounds checks,
280 ARM64 words, 64 branches and 13 fast and 20 checked paths. The
guard, descriptors and return now have separate byte-level proofs.
The call instruction at word 71 is bound by the Python wrapper lift.
The record proof follows six paired stores at words 202–207. It
constructs all 16 successful calls for any million valid rows from
zero and preserves the accepted prefix on failure. The earlier 112-byte
and new 128-byte private frames have separate spill and restore checks.

Both Linux guests matched all 35 result lines including 17,867,493 checks,
zero mismatches and the expected 8,208 mismatches in a changed control.
On the Apple M1 Ultra the chained million-row median paired elapsed
speedup was 1.3541× against the original Rust columns and 1.0214× and
1.0174× against the strongest matched Rust control. For separate slices
the three controls yielded **7/7, 7/7 and 5/7** on repeat. The combined
gate fails on 95% maintenance and full-width carries. The extended
trials ran under substantial contention. See [all ratios and caveats](../crates/makoto-cgen/benchmarks/reconciliation/grouped.md#what-the-timings-measure).
The [Linux x86-64 pair](../crates/makoto-cgen/benchmarks/reconciliation/linux.md#native-x86-64-measurement)
reproduced byte for byte twice. Native Linux performance is unmeasured.

Use trusted copies of the scripts and frozen tools, and fresh outputs.
The bundle includes the four earlier releases. The data-only checks
never execute a bundled binary.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
audit=formal/native/reconciliation
b=target/services-02/7f2d9dfc-grouped
python3.12 -OB "$audit/grouped_archive.py" --archive "$b"
python3.12 -OB "$audit/grouped_tests.py" --archive "$b"
python3.12 -OB "$audit/grouped_run.py" --archive "$b" --tools "$TOOLS" --output grouped-replay.json
python3.12 -OB "$audit/grouped_verify.py" --archive "$b" --tools "$TOOLS" \
  --lean-bin "$LEAN_BIN" --output grouped-proof
python3.12 -OB "$bench/room_linux.py" --archive "$b" --grouped
python3.12 -OB "$bench/p4_build.py" --archive "$b" --check
python3.12 -OB "$bench/grouped_runs.py" "$b/grouped-run" --replay "$b" --markdown
```

Add `--require-faster` to the last command to enforce every elapsed gate.
The retained trials exit 2 with that flag. First open proof families are
source-to-Core correspondence, agreement with an external ARM64 model,
derivation of all pointer tags and separation premises in one untagged
execution, and the Rust capture, call and assertion paths. Linux machine
proofs remain open. See the [source audit](native-proof-soundness.md)
and [ARM64 inventory](arm64-qualification-inventory.md).

#### Earlier NiuePay results

For the preceding version of the 11 standalone NiuePay libraries, the earlier frozen build replayed 7,091
obligations per profile. The ordered IDs, classes and outcomes matched.
Each of the 22 releases passed separate verification and a clean locked
rebuild with byte-identical output, including the lock. Ten libraries
also produced identical Core across versions. In `limits` the order of
temporaries in match lowering changed. Each version verified its own Core.

| Library | Per profile | Library | Per profile |
| --- | ---: | --- | ---: |
| `calendar` | 1,020 | `money/amount` | 1,130 |
| `client_ip` | 550 | `money/reconciliation` | 816 |
| `ct_compare` | 112 | `money/retail_fee` | 336 |
| `failure_limit` | 133 | `otp` | 239 |
| `limits` | 588 | `selectors` | 2,022 |
| `locale` | 145 | **Total** | **7,091** |

Builds `9f53de3c…e9e03f1` and `002da40a…60082bc2` each repeated the
22 local releases, independent
verifications and byte-identical locked rebuilds. Both profiles replayed
all 7,091 obligations in the same order. Only `limits` produced distinct
Core across versions. For each library and profile the Core digests
matched between those two builds. On `002da40a` the [fee benchmark](../crates/makoto-cgen/benchmarks/reconciliation/README.md)
recorded 1.121× paired median speedup against optimized Rust reading
the same columns. Makoto won 111/120 trials and 19/20 balanced groups.
All 15,134,632 checks passed and all 17 source mutations were refused.
These measurements cover a single kernel on a shared Apple ARM64 host.

Build `e2ec7d29…3c95cfdf` repeated the 22 releases. Both profiles verified
7,091 obligations and reproduced all locked release files. The package
Core digests matched `002da40a` for each profile. The fee kernel again
verified 816/816 goals and emitted identical C. It ran at a median
3.693 ns per receipt, with a paired speedup of 1.125× over Rust reading
the same columns. Makoto won 97 of 120 trials and 17 of 20 balanced
groups. Both implementations had large wall-time outliers. All
15,134,632 checks passed and all 17 altered sources were refused.

Reproduce with Python 3.12 from the repository root. Use a new CSV path.

```sh
python3.12 -B scripts/check-niuepay.py ../niue-payments/niue-makoto --tool target/release/kamotsu --jobs 3
python3.12 -B crates/makoto-cgen/benchmarks/reconciliation/run.py ../niue-payments/niue-makoto/money/reconciliation --services --mutations --samples 120 --trials-csv trials.csv --require-faster
```

### Reusing evidence after edits

The `makoto.witness-key.v2` producer indexes the canonical statement and
its transitive definitions under the current toolchain, rules, prelude,
profile and portfolio. Unrecognized references retain the full definitions
digest. For a hit, the producer binds the candidate to the current package
base, obligation ID and full goal digest. The ordinary checker then replays
the serialized bytes. Independent verification never rebinds evidence.

The forced-collision test changed a transitive spec function while retaining
the printed goal. The stale witness was rejected and the false assertion
stayed open. Renaming an item and editing an unrelated declaration yielded
the same bytes as fresh production. Noncanonical input and missing weights
each triggered a new search.

`proof-coverage` now reports instance counts, searches, checker invocations,
outcomes and summed worker time by generic function. The CLI regression
checked that duplicate calls count once, functions with no goals are listed
and only the 33-instance case warns `W0921` at the 32/33 boundary. For two
instances with one false assertion, the report recorded two searches,
one checker invocation and one open goal.

```sh
cargo test --locked --offline -p kamotsu --lib -- witness_cache:: native_proof::replay_tests::cache_poison:: native_proof::instance_report::
cargo test --locked --offline -p kamotsu --test instance_coverage
```

Run `python3 scripts/check-services-cache.py --tool target/release/kamotsu`
on Apple ARM64. Each disposable package uses an isolated cache and an empty
tool path. The default is one proof worker. Use `--jobs N` to select a
different worker count. The driver verifies each local rehearsal with
`--unreviewed`, which supplies no reviewer approval. It compares all files,
including the lock, first between cold and warm builds, then between the
edited build and a fresh locked rebuild with caching disabled. Since only
an executable test changes, the driver checks that definitions and IDs
stay fixed and counts distinct new statements from the two Ofudas.

Build `f2d780c0…be065017` on Apple ARM64 used six workers. Repeat
with `python3 -B scripts/check-services-cache.py --tool target/release/kamotsu --jobs 6`.
All eight unchanged checks used zero searches. Both comparisons
matched every file in each package, including 2,026 in the store.
Times are elapsed seconds on a shared machine.

| Package | Empty cache | Unchanged | One test edited | Cold searches | Searches after edit |
| --- | ---: | ---: | ---: | ---: | ---: |
| `amount` | 11.541 | 0.312 | 0.557 | 498 | 2 |
| `split` | 3.176 | 0.144 | 0.138 | 359 | 9 |
| `sorted` | 1.643 | 0.216 | 0.226 | 852 | 7 |
| `router` | 1.307 | 0.039 | 0.222 | 101 | 1 |
| `kvstore` | 45.123 | 0.599 | 0.974 | 1,870 | 4 |
| `fees` | 0.393 | 0.070 | 0.064 | 125 | 2 |
| `echo` | 0.756 | 0.051 | 0.051 | 134 | 1 |
| `settlement` | 0.025 | 0.011 | 0.013 | 6 | 1 |

Frozen build `1951baf3…ed90986` measured the following `kamotsu check`
times in seconds under heavy contention. These include startup and front-end
work. The older v1 key included the package base, so one test edit repeated
all 151 searches for `fees` and all six for `settlement`.

| Package | Empty cache | Unchanged | One test edited | Cold searches | Searches after edit | Replayed per check |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `fees` | 15.621 | 2.013 | 2.680 | 125 | 2 | 151 |
| `split` | 217.409 | 11.175 | 10.101 | 359 | 9 | 394 |
| `settlement` | 0.553 | 0.027 | 0.198 | 6 | 1 | 6 |

Both comparisons matched all 154 files for `fees`, 397 for `split` and
nine for `settlement`. Every unchanged check replayed all goals with zero
searches. After each edit the number of new statements exactly matched
the number of searches.

For `echo` and its `net` dependency, repeat with `--package echo`. The
debug driver `114865d6…38744c3` used 134 searches for 142 goals on an
empty cache and zero for the unchanged package. Changing an invalid port
from six digits to seven in `main::parses_ports` changed one statement.
The producer performed one new search and replayed all 142 witnesses.
The three checks took 98.061, 5.125 and 2.566 seconds on a busy Apple ARM64
host. The cold and warm releases matched all 145 files including the lock.
The edited release matched a fresh locked release with caching disabled.

Use `--package router` to measure the unmatched-request test. Build
`521aa5c3…4dfb9551` took 284.538 seconds for a cold check and 2.091
seconds for a warm one under contention. The cold run searched 101
statements. The warm run replayed all 101 with no searches. Changing
the path from `/nowhere` to `/unknown` took 13.136 seconds, with one
new search and 100 hits. The 104 files matched for the cold and warm
releases. The 104 files from the edit matched a fresh locked release
with caching disabled. The verifier independently accepted each build.

For `amount`, run the same command with `--package amount --jobs 16`.
Build `b9f1a053…191ca1b8` searched 498 distinct statements and reused
four results in a cold check of 502 obligations (562.145 seconds).
The unchanged check took 14.128 seconds and reused all 502. Changing
the deliberately invalid input from `+5` to `+7` in one test took 40.333
seconds with two searches and 500 hits. The cold and warm releases
matched across 505 files including the lock. All 505 files after the
edit also matched a fresh locked release with caching disabled. The
verifier accepted each build. The times reflect heavy host contention.

Repeat with `--package sorted --jobs 3`. Build `d17f9627…d342382a`
first searched 852 distinct statements in 11.413 seconds. An unchanged
check replayed all 907 in 1.225 seconds without search. Replacing 3
with 2 in the input to `sorts_numbers` preserved all IDs and definitions.
Exactly seven new statements needed searches. The other 900 witnesses
replayed in the same check (1.235 seconds in total). The verifier
accepted each release. Both the cold and warm pair and the edited and
fresh pair matched across all 910 files including the lock. With three
workers on `7afc788f…0400dac`, the `amount` test edit also produced
two searches and 500 hits, with both 505-file comparisons identical.

For `kvstore`, run with `--package kvstore --jobs 8`. On build
`da37eb23…bb8efd20` the cold check searched 1,870 distinct statements
and reused 153 results in 1,110.858 seconds. The unchanged check replayed
all 2,023 with zero searches in 16.897 seconds. Changing the absent
key from `nothing` to `missing` in the test and its proof changed only
four statements, all in `main::delete_of_an_absent_key_reports_false`.
The edited check took 4.410 seconds with four searches and 2,019 hits.
All 2,026 files matched between the cold and warm releases. All 2,026
files after the edit matched a fresh locked build with the cache disabled.
Every release passed independent verification. Host contention changed
between runs, so the search counts are more useful than the elapsed times.

The comparisons cover all seven acceptance packages and the extra
boundary test `settlement`. Separate
[§11.10](../kotowari/05-toolchain.md#1110-proof-economy-for-instances-and-std)
checks remain for preinstalled `std` witnesses, replay across sibling
instances with different statements and generic Saniwa scripts.

### Reproduction

Use a clean source snapshot and its own Cargo target directory. Keep Lean, Lake
and Elan outside the executable path for native checks. Set `KAMOTSU_01` to a
frozen legacy reader for the cross-version refusal test. Run the following
from the repository root on a Mac with the Xcode runtime libraries.

```sh
cargo build --release --locked --offline -p kamotsu -p makotoc
cargo test --locked --offline -p kamotsu --lib native_proof::lower::tests
cargo test --locked --offline -p makotoc --test services_export
cargo test --locked --offline -p kamotsu --test services_core --test services_digests --test services_soundness
cargo test --release --locked --offline -p kamotsu --test services_soundness -- --ignored
cargo test --release --locked --offline -p kamotsu --test services_acceptance -- --include-ignored --test-threads=1
cargo test --release --locked --offline -p kamotsu --test services_std --test linked_countdown
cargo test --release --locked --offline -p kamotsu --test native_proofs contiguous_
cargo test --release --locked --offline -p kamotsu --test reviews --test compat
python3 -B scripts/check-contracts.py
cargo test --release --locked --offline -p kamotsu --test services_gate -- --include-ignored
cargo test --release --locked --offline -p kamotsu --test native_proofs executable -- --ignored --test-threads=1
cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored
for pkg in examples/{search,transfer,fill,mask,codec,divrem,ledger} libraries/norito examples/0.2/{fees,settlement,split}
do
    target/release/kamotsu --package "$pkg" --message-format json proof-coverage
done
reports=$(mktemp -d)
for name in amount split sorted router kvstore fees echo
do
    target/release/kamotsu --package "examples/0.2/$name" proof-coverage --report "$reports/$name.json"
done
target/release/kamotsu --package std/text proof-coverage --report "$reports/makoto_text.json"
target/release/kamotsu --package std/collections proof-coverage --report "$reports/makoto_collections.json"
python3 -B formal/lean/audit/NativeProof/linked_library_coverage.py --text "$reports/makoto_text.json" --collections "$reports/makoto_collections.json" --kvstore "$reports/kvstore.json" --kamotsu target/release/kamotsu --report-controls
```

To check independent source libraries in a local NiuePay checkout, run
`python3 scripts/check-niuepay.py ../niue-payments/niue-makoto` with Python 3.11 or
later. Each profile builds and verifies twice from disposable copies. The driver
compares ordered obligation IDs, classes and replay results, reports any cross-version
Core differences, and checks byte identity on each locked rebuild.
The [reconciliation benchmark](../crates/makoto-cgen/benchmarks/reconciliation/README.md)
measures the fee aggregation loop. The [payment width control](../crates/makoto-cgen/benchmarks/settlement/README.md)
compares the outcome of the same multiplication error under Makoto and both
Rust overflow policies.

### Independent audit boundary

[WideProducts.lean](../formal/lean/audit/NativeProof/WideProducts.lean) proves
the integer inequalities used for the four planes and corner bounds, widening
of unsigned 64-bit products and the wide-literal substitution given the
quotient/remainder identity. [GuardedSplice.lean](../formal/lean/audit/NativeProof/GuardedSplice.lean)
proves the length and read equations for aliases under the exact H3 guard, including
out-of-range defaults. The proofs assume the premises that the translator supplies.
The [raw formula theorem](../formal/lean/audit/NativeProof/RawAffineGoal.lean)
and [binder invariant](../formal/lean/audit/NativeProof/BinderTrace.lean) do not
establish correspondence of every new Rust rewrite with its source semantics.

With the pinned Lean 4.30.0 on the path, build and replay the new modules from
`formal/lean`. The separate statement controls require the audit modules built.

```sh
lake build --wfail Makoto.Proof.Seq
mkdir -p .lake/build/lib/lean/audit/NativeProof
for name in WideProducts GuardedSplice ContiguousSplice SpliceSelection SpliceSource EchoTrace EchoHost
do
    lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/audit/NativeProof/$name.olean" "audit/NativeProof/$name.lean"
    lake env leanchecker "audit.NativeProof.$name"
done
python3 -B audit/NativeProof/statement_carriers.py --mutations
python3 -B audit/NativeProof/statement_syntax.py --controls
```

The independent statement printer matched 317 original example statements and
2,804 Norito statements. Repeating `statement_syntax.py --package PATH --ofuda FILE`
on the frozen `fees` and `split` releases matched all 545 original statements
and their evidence identities. The earlier `settlement` run matched all six.
The [rules-2 receipt theorem](../formal/lean/audit/NativeProof/ServiceReceipt.lean)
binds the selected original goal to its position and identity. Its assumptions
include the goal preparation functions.

Run `bash formal/lean/audit/NativeProof/check.sh` from the repository root.
On a frozen source tree, the decoder checked the optional `prepared` flag,
the carrier-default extractor matched the compiler, and all 44 source
commands passed. Lean and `leanchecker` accepted all 330 modules including
the axiom checks. The first run of the 16 case commands lacked the locked
`num-bigint` dependency when compiling the standalone search observer.
All 16 passed together after repairing the link. The four Darwin fixture
drivers independently verified the mixed, bounds, branch and loop
releases. The branch audit covered every pair of signed 32-bit inputs.
The loop audit checked all five obligations and the exit assertion
for every unsigned 32-bit input. Swapping the branch operands failed
correspondence, and both loop source edits left the assertion open.
After linking the standalone Rust adapters against the locked arithmetic
dependency and correcting the expected vector-default syntax, all 44
commands in the final mutation group passed together. These results
cover the stages of the audit on the frozen compiler with the repaired
observers. They were collected in separate runs.
The expanded source group subsequently passed 48/48 checks. The
additional [store case](#owned-values-in-kvstore) was run separately.
The new operand-printer mutation check rejected all 11 edits after
rebuilding the seven modules it depends on, including the printer
itself. Run the module stage before mutations. Stale `.olean` files
can make the unchanged specification-name case fail.
The [later profile checks](native-proof-soundness.md#service-receipt-and-carrier-checks-on-2026-12-12)
use separate snapshots. The production Core digest gate remains in force.

The separate [Python wire audit](../formal/lean/audit/NativeProof/evidence_wire.py)
checked 388 encoding and binding controls across 50 selectors and 18 step tags.
It matched all 5,551 historical Norito certificates under /3 and all 545
`fees` and `split` certificates under /4. Of these, 25 selected preparation,
including three using `makoto-linear/4-contiguous/1`. Run it from the repository root
with `python3 -B formal/lean/audit/NativeProof/evidence_wire.py --controls`,
adding `--ofuda FILE` for each release. It checks the Rust schema, canonical
bytes and receipt bindings. It does not execute Rust deserialization, extend
the Lean decoder theorem or establish the arithmetic verdict.

The [independent source audit](native-proof-soundness.md) and [ARM64 machine
qualification](arm64-qualification-inventory.md) have different assumptions.
These S0 release results depend on trusted lowering, code generation and the
linked runtime. They do not prove every emitted machine instruction correct.

## Current native qualification

| Package or entry point | Result with Lean, Lake and Elan absent |
| --- | --- |
| New project and unlocked manifest without a profile | Native check, run, release, independent verification and locked rebuild are available through the installed ARM64 tools. |
| Seven acceptance fixtures | 317/317 source obligations. All seven releases passed separate verification and locked reproduction. Each deliberately incorrect source was refused. |
| Signed Norito libraries | 2,747/2,747 on `5d44e692` and 2,804/2,804 on `00df9543`. Both releases rejected changed proof bytes and false source contracts. |
| Signed Norito executable | 2,814/2,814 on `00df9543`. The locked rebuild reproduced the executable, Ofuda and lock. |
| Other shipped examples | `parallel-map` passed 89/89 and `scalar-text` passed 69/69, including independent replay and locked reproduction. |
| Pointwise mixing benchmarks | Fixed shift, 34/34 scalar and 39/39 paired. Runtime shift, 42/42 scalar and 47/47 paired. Ordinary compilation proves the four-round result for every output. |
| Typed Norito benchmarks | 2,838/2,838 String and 2,845/2,845 Receipt. |

The installed ARM64 build `fb0606f4…5bcb357` replayed all 317 obligations from the seven acceptance packages and all 2,804 obligations from signed Norito `00df9543`. Every obligation ID and status matched the frozen compiler run. All eight packages passed separate verification before and after locked rebuilds. Norito reproduced all 2,807 files, including its lock, with Ofuda digest `6d6ea8970e52d2c7d23ec1bee9370b7fedcb0671a566c5f3378000119cce92a9`. An earlier distribution build `4f81ace6…bd3e4d` also released a bare manifest with a nonempty assertion, independently verified it, reproduced it with `--locked` and rejected the reversed inequality. [Installed toolchain measurements](#installed-toolchain-measurement) · [Remaining source-soundness work](#remaining-source-soundness-work)

The four `parallel-map` unit tests and two spec examples exercise empty buffers,
replacement of existing words, the largest admissible input, and validation of
every mapped word. Run `kamotsu test --native --coverage` in a temporary package
copy. All six cases agreed with native execution and reached 25/28 executable
lines, including all 13 in `src/map.mkt`. The three remaining lines allocate the
65,535-word buffers and invoke the shared workload. The full-entry regression
executes those lines after static proof replay, with runtime contract reevaluation
disabled. It checks exit status zero and records 28/28 lines. The native regression
also executes the release-mode program and compares its output and status.
[Report reproduction](../README.md#unit-tests-and-line-coverage)

Frozen macOS ARM64 compiler build `e268d001…0917f84b` replayed all 89 obligations.
All 56 `map` module obligations retained their IDs and replayed after the entry
loop moved into `map_and_check`. The independently verified release reproduced
all 91 release files and the lock in a clean `--locked` rebuild. Removing one
addition reopened the map invariant. Reproduce with `kamotsu build --release
--native-proofs`, then `kamotsu verify target/release/parallel-map.ofuda
target/release/parallel-map`. Move the temporary package’s `target` directory
aside, run `kamotsu build --release --locked`, and repeat verification. The
historical 63-obligation measurements below predate the unit tests.

### Linux executable releases

Frozen compiler build `0a4ea268…7d7994b7` released all seven acceptance packages with
317/317 source obligations on each Linux target. The ARM64 run used an Ubuntu 26.04 VM
with Clang 21. The x86-64 run used Ubuntu 24.04 userspace with Clang 18 under QEMU.
Each executable ran, passed independent verification and reproduced its binary, Ofuda,
evidence and lock under a locked rebuild. Changed transfer executable bytes and an
Ofuda naming the other architecture were refused on both targets.

On either supported build host, run `cargo test --release --locked -p kamotsu --test native_proofs executable -- --ignored --test-threads=1`.
The Linux recipes establish S0 source-proof replay and native reproduction.
Functional refinement from Core to the final Linux machine code remains open for both targets.
[Build requirements](../README.md#trying-it) · [CI matrix](../.github/workflows/kamotsu-package-tests.yml)

### Linux services

On Debian ARM64 with Clang 19.1.7, frozen compiler `c398a4fd…d28fbab`
checked, tested and proved `fees` (151/151) and `split` (394/394) using
the runtime-free `cc-linux-arm64-musl/1` recipe. Both packages refused
unsigned release with O0915. Independent verification accepted the signed
test releases and rejected an appended byte with K0403. Native stdout
matched the interpreter and the clean locked rebuilds reproduced all
release files and both locks. This guest run did not enable the evidence
cache. The Linux workflow also compares each native test and example.

Debian x86-64 under QEMU used the same compiler fingerprint and Clang
version for `cc-linux-x86_64-musl/1`. The first run verified the signed
`fees` artifact before its 3,000-second limit. A fresh run with producer
caching completed the full sequence for `fees` (151/151). The verifier
independently replayed all 151 witnesses with no search or cache on both
builds. O0915 and K0403 rejected unsigned release and changed executable
bytes. Native output matched the interpreter and a clean locked rebuild
reproduced the lock and every published byte.

The cold `split` search in software emulation exceeded its time limit.
A separate x86-64 run started with 394 candidate witnesses from the
Apple release. Each retained its original goal and ID with the replay
base set to the guest's regenerated base. The matching producer replayed
all 394 candidates before publication. Both independent verifications of
Ofuda `21cb0645…c0ee878a` replayed all 394 without search or cache.
Unsigned release and a changed executable failed with O0915 and K0403.
The interpreter and native program printed identical bytes on both runs,
and the clean locked rebuild matched every release file and the lock.

The `cc-linux-arm64-musl/2` and `cc-linux-x86_64-musl/2` recipes use the
embedded host and scheduler sources, architecture-specific context switch,
[pinned mimalloc sources](../crates/makoto-cgen/vendor/mimalloc/README.md),
and measured LLVM and musl inputs. The recipe records the compiler arguments
and the exact header set of each unit. Assembly preprocessing and assembly
are separate measured invocations. The generated object may import the
embedded runtime ABI. A runtime-free `/1` build keeps its original imports.
External OpenSSL and BLS archives and static sanitizer builds remain outside
this Linux services recipe.

In Debian Linux guests with Clang and LLD 19.1.7, both architectures passed
the scheduler stress harness with two workers and 256 KiB stacks, including
10,000 live tasks, 400 cancellation races and 320,000 contended increments.
Both architectures passed first with musl allocation and then with the
vendored mimalloc allocator. The latter harnesses were cross-compiled with
Clang and linked with LLD using the Debian musl inputs. The ARM64 guest separately passed
42 host-library and recipe unit tests and the measured `/2` integration test
with mimalloc. The latter built two identical static binaries, executed one
and required the runtime-free build of the same input to fail. The Apple ARM64 host and Debian ARM64 guest
each replayed 8/8 for `gate`, ran the program, verified a test signature in a new
process and reproduced the release and lock on the same host. Build `6c845bf1…d56cc88`
refused a changed executable with K0403. Temporary test keys exercise
the review protocol and provide no human approval.

The Debian ARM64 guest also qualified `echo` on build `90f413ad…e41b7706`
with `cc-linux-arm64-musl/2` and mimalloc. It reused the exact detached
test signature from the Apple ARM64 run after comparing review payloads.
The guest refused unsigned release (O0915) and appended executable bytes
(K0403). Both independent verifications replayed 142/142 with no cache
or search. A clean locked rebuild reproduced the lock, 312,544-byte
executable, Ofuda `916a75c5…a39c2e8d` and every witness. On both runs one
client held an unfinished line while another received an empty line and
a line containing NUL and 0xff. Both byte streams matched through EOF.
The run tested these two overlapping clients, without the full native
test and example comparison in the CI driver below.

The x86-64 measured `/2` integration test reached the build in software
emulation but exceeded its 2,200-second time limit under contention.
The x86-64 scheduler results alone do not qualify a release.
The signed Linux CI driver exercises `gate` and `echo` with the runtime
and `amount`, `fees`, `sorted`, `split`, `router` and `kvstore` without it.
For `kvstore` it checks all 37 case names and the three lines of demo
output. The first build can reuse witnesses from checking the same
disposable package. Both verifications and the locked rebuild disable
the cache. These are requirements of the driver. The new store run
still needs results on both Linux hosts.
It requires the same nonempty set of tests and examples in both execution
modes, rejects skipped cases and checks for empty assumption and axiom
lists. The independent wire reader checks every locked archive against
the Rust schema.

Run the following commands on each native Linux host with Clang, LLD,
compiler-rt, musl development files and Python cryptography installed.

```sh
cargo test --release --locked -p makoto-cgen --lib -- host_libraries:: recipe::
cargo test --release --locked -p makoto-cgen --test linux_services -- --ignored
bash crates/makoto-cgen/tests/runtime/linux-musl.sh
cargo test --release --locked -p kamotsu --test services_gate -- --include-ignored --skip a_02_certificate_given_to_a_01_reader --test-threads=1
cargo build --release --locked -p kamotsu
python3 -B scripts/check-services-linux.py
# With the eight pinned libraries from the host effects table available
python3 -B scripts/check-services-libraries.py --native
python3 -B libraries/conformance/base64/compare.py
```

Supply a matching 0.1 reader through `KAMOTSU_01` to run the separate
cross-version control. Guest testing measures correctness only. No service
throughput or latency comparison follows from emulated execution.

### Windows executable releases

The Windows release gate covers x86-64 and ARM64. From a native Windows checkout
with LLVM installed, run `cargo build --release --locked -p kamotsu`, then
`python scripts/check-windows-release.py target/release/kamotsu.exe x86_64`
or the same command with `aarch64` on ARM64. A fresh Kamotsu process verifies each
Ofuda, and the gate rebuilds from the lock after moving the original build directory
aside. It compares the complete release tree and checks that a changed executable,
target triple or evidence object is refused.

Frozen compiler build `3ad43780…c77639e5` used Windows Clang and LLD 20.1.8 under
Wine. The seven packages replayed 317/317 obligations on each architecture. All
14 PE32+ executables matched the interpreter's output and exit status, passed separate
verification, and reproduced their executable, Ofuda, evidence and lock bytes. On
both targets, the verifier rejected changed executable bytes, a certificate naming
the other architecture and damaged evidence.

The native GitHub-hosted Windows jobs qualified commit `90a2dd1` on
[`windows-2025` x86-64](https://github.com/soramitsu/makoto/actions/runs/48050592845/job/147423002281)
and [`windows-11-arm` ARM64](https://github.com/soramitsu/makoto/actions/runs/48050592845/job/147423002991).
Each host passed the original seven-fixture gate with 317/317 obligations, including
locked reproduction and all three rejection checks. The receipts record compiler
builds `c76f03a9…8eb31cb1` (x86-64) and `5a9091b6…66e938c2` (ARM64).
To repeat both jobs, run `gh workflow run kamotsu-package-tests.yml --ref <branch>`
on a branch containing the Windows workflow.

#### Windows entry refinement

The [Windows audit](../formal/native/windows/README.md) checks the seven
acceptance examples and three additional packages per architecture. For
each, Lean loads the linked PE, decodes the instructions at reached addresses
and proves the unique stdout, stderr, exit status and sizes of any live
heap blocks at exit. The table counts the normal path with empty stdin,
including modeled Kernel32 calls.

| Package | Source obligations per target | x86-64 transitions | ARM64 transitions |
| --- | ---: | ---: | ---: |
| transfer | 28 | 1,010 | 920 |
| search | 53 | 1,214 | 1,032 |
| divrem | 42 | 1,130 | 907 |
| mask | 11 | 184 | 161 |
| codec | 52 | 261 | 223 |
| fill | 54 | 1,443 | 1,190 |
| ledger | 77 | 438 | 361 |
| octet | 11 | 50 | 47 |
| workspace | 80 | 299 | 288 |
| pair | 20 | 186 | 174 |
| **Total** | **428** | **6,215** | **5,303** |

Each target has 275 interpreter comparisons and 32 concrete entry and
fault cases checked in the kernel, plus all 256 first bytes of `octet`.
The [input extension theorem](../formal/native/windows/Entries.lean) proves
that appending events after a completed run preserves the result. This
gives the `octet` theorem for every finite input stream. The
[`pair` theorem](../formal/native/windows/PairExecution.lean) uses symbolic
execution of each linked PE for every single byte and all 65,536 byte
pairs. Together with the empty case and input extension it proves the
result for every finite byte stream. The exit status is the first byte
minus the second modulo 256, with missing bytes defaulting to 23 and 7.
`workspace` recurses over zeroed storage. `pair` keeps two allocations
live at once. All ten normal paths finish with no live allocations.
On failure of the second allocation, `pair` exits with status 1 and one
four-byte block still allocated when it calls `ExitProcess`.

The [read-event proofs](../formal/native/windows/ReadSchedules.lean) cover
every byte, EOF and all 32-bit errors at each reached read in `octet` and
`pair`. Errors 38 and 109 select the EOF fallback. Any other error exits
with status 1 after attempting the read diagnostic. These entry theorems
assume working stderr and successful allocations. Four additional kernel
controls check the first allocation failure and three cases with a failed,
stalled or truncated diagnostic. The separate diagnostic proofs below
also cover failures in combination.

The runtime cases include transient and permanent write failures, varying
write lengths, zero progress, clean EOF, two EOF error codes, read failures
and failed allocations. A transient failure can truncate the first line
of `mask` while its second line succeeds and it exits with status 0.
Successful ordered writes remain the source assumption `E-IO`.
Another 391 executable checks per target exercise every output prefix
and uniform short-write limit for all seven writers. A separate
[compiled-model test](../formal/native/windows/pair_sweep.py) compares all
65,793 inputs of length zero through two for `pair` against the
[proof-admitted Core interpreter](../crates/kamotsu/examples/windows_pair_audit.rs).
Both targets matched on every exit status. The 65,793-byte sequence has
SHA-256 `3939c501509adb7c121268d6fa0f5fe954397388d99b139f3fa12c2aa76df35e`.
The ten native `pair` samples include a three-byte stream. The kernel
also checks three `pair` fault cases in the entry report.

The [write schedule audit](../formal/native/windows/README.md#write-schedules)
checks all seven writers in the Lean kernel on each target. The
[indexed tables](../formal/native/windows/WriteIndexed.lean) cover 8,590
distinct frames and 45,011 responses per target. The
[closure proof](../formal/native/windows/WriteProof.lean)
gives the output, empty stderr, status 0 and no live blocks for any modeled
write schedule. A failed or stalled write discards the remainder of the
current linked `fwrite` chunk. Positive short writes retry the suffix.
With a positive global limit, positive per-call limits and no failure
budget, [the output equals the full Core stdout](../formal/native/windows/WriteSuccess.lean).
The compiler can combine adjacent source prints into one chunk.
For each of the seven writers a concrete kernel proof checks the
complete run with a one-byte limit, transient failure, zero progress,
a two-byte limit and recovery.

The [diagnostic audit](../formal/native/windows/README.md#diagnostic-writes)
checks six tables with 3,261 frames and 34,155 responses per target.
The generated `workspace_all`, `octet_all` and `pair_all` theorems combine
all modeled allocation and write settings with every valid event at each
reached read. A fatal first read requires no second input. For `pair`,
the [five cases](../formal/native/windows/PairCoverage.lean) cover normal
execution, failure at either read and failure at either allocation.
They use the same PE. The [stack proof](../formal/native/windows/PatchGraph.lean)
accounts for saved input values during retries and at all 279 terminal
frames. Even when a diagnostic write stalls or fails, the program exits
with status 1 and the specified live blocks. The proof gives the exact
prefix sent to stderr.

The [Core correspondence proofs](../formal/native/windows/README.md#correspondence-with-the-released-core)
cover all ten programs on each target. The driver compares canonical
`makotoc emit-core` bytes with each verified Ofuda. Each `*_release`
theorem binds the complete [Lean serialization](../formal/native/windows/CoreBytes.lean)
of a candidate JSON tree to those bytes. The
[byte and buffer decoder](../formal/native/windows/DecodeSource.lean)
and [writer decoder](../formal/native/windows/DecodeWriter.lean)
independently project the executable declarations. Lean checks equality
with the program evaluated by the corresponding `*_core` theorem.

For every finite byte stream, the [byte and buffer evaluator](../formal/native/windows/CoreSource.lean)
establishes the status, remaining input, read count and empty scratch heap.
The PE result holds on the complete event stream and on the shortest
sufficient prefix. This prefix contains one event for `octet`, two for
`pair` and none for `workspace`. An explicit EOF counts as an event.
No shorter prefix permits any completed PE observation. For the other
seven programs the [writer evaluator](../formal/native/windows/CoreWriter.lean)
derives the status and complete output. The failure observations describe
the linked runtime outside the normal Core assumptions.

The local measurement used two frozen copies of `69633f3` and Windows
Clang and LLD 20.1.8 at a temporary tool path. The ARM64 copy selected
the ARM64 recipe on the x86-64 host. Both builds (`1d558694…ecca5029`
and `bc513be1…b5c4b448`) passed fresh verification, locked reproduction
and all three release mutations. All ten x86-64 images ran natively.
The ARM64 images were cross-built. Repeating the checks with the same
frozen compilers and the ten packages from `58a27ef` reproduced all 60
exported files byte for byte.

The native hosted [x86-64](https://github.com/soramitsu/makoto/actions/runs/49684977793/job/153043838158)
and [ARM64](https://github.com/soramitsu/makoto/actions/runs/49684977793/job/153043838280)
jobs at `14c0f28` both passed the ten-package gate, including 339/339
obligations per target, reproduction and all three rejection checks.
The subsequent manifest step rejected this repository's 64-digit Git
object ID. That run produced no attested exports. The [manifest checker](../formal/native/windows/provenance.py)
now preserves the full SHA-256 or SHA-1 revision in both digest checks.
Run `python -B -m unittest discover -s formal/native/windows -p '*_tests.py'`
on Windows to check the manifest policy and byte-exact proof archives.
The native jobs run these tests before the release gate.

At `1c204dc`, [x86-64](https://github.com/soramitsu/makoto/actions/runs/49693645285/job/153073358621)
and [ARM64](https://github.com/soramitsu/makoto/actions/runs/49693645285/job/153073358408)
each passed the native gate with 339/339 obligations across ten packages.
All 20 executables passed separate verification and locked reproduction.
The [x86-64 signer](https://github.com/soramitsu/makoto/actions/runs/49693645285/job/153078317097)
and [ARM64 signer](https://github.com/soramitsu/makoto/actions/runs/49693645285/job/153078316821)
attested the two manifests. Independent GitHub CLI verification bound each
set of 30 files to attempt 1 of run `49693645285`, its architecture and
the full revision `1c204dccb01c35913d878c4944319482d18acea9677c51f816400a0a7c466273`.
The ten Core digests agreed across targets. The receipts identify compiler
builds `3a3a3ae7…eab51920` and `480a47a6…163aa9c3` respectively.
On disposable copies the manifest check rejected all 72 changes. On each
target these covered the 30 files, the manifest itself, the architecture,
the run, the attempt, a truncated revision and a changed final hex digit.
The attestations authenticate the inputs to the machine proofs. They
leave the packages unreviewed at S0.

On Windows x86-64, frozen compiler `4b51a776…2c86104f` with Clang and LLD
20.1.8 at a temporary path passed the ten-package gate. All 339 source
obligations replayed, all ten locked rebuilds matched and the three
release mutations failed. The ten executables were byte-identical to
the attested x86-64 images. All 70 Windows audit tests passed with Lean
4.30.0, including the PE loader, runtime controls and a two-file link
through the bundled Windows C compiler.

The [full interpreter audit](../formal/native/windows/README.md#full-interpreter-checks)
checks all ten Core digests and their stream behavior. The 66,058 inputs
through the last read include every one-byte and two-byte case. Another
65,800 runs append two unread bytes after the last requested byte. The
audit checked the exact read count, remaining input, status, both output
streams and contract results in all 131,858 local executions. It rejected
substitutions of the Core digest, stdout and exit status for `transfer`
and a different Core digest for `pair` before emitting any status bytes.
Both compiled PE models matched all 65,793 bytes of the original
`pair.status` sequence. This is a differential test of the interpreter.
The hosted [x86-64](https://github.com/soramitsu/makoto/actions/runs/49693645285/job/153078415779)
and [ARM64](https://github.com/soramitsu/makoto/actions/runs/49693645285/job/153078416126)
entry proofs also passed. Their 68 archived modules per architecture
reproduced the counts in the table above and both status sequences
matched the local sweep.

The `pair_sweep.py` command below runs the audit automatically
with `--core-runner`. To run it alone use
`target/debug/examples/windows_pair_audit --suite target/windows-proofs/x86_64/results.json > pair.status`.

The [comparison](../formal/native/windows/compare_targets.py) checks
648 Lean source files per target, including 68 entry modules, 309 stdout
modules and 271 diagnostic modules. It reconstructs the generated proofs
from each archived Core, the PE literals and the frame and successor
witnesses. It checks response totals, proof ranges, control paths and all
reported observations. With both exports supplied, the comparison rechecks
the release records. Local controls changed each of the four identities
for every package and target. All 80 substitutions were rejected.

The hosted stdout proofs for [x86-64](https://github.com/soramitsu/makoto/actions/runs/49693645285/job/153084086668)
and [ARM64](https://github.com/soramitsu/makoto/actions/runs/49693645285/job/153084086595)
and diagnostic proofs for [x86-64](https://github.com/soramitsu/makoto/actions/runs/49693645285/job/153084086626)
and [ARM64](https://github.com/soramitsu/makoto/actions/runs/49693645285/job/153084086641)
passed. The [final comparison](https://github.com/soramitsu/makoto/actions/runs/49693645285/job/153116289699)
and a separate comparison on Windows matched all ten Core identities
and observations, seven writers and six diagnostic tables. Each comparison
checked 1,296 Lean source files across the two targets. The hosted jobs
ran Lean and `leanchecker`. Comparing the archives checks their contents
and provenance without rerunning those proofs.

To repeat the [signed comparison](../formal/native/windows/README.md#authenticate-a-hosted-run)
while the artifacts are available, run the following from a checkout of
`1c204dc` with an authenticated GitHub CLI.

```sh
set -eu
run=49693645285
revision=1c204dccb01c35913d878c4944319482d18acea9677c51f816400a0a7c466273
out=$(mktemp -d)
for arch in x86_64 aarch64; do
  gh run download "$run" --repo soramitsu/makoto --name "windows-inputs-$arch-1" --dir "$out/inputs/$arch"
  for part in "$arch" "$arch-writes" "$arch-diagnostics"; do
    gh run download "$run" --repo soramitsu/makoto --name "windows-proofs-$part-1-attested" --dir "$out/proofs"
  done
done
python3 -B formal/native/windows/compare_targets.py "$out/proofs" --inputs "$out/inputs" \
  --run-id "$run" --attempt 1 --commit "$revision"
```

On both targets Lean rejected replacing the second allocation failure proof
with the first in `PairAll.lean`. A separate negative check changed one
integer literal in each Core entry. All 20 changes failed the original
digest check. After recomputing the test digests, Lean rejected all 20
changed programs against the original PE observations.

For the independent decoder check, change the first integer literal in
the entry body of each of the ten candidate JSON trees. Keep the original
byte literal and projected program. Lean rejected all ten serialization
equalities and all ten executable-program equalities. These checks use the
Core shared by both targets. CI builds the proofs from fresh directories.

To reproduce, append `--proof-inputs target/windows-inputs/x86_64` to the release
gate command on x86-64. Use `target/windows-inputs/aarch64` on ARM64. On the audit host build
`cargo build --locked -p kamotsu -p makotoc --bin kamotsu --bin makotoc --example windows_pair_audit`,
put the pinned Lean tools on PATH, then
run `python3 -B formal/native/windows/refine.py x86_64 --unsigned --mutations --kamotsu target/debug/kamotsu --inputs target/windows-inputs/x86_64 --output target/windows-proofs/x86_64`
on a trusted local export. For the input sweep run
`python3 -B formal/native/windows/pair_sweep.py x86_64 target/windows-inputs/x86_64/pair.exe --core-runner target/debug/examples/windows_pair_audit --statuses target/windows-proofs/x86_64/pair.status --report target/windows-proofs/x86_64/results.json`.
For the stdout and diagnostic tables run
`python3 -B formal/native/windows/write_schedules.py x86_64 --inputs target/windows-inputs/x86_64 --report target/windows-proofs/x86_64/results.json --output target/windows-proofs/x86_64/writes`
and
`python3 -B formal/native/windows/diagnostic_schedules.py x86_64 --inputs target/windows-inputs/x86_64 --report target/windows-proofs/x86_64/results.json --output target/windows-proofs/x86_64/diagnostics`.
Repeat all four commands replacing `x86_64` with `aarch64`.
Run `python3 -B formal/native/windows/compare_targets.py target/windows-proofs --inputs target/windows-inputs --unsigned`
to compare all ten Core identities and observations and check the archived
sources, theorem inventories and release digests for both sets of tables.
Compare the two complete status sequences with
`cmp target/windows-proofs/x86_64/pair.status target/windows-proofs/aarch64/pair.status`.
[Hosted verification](../formal/native/windows/README.md#authenticate-a-hosted-run)
checks an attested manifest on the trusted branch. The workflow archives
all Lean sources and per-image digests.

The kernel checks the bounded runs and `leanchecker` replays the resulting
proofs. The source verifier, Lean encoder and decoders, fragment semantics,
audit driver, ISA and OS models and Lean kernel remain trusted. The Ofuda stays
at S0. The first open proof families are proving agreement with the
full Core semantics, proving general compiler refinement and extending the
ISA and import coverage beyond the ten linked programs. The CPU, loader
and OS contracts still need independent qualification.
[Build requirements](../README.md#build-from-source) · [CI matrix](../.github/workflows/kamotsu-package-tests.yml)

#### Windows public function correctness

The [compiler audit](../formal/native/windows/Compiler.md) covers 14 public
function bodies, 11 model definitions and 11 sealed files across all ten
console packages. The 428 release obligations per target remain a separate
check. The direct proofs establish the hand-written contract predicates
on the decoded bodies for all arguments satisfying the stated preconditions.
Each `*_certified` theorem combines that result with validation of the
linked PE entry for the same canonical Core. The schedule jobs require
all ten results per architecture and reject five contract mutations.

After the local `refine.py` step above, run
`python3 -B formal/native/windows/contract_check.py x86_64 --unsigned --mutations --inputs target/windows-inputs/x86_64 --proofs target/windows-proofs/x86_64`
and repeat for `aarch64`. The schedule and comparison commands above
check the combined results. Hosted exports require the run identity
arguments in [the replay instructions](../formal/native/windows/Compiler.md#public-function-correctness).

The first open families are a general interpretation of typed contracts,
agreement with full Core semantics including 0.2 allocation and tasks,
and correctness of the general obligation generator. General frontend
validation, machine calls outside the modeled entries and service code
generation remain open. These fixture proofs leave the Ofuda stage at S0.

#### Windows services and wider qualification

Run the following in a fresh Windows checkout with the pinned LLVM tools.
Use `aarch64` on the ARM64 host. Preserve the compiler throughout each run.

```powershell
$arch = "x86_64"
cargo build --release --locked -p kamotsu -p makotoc
cargo test --release --locked -p makoto-cgen --lib windows_services -- --include-ignored
cargo test --release --locked -p kamotsu --test reviews windows_review -- --include-ignored
cargo build --release --locked -p kamotsu --example echo_core
python -B scripts/check-windows-services.py --kamotsu target/release/kamotsu.exe --architecture $arch --observer target/release/examples/echo_core.exe
python -B scripts/check-windows-release.py target/release/kamotsu.exe $arch --proof-inputs target/windows-inputs/$arch --pair-statuses target/$arch.status
python -B formal/native/windows/native_io.py $arch --inputs target/windows-inputs/$arch
python -B formal/native/windows/sdk_abi.py --architecture $arch
rustc --edition 2021 -O formal/native/windows/byte_order.rs -o target/byte_order.exe
./target/byte_order.exe
```

The earlier gate on the frozen x86-64 console compiler replayed 339/339
obligations. Both engines passed all 45 declared cases across seven packages.
The remaining three declare no test or example. Each package rejected a
changed PE, target and witness and a release without review or an explicit
waiver. All ten locked rebuilds matched. The [native I/O checks](../formal/native/windows/native_io.py)
passed 17 Windows handle and pipe probes. The full native `pair` sweep
launches 65,793 processes per target. Compare the resulting bytes with
`pair.status` from the corresponding Lean and interpreter run above. The
workflow checks the native sequences separately from the signed exports.

The earlier [Windows services](windows-services.md) gate on x86-64 with LLVM 20.1.8
replayed 8/8 obligations for `gate`, 11/11 for `files` and 142/142 for
`echo`. Each executable ran, verified and reproduced from its lock. The
local frozen compiler used an alternate absolute path to the same pinned
LLVM binaries. A local build with that path has a different recipe digest.

The revised console suite has 428 obligations and 55 native cases.
`octet`, `pair` and `workspace` now expose [sealed contracts](../formal/native/windows/README.md)
reached by their entry points. Their x86-64 PE bytes matched the earlier
builds. The public recursive workspace contract covers visited bytes,
preservation and the wrapped sum of all original and replacement bytes
through the selected index. All 80 workspace obligations replayed. The
[review regression](../crates/kamotsu/tests/reviews/windows.rs) drops an
original byte during recursion. It preserves the zero-filled entry result
of 36 but fails the general postcondition. The revised
services gate replayed 8/8 for `gate`, 16/16 for `files` and
[233/233 for `echo`](#echo-contract-review). The file fixture seals its
written-byte predicate. Each of the 13 packages now has a review subject.
Run the [detached review gate](windows-services.md#verify-detached-specification-approvals)
separately from the strict unreviewed PE audit.

The [source](../formal/native/windows/SourceRefinement.lean) and
[writer](../formal/native/windows/WriterRefinement.lean) proofs now give
fuel stability, uniqueness and agreement of observations for two entries
refining the same decoded program. Replay the Lean-enabled unit suite and
the entry and schedule commands above. The new archive layout expects
68 entry, 311 writer and 273 diagnostic files per target. Historical
archive counts describe their original source revisions.

The [SDK comparison](../formal/native/windows/sdk_abi.py) passed on x86-64
and the ARM64 cross target for 66 import signatures and 222 ABI observations
each. The x86-64 host passed 196,608 native byte-order cases. The Lean
suite checks the [byte reversal](../formal/native/windows/ByteOrderTests.lean)
and [clock arithmetic](../formal/native/windows/ClockContracts.lean) proofs.

#### Windows static provider

Run the [native setup and checks](windows-services.md#static-tls-and-cryptography)
on each Windows architecture with the same frozen compiler for the release,
independent verification and locked rebuild. The x86-64 rehearsal under
LLVM 20.1.8 at an alternate absolute path replayed 43/43 TLS and 14/14
crypto obligations without assumptions or axioms. Both cold locked releases
matched. Fourteen local TLS cases covered trust roots, peer identity, mutual
authentication, ALPN, protocol refusal and deadlines. The crypto release
matched the X25519, Argon2id and BLS vectors. All nine direct ABI checks
passed. Replacing a measured archive or its plan was refused.

The [provider inputs](../crates/makoto-cgen/src/recipe/windows/providers.json)
produced identical x86-64 and ARM64 headers, libraries and bridge objects
on repeated builds at the same path with MSVC 14.44 and SDK 10.0.26100.0.
The [x86-64](https://github.com/soramitsu/makoto/actions/runs/49791629540/job/153400430935)
and [ARM64](https://github.com/soramitsu/makoto/actions/runs/49791629540/job/153400431088)
native jobs at `4bad9a2` each verified and reproduced both releases,
rejected changed providers and obsolete approvals, and passed all 14 TLS
cases, three known answers and nine crypto ABI operations.
The public host contracts cover status and byte windows.
First open families include functional correctness of the provider algorithms
and equivalence of the compiled TLS state machine to its protocol contracts.

#### Windows services, review and provider qualification

Use a fresh Windows checkout and one compiler for the complete sequence.
Set `$arch` to `aarch64` on ARM64. Install the [build prerequisites](windows-services.md)
and Python's `cryptography` package before starting.

```powershell
$arch = "x86_64"
cargo build --release --locked -p kamotsu -p makotoc
cargo build --release --locked -p kamotsu --example echo_core
$tool = "target/release/kamotsu.exe"
python -B formal/native/windows/sdk_abi.py --architecture $arch
python -B formal/native/windows/scheduler.py --architecture $arch
python -B scripts/check-windows-signed-services.py --architecture $arch --kamotsu $tool --observer target/release/examples/echo_core.exe
python -B scripts/check-services-cache.py --tool $tool --jobs 2
python -B scripts/check-windows-reviews.py --policies scripts/windows-reviews/policies --approvals scripts/windows-reviews/signatures.json --export target/windows-reviewed
& ./scripts/windows-crypto/setup.ps1
python -B formal/native/windows/argon2.py --architecture $arch
python -B formal/native/windows/chacha.py
python -B scripts/windows-crypto/check-provider.py --architecture $arch --kamotsu $tool
python -B scripts/windows-crypto/check-crypto.py --architecture $arch --kamotsu $tool --export target/windows-provider
python -B scripts/windows-crypto/check-tls.py --architecture $arch --kamotsu $tool --export target/windows-provider
python -B formal/native/windows/tls_trace.py --architecture $arch --output target/windows-provider/tls-trace.json
```

The [shared service suite](../scripts/service_releases.py) requires 4,327
obligations across eight packages with disposable signing keys. The separate
[detached review run](windows-services.md#ci-and-release-archives) replayed
841/841 obligations on x86-64. The ten console and three services packages
account for 685, TLS for 113 and crypto for 43. All 15 contributor approvals
verified and all locked releases reproduced with the same frozen compiler
and LLVM 20.1.8 at an alternate local path. Four false provider edits
reopened the expected credential and signature-window postconditions.
Two disposable reviewers also approved the same bytes in a local test.
The external delegated review pin binds the two contributor signing keys,
all review digests and signatures, and six verifier policies.
Independent production review requires operator-controlled keys and signatures.
Use the linked archive command to recheck both targets and the final attestation.

The separate TLS server path without client authentication adds four
bounds and two overflow obligations in `main::serve`. The current Windows
gate requires 119 TLS goals and 847 total. The reviewed specification
subject is unchanged. The linked probe includes `SSL_set_hostflags`.
Both verified client modes reject a common name without a matching DNS
subject alternative name and reject partial wildcards. A matching
full-label wildcard succeeds.

The revised SDK comparison matched 70 imports and 259 observations across
eleven record layouts on both targets. The x86-64 [file audit](../formal/native/windows/FileIO.md)
covered six cancellation races, eight process exits and two failed barriers.
Eighteen client and eleven server cases exercise roots, client authentication,
protocol selection, timeouts and invalid credentials. The measured TLS object
matched all 47,616 bounded handshake histories with controlled provider
responses. The [crypto audit](../formal/native/windows/Crypto.md) passed
207 checks over 32 independent vectors spanning all nine operations.
The [Argon2 checks](../formal/native/windows/argon2.py) compare the pinned
implementation with 144 parameter cases and 36 permutation inputs.

On the Linux audit host with pinned Lean, Python's `cryptography` and a C compiler run
`python3 -B -m unittest discover -s formal/native/windows -p '*_tests.py'`.
The [translation validators](../formal/native/windows/Compiler.md) give
uniqueness of the encoded Core tree, finite input coverage and write graph
soundness for accepted translations in the two supported fragments. The
local replay checked `workspace` and `mask` from both targets. The scheduler
and file models cover worker accounting, cancellation, offset movement and
publication under explicit storage assumptions. The TLS audit compares
all 256 combinations of the four roles and six Boolean inputs with the
compiled admission decision. These checks leave the correspondence of
full compiled scheduler and TLS histories to the models open. The Argon2
lemmas cover parameter bounds and the 16-word permutation. The new proofs
cover the ChaCha20 block and the BLS scalar predicate. Complete provider
correctness, actual storage behavior through power loss and unbounded
progress of Windows I/O remain open.

The first open families for the wider Windows target are correspondence with all Core constructs,
compiler correctness beyond programs with individual entry proofs, and
the remaining ISA and runtime imports.
SDK comparisons, native instruction tests and I/O probes supply empirical
checks of the models. A proof against the CPU, loader and operating system
and an assurance level beyond S0 remain open.

## Handoff checklist

- [x] Require compiler proof replay before ordinary check, emission, build, run and test. Verify all seven acceptance packages with Lean hidden and reject false contracts, unsafe operations, unproven dependencies and unused assumptions before execution or publication.
- [x] Implement native proof production, independent replay, locked releases and profile selection for new packages.
- [x] Reject a changed witness even after recomputing its digest. Enforce the package policy, artifact digest, and executable reproduction in the native verification path.
- [x] Check arithmetic, fixed-width operations, sequence reads and updates, scoped quantifiers, option contracts and signed division against positive and negative cases.
- [x] Admit the recursive unsigned list sum only after checking its actual domain, body, arguments, default, and decreasing measure. Exercise mutations to each condition.
- [x] Qualify every acceptance package through a Lean-free release, independent verification, locked rebuild and its deliberate source mutation.
- [x] Smoke-test the locally packaged ARM64 macOS installer in a fresh home. Create and certify the starter, then independently replay all 28 transfer obligations using the installed binary with Lean, Lake and elan absent.
- [x] Check guarded integer countdowns in both validated Core and the regenerated declaration, including the right-hand side of each local binding. This admits 16 of the 26 recursive definitions in the Norito source closure.
- [x] Extend recursion checks to interval measures such as `end - start`. Six pinned declarations use this form, including `sha2::zeroed`. Check every path and the actual integer-to-natural termination measure.
- [x] Cover the other four recursion cases. Resolve the scoped decrement alias in `frame::word`, establish strict decrease for the division by 128 in `payload::groups` and `payload::var_bytes`, and verify the list-length measure in `literal::crc`.
- [x] Replay every obligation on both immutable Norito revisions. The signed package passed 2,747/2,747 and the earlier catalogue pin passed 2,791/2,791 with Lean and elan outside the tool search path.
- [x] Pass full policy checks, release, separate replay and locked reproduction on both signed Norito revisions (2,747 and 2,804 obligations). Reject the modified witness, incorrect frame alignment and wrong text write destination.
- [x] Compare all nine native releases with separately verified Lean releases. All 5,868 original propositions matched in order, and every reference witness was a Saniwa proof term. Both revisions and the seven fixtures had empty assumption ledgers. [Paired verification](../formal/lean/audit/NativeProof/cross_profile.py)
- [ ] Independently establish soundness of the trusted goal translation, recursive schemas, witness kernel and its interpreter against the source logic. [Independent audit and remaining correspondence proofs](native-proof-soundness.md)
  - [x] Connect ordered declarations and raw mixed scalar inputs to sparse matrices, exact witness weights and the fixed interpreter call. Check both acceptance and rejection through an installed compiler.
  - [x] Check the shared term-count and depth limits for complete mixed visits, including the equality-premise path. Exercise compound hypotheses that retain state from an omitted suffix.
  - [x] Match reachable scalar countdown arguments to the original operands and prove descent for positive constant subtraction and division by at least two.
  - [x] Consume every pruned cut in order, check the weighted matrices and transfer the prepared claim back to the original for matched scalar renaming and hypothesis selection.
  - [x] Recompute each released goal and evidence digest and the complete ordered native replay base from the production statement inventory. Check every object across the seven acceptance packages and both signed Norito releases.
  - [x] Check four SHA byte-offset assertions and two payload quotient assertions against each signed Norito release. The quotient proofs use the declared variable and the selected nonnegative premise from the original statement.
  - [x] Check the domain, return equations and unique interpretation of `payload::groups` for all integers against both signed releases. Changing the divisor to one, the recursive increment to two, or the default to one fails the audit.
  - [x] Match all closed contextual examples to the signed definitions, raw receipt bytes and concrete reader. This covers 217 examples on `5d44e692` and 220 on `00df9543`. Each original proposition passed standalone Lean kernel replay. Changing the writer definition, statement, expected ID, or evidence failed the corresponding check.
  - [x] Check all 16 failed-writer postconditions in each signed revision against the original branch test, writer and output buffer. Both revisions reject using the live-writer path to justify the failed-writer conclusion.
  - [x] Check 80 fixed-length and 16 minimum-length index claims against each signed release, including the selected source conjunct, exact array binder, literal index, canonical receipt and actual kernel result. All 576 wrong-array, endpoint and changed-byte controls failed.
  - [ ] Extend raw source correspondence to the remaining direct Ukehi constructors and failure paths. Compose the source implications for the contextual, bounds, list and other selectors exercised by signed Norito.
  - [x] Check every emitted recursive declaration, total return equation and actual call site on both signed revisions. All 26 declarations and 27 calls on `5d44e692`, and all 27 declarations and 28 calls on `00df9543`, passed. Each call proves the entire callee domain and strict descent. The newer revision adds `frame::continued`.
  - [x] Connect the return equation, domain, measure and recursive operand of `frame::word` to the authenticated Core on both pins. The scoped `last = count - 1` also supplies the byte index and shift count. Mutations to the domain, argument, rank and result produce counterexamples, and a dangling binder is refused.
  - [x] Reconstruct every recursive body, domain, measure, default and reached call from the signed Core. The earlier revision passed all 26 function equations and 27 guarded calls, and the newer one passed all 27 equations and 28 calls. Both reject substitutions of wrong slots, fields, widths, operands or results.
  - [x] Derive each nonrecursive specification function’s return equation from its signed Core and check it against the emitted definition, for every input. The older pin passed all 57 and the newer pin all 59, including all 12 nonrecursive dependencies of the recursive routines on each pin. Changed UTF-8, hash-width and payload-layout returns produce counterexamples. [Source and command](../formal/lean/audit/NativeProof/nonrecursive_core.py)
  - [ ] Prove that arbitrary future declarations admitted by each recursive schema preserve the resolved Core interpretation and the source meaning of their callees. The signed Core corpus is complete. [Core projection and release commands](../formal/lean/audit/NativeProof/recursive_core.py)
  - [x] Derive an assertion from the compiled guarded branch for all signed 32-bit inputs. Check the reached loop state, invariant, arithmetic safety, decrease and exit assertion for every unsigned 32-bit input in the scalar countdown fixture.
  - [x] Prove Ukehi’s conjunction, disjunction, guarded implication and guarded universal builders preserve their source conditions for arbitrary lists, atoms and bound values, including erasure of syntactic `True`. The audit detects five changed compiler rules. [Source and commands](../formal/lean/audit/NativeProof/goal_connectives.py)
  - [x] Prove that Ukehi’s implicit type condition describes the intended values at arbitrary nesting of arrays, slices, sequences, options, refinements and records. The proof covers all nine machine integer types, the distinct slice limits, and empty aggregates. It assumes resolved field projections, carrier types and refinement meanings. [Implicit domains](../formal/lean/audit/NativeProof/WellFormedDomain.lean)
  - [ ] Establish source-to-Core and source-to-Ukehi preservation for arbitrary programs, including statement and loop facts and the complete assumption inventory.
  - [x] Decode the raw certificate bytes into typed fields with an independent bounded reader. Check the inverse names for all 50 selectors and compare both readers on 110 controls and all 5,868 archived certificates.
  - [x] Prove the complete byte-to-certificate round trip and uniqueness for every encodable certificate with SHA-256-width digests. An accepted replay through any decoder also succeeds through the concrete reader with the same typed certificate and original goal.
  - [x] Reconstruct all 5,868 canonical statements from original ordered syntax, including binder identities and preferred spellings. Compare the resulting goal digests, complete replay base and witness identities with each release.
  - [x] Check the compiled canonical string writer on all 1,112,064 Unicode scalars. Lift that complete alphabet to arbitrary strings and pre-existing output buffers. Changing case in a control escape, the tab escape or the last escaped code point is detected.
  - [x] Prove that any nonempty suffix changes an accepted canonical certificate into rejected evidence. Check the append case even when the suffix is a second valid object or malformed UTF-8. Prove canonical member order for any enumeration of the certificate’s keys, including all eight combinations of optional fields.
  - [x] Match the independent printer to the extracted Rust carrier and operator rules for every nested carrier and all 15 infix operators. Five changed compiler rules break the correspondence proof.
  - [x] Prove that writing the typed certificate fields in sorted UTF-8 key order, formatting its signed integers, and enforcing the output size cap gives exactly the canonical encoding, including every refusal. The concrete byte reader recovers every encodable certificate with properly sized digests.
  - [x] Prove the outer Rust statement layout for arbitrary lists of premises and binders, including call order and printing errors. The source extractor, independent kernel, 11 altered rules and two discarded-error controls all passed. [Outer statement theorem](../formal/lean/audit/NativeProof/StatementFrame.lean)
  - [x] Connect the full derived serde certificate to the canonical byte writer for any typed witness, output size, field order and integer payload. Check the actual expanded serializer, 21 build cases and 12 mutations. [Serde correspondence](../formal/lean/audit/NativeProof/SerdeCertificate.lean)
  - [ ] Establish correspondence of the remaining Rust term-printing, selector dispatch and interpreter code with their models, including the compiled runtime. The serde schema, canonical byte writer, independent decoder, statement frame and carrier rules have independent proofs.
- [x] Run the scalar and paired-input pointwise mixing benchmarks through `--prove-result` with the native checker. The two public runs checked 34/34 and 39/39 goals and compared 65,535 output words with Rust. Changing the last multiplier, input index or loop increment reopened the prefix obligation in both variants. [Runner and commands](../examples/norito/benchmark/README.md)
- [x] Parallelize an ordinary checked map with a loop-invariant shift count. With `--runtime-shift --prove-result`, the compiler discharged 42 scalar and 47 paired obligations. Removing the shift precondition or changing the last shift blocks C emission. The benchmark covers all 64 legal counts. Removing a guard, swapping two capture slots or narrowing a mask in the emitted C fails the separate guard audit. [Benchmark and timings](../examples/norito/benchmark/README.md#single-core-and-automatic-parallel-execution) · [Guard proof and compiled controls](../formal/lean/audit/parallel_shift_guards.py)
- [x] Qualify both public typed Norito benchmarks. The installed `makoto-linear/3` compiler replayed the String and Receipt packages, emitted release C and rejected both false postconditions. Earlier checked and release runs on signed Norito `00df9543`, SHA-2 `cd075577` and SIMD UTF-8 `09845600` replayed all 2,838 String obligations and all 2,845 Receipt obligations with an absent Elan home. Returning 1 on a failed String write and returning 1 for an empty prepared Receipt batch each left the changed postcondition open. The historical `cf2f34d6` String runner reproduced its archived executable, SHA-256 `5608736b3e351b362fde0dac316b3a5bd5a7648d5f92d7faebdada26df708e4d`. [String benchmark](../examples/norito/benchmark/typed.md) · [Receipt benchmark](../examples/norito/benchmark/typed_batch.md)
- [x] Inventory the separate ARM64 qualification proofs and their use of Lean. The [qualification inventory](arm64-qualification-inventory.md) identifies the per-entry, whole-image, release and benchmark checkers and their retained evidence.

### Remaining source-soundness work

The package release and installer gates are complete. The open assurance item concerns arbitrary source goals. The independent audit describes each proved statement and the assumptions it still needs. [Audit and reproduction commands](native-proof-soundness.md#open-correspondence-obligations)

The Boolean traversal proof connects literals, negation, conjunction, disjunction, equivalence and implication over existing inputs to certificate replay. The compiled comparison checks every graph node and result index from 16 calls to the production term lowerer and distinguishes six compiler mutations. Two changes affect node allocation order while preserving the truth value. From `formal/lean`, run `bash audit/NativeProof/check.sh` for the full audit, or `python3 -B audit/NativeProof/boolean_traversal.py --mutations` with the audit modules built. Composing the traversal with production binder allocation, arithmetic leaves and partially lowered premises for arbitrary terms remains open. [Traversal proof](../formal/lean/audit/NativeProof/BooleanTraversal.lean) · [Compiled comparison](../formal/lean/audit/NativeProof/boolean_traversal.py)

| Area | Starting point for the next change |
| --- | --- |
| Regenerated source goals | Draft collection, duplicate refusal and statement inputs pass the independent [goal inventory proof](../formal/lean/audit/NativeProof/GoalInventory.lean). Assertion snapshots and guarded joins have a [branch proof](../formal/lean/audit/NativeProof/BranchGoal.lean). The [loop proof](../formal/lean/audit/NativeProof/LoopGoal.lean) checks clause order, both guards and ranking. Connect statement evaluation, binder types, definitions and the facts used at a loop cut to source semantics. Test changes against an original goal and a deliberately false one. [Ukehi](../crates/ukehi/src/enumerate.rs) |
| Translation rules | The [scheduler theorem](../formal/lean/audit/NativeProof/SchedulerStorage.lean) connects root polarity, allocation, worklist execution and the arithmetic witness check. Connect its graph atoms and binder encounters to the actual typed Ukehi input, then prove the remaining selectors’ source implications. The paired `00df9543` native release `88e0355b…993b79e` used 43 top-level selectors. It chose `direct` for 1,185 witnesses, `contextual` for 444, and `bounds` for 368. The Ofuda and evidence objects identify the exact goal and rule. [Rule dispatch](../crates/kamotsu/src/native_proof/mod.rs) |
| Recursive declarations | The checker reads the original argument and ordered keys at a reached call and proves a decreasing scalar measure for `n - c` and `n / d` when the observed guards supply the required lower bound. The compiled fixture covers two calls, both branches, and seven refusals. The signed Core audit proves the return equations, original path conditions and strict descent for every signed site, including aliases, intervals and list prefixes. Generalize the typed Core projection and the interpretation of nonrecursive callees to arbitrary admitted declarations. Run `python3 -B formal/lean/audit/NativeProof/countdown_occurrences.py`. [Argument theorem](../formal/lean/audit/NativeProof/CountdownArguments.lean) · [Emitted operands](../formal/lean/audit/NativeProof/CountdownOccurrenceObserved.lean) |
| Runtime correspondence | Keep the exact Core digest, typed decoder, host adapter and interpreter proofs in agreement. The optional audit exercises both successful execution and refusals. [Kernel audit](../formal/lean/audit/NativeProof/core_witness.py) |

For the direct translation rule, begin at `Lowering::term` in [lower.rs](../crates/kamotsu/src/native_proof/lower.rs). The logical visitor now derives its ordered node requests from raw Boolean syntax. The arithmetic leaf proof takes a finite signed row through normalization and insertion. The composed theorem starts with an empty graph, visits the claim and premises and uses the fixed Makoto checker’s accepted matrices to establish the original logical formula for every assignment. It covers a supplied table of affine tests, successfully translated premises and a permutation of all dense input columns. The installed compiler released and independently verified `x >= 0` implying `2*x + 1 >= 0`. Changing `+ 1` to `- 1` reopened `main::affine#s2.assert.1`. [Raw formula to kernel acceptance](../formal/lean/audit/NativeProof/RawAffineGoal.lean) · [Positive and negative matrices](../formal/lean/audit/NativeProof/DirectAffineCases.lean)

For variables and nested lets, the visitor now derives its binder reads from the term, including reads retained after an unsupported body. Starting with empty storage, two scoped integer operands produce their own rows and declaration-order columns. Replay through the four compiled checker functions proves a sibling-let equality for all integer assignments. Changing its right operand yields two counterexample branches. Each admits a concrete assignment, and every candidate weight vector fails on each branch. Scoped proposition premises also feed the scheduler directly. An unsupported premise can allocate a list-length fact before it is omitted. An invalid premise stops the run. [Scoped equality](../formal/lean/audit/NativeProof/ScopedEquality.lean) · [Positive and negative replay](../formal/lean/audit/NativeProof/ScopedEqualityCases.lean) · [Premise traversal](../formal/lean/audit/NativeProof/ScopedPremises.lean)

The compiled Rust and Lean comparison matched 36 calls in 16 scenarios and three complete goal translations. It distinguished 11 changed implementations. Four additional renderer controls distinguish ordinary substitution from explicit recursive lets. With the static modules built, run `python3 -B formal/lean/audit/NativeProof/direct_let.py --mutations` and `python3 -B formal/lean/audit/NativeProof/scoped_render.py --mutations`.

The stock compiler checked, built and ran three packages with Lean absent. The nested Boolean/arithmetic and guarded two-input packages each proved one assertion. The recursive package with a shadowed binding proved termination and its assertion. For each package a false edit stopped ordinary checking, building, execution and C emission at the changed assertion. Neither false edit produced a debug executable. Both valid releases passed separate verification and reproduced byte-for-byte under a locked rebuild. Run `python3 -B formal/lean/audit/NativeProof/scoped_package.py --kamotsu /path/to/bin/kamotsu --makotoc /path/to/bin/makotoc`.

A partially supported conjunction can allocate rows for its arithmetic left operand and a length gate while visiting its right operand. The checked visitor keeps those effects when a scoped suffix reports an unsupported term, and stops on an invalid suffix. Ten production comparisons checked the exact root, graph, cache, columns and length facts. The general case still needs a source-directed model for a failure inside either arbitrary operand and for nested sequence operations. [Compound premises](../formal/lean/audit/NativeProof/MixedPartial.lean) · [Production comparison](../formal/lean/audit/NativeProof/mixed_partial_cases.py)

The product comparison proof derives a concrete early exit from the two factors' coefficient rows. A nonlinear product omits its enclosing premise, retains the columns visited for both factors, and skips the comparison's right operand. The receipt theorem establishes the original claim for all typed inputs satisfying the original premises. In a source package with `x*y >= z` and `x >= 0`, ordinary compilation proved `x+1 >= 1`. Removing the second premise left a counterexample at `x = -1, y = z = 0`, and stopped checking, building and execution. The valid package also passed separate verification and reproduced its locked release. [Byte-to-source proof](../formal/lean/audit/NativeProof/MixedProductSource.lean) · [Compiler regression](../crates/makotoc/tests/cli.rs)

The direct mixed scalar audit now starts with the ordered binder declarations and raw Ukehi terms. It checks duplicate IDs, declaration and premise counts, carrier agreement and lexical scope. The source visitor builds its own rows, graph, roots and sparse matrices. For every admitted assignment, replay of all matrices establishes the original claim under its original premises. Run the comparisons below from `formal/lean` after building the static audit modules. [Declaration-to-replay proof](../formal/lean/audit/NativeProof/MixedSourceGoal.lean) · [Exact raw input and refusal controls](../formal/lean/audit/NativeProof/MixedParserCases.lean)

| Reproduction command | What it checks |
| --- | --- |
| `lake env python3 -B audit/NativeProof/mixed_declarations.py --mutations` | Declaration order, duplicate IDs, all carrier branches, and the 4,096-declaration and 128-premise boundaries. |
| `lake env python3 -B audit/NativeProof/mixed_integer.py` | 24 integer expressions and seven altered Rust implementations. |
| `lake env python3 -B audit/NativeProof/mixed_compare.py --mutations --cases` | All six relations, 72 comparison cases including 28 overflow refusals, and four changed rules. |
| `lake env python3 -B audit/NativeProof/mixed_scalar_cases.py` | 40 successful mixed terms matched on sort, root ID, every node and physical column. Seventeen malformed or unsupported terms were refused. |
| `lake env python3 -B audit/NativeProof/mixed_visit_limits.py` | Eight real goal traversals with a shared counter. 4,096 visits at depths up to 128 are permitted. Visit 4,097 and depth 129 are refused. |
| `lake env python3 -B audit/NativeProof/mixed_partial_cases.py` | Ten compound-premise visits including retained list facts, eager traversal under false and refusal of an invalid suffix. |
| `lake env python3 -B audit/NativeProof/scoped_visits.py --mutations` | The exact state and counter at the first refused visit, including limits reached after a premise is omitted. The observer compares 66 term calls and ten whole-goal search and replay pairs. |
| `lake env python3 -B audit/NativeProof/sparse_goal.py --mutations` | Exact matrices, witness verdicts and traversal limits for mixed goals, including six product cases, four nonlinear-product limit cases and nine altered implementations. |
| `python3 -B audit/NativeProof/mixed_receipt.py` on an ARM64 Mac | Ordinary compilation accepts the affine, guarded and product assertions and rejects their false edits. Independent replay connects the 263-, 263- and 270-byte release witnesses to the original assertions for every admitted assignment. |
| `python3 -B audit/NativeProof/branch_execution.py` | For the guarded fixture, derive the range and branch premises from its compiled Core. Check both arms, operand order and asserted constant against the released certificate and the reference interpreter. |
| `python3 -B audit/NativeProof/loop_execution.py` | Check the five released countdown obligations, every reachable scalar loop state and its exit assertion for every `u32` input. The guard and assertion mutations fail compilation. |
| `python3 -B audit/NativeProof/loop_goals.py --mutations` | Check the initialization analysis and reject three changes to the mask. Five changes in the order, polarity or direction of the obligations must fail the Lean proof. |
| `python3 -B audit/NativeProof/loop_cut.py --mutations` | Check the 41 loop cut rules and the reviewed Rust source, including the rules-1 restrictions on recursive folds. Test ten changes to the Rust source and each of the 41 Lean flags. |
| `python3 -B audit/NativeProof/runtime_rvalues.py`, `runtime_frames.py` and `runtime_entry.py` in the same directory | Check borrowed reads, moves, detaching writes, projections, ordinary call depth and the initial fold stack. The three scripts reject 6, 10 and 13 source changes respectively. |
| `python3 -B audit/NativeProof/runtime_refinement.py --mutations` | Check the interpreter's initial state and the host verdict. Reject interior mutability in Core, including in the local-slot trace. |
| `python3 -B audit/NativeProof/bounds_receipt.py` | Relate a released remainder bound to the original integer assertion. Check its canonical evidence and the concrete counterexample to `(x as int) % 7 < 6` at `x = -1`. |
| `lake env python3 -B audit/NativeProof/pruned_receipt.py` | Compiles the production abstraction, cut replay and witness search. Compares both sets of declarations, claim and hypotheses, exact branch rows for cuts `[1]` and `[2,3]`, and refusal of altered source, weights and cuts. |

Run the execution audits from `formal/lean` after building their dependencies.
Both accept `--kamotsu`, `--makotoc` and `--harness` to select release drivers
and a Kamotsu library test executable built from the same sources. For an
isolated Lean build, pass `--lean-bin` and `--lean-path`. The audit uses that
Lean installation for the generated theorem and its independent replay.
The native build and verifier run with Lean absent from their search path.

With Lean, Lake and Elan absent, the installed compiler checked `main::compare#s1.assert.1` in an unlocked, profile-free package. Its assertion was `ordered ==> 2*(x as int) - 2*(y as int) + 1 >= 0`, with `ordered = x >= y`. The release carried one witness and an empty assumption ledger. Verification and a locked rebuild in a second directory reproduced the executable, evidence, certificate and lock. Substituting `- 1` for `+ 1` reopened the assertion at `x = y = 7`.

The identity audit regenerates the original statement at every obligation, computes its goal digest and the package-wide replay base, and checks each evidence object against that position and identity. It matched 317 acceptance obligations and both signed Norito inventories of 2,747 and 2,804 obligations. Run `python3 -B formal/lean/audit/NativeProof/receipt_identity.py --package PATH --ofuda FILE` on a verified native release. Duplicate or reordered goals, changed definitions, mismatched evidence and altered bytes are covered by seven refusal controls. [Byte framing and positional theorem](../formal/lean/audit/NativeProof/ReceiptIdentity.lean) · [Release audit](../formal/lean/audit/NativeProof/receipt_identity.py)

To check the production statement printer from raw syntax, run `python3 -B formal/lean/audit/NativeProof/statement_syntax.py --package PATH --ofuda FILE`. The independent model shares the declaration-wide counter across the claim and all premises. It checks every emitted binder name as well as the exact UTF-8 statement and the regenerated receipt identities. [Executable printer](../formal/lean/audit/NativeProof/StatementPrinter.lean) · [Release comparison](../formal/lean/audit/NativeProof/statement_syntax.py)

Run `bash formal/lean/audit/NativeProof/check.sh` from the checkout to reproduce the formal and compiled checks. For the production translator regressions alone, run `cargo test --locked --offline -p kamotsu --lib native_proof::lower::tests`.

### Signed Norito qualification

These checks take the original package and its matching Ofuda. The SHA audit covers two assertions each for SHA-256 and SHA-512 output bytes. The quotient audit covers `payload::groups` and `payload::var_bytes`. Together they check 12 archived certificates over the two signed revisions. The recursive audits check the raw `payload::groups` operands and every typed emitted declaration. Add `--inventory FILE` to `recursive_domains.py` to save the result for each declaration and call.

```sh
python3 -B formal/lean/audit/NativeProof/contextual_receipt.py --package "$pkg" --ofuda "$ofuda"
python3 -B formal/lean/audit/NativeProof/contextual_closed.py --package "$pkg" --ofuda "$ofuda"
python3 -B formal/lean/audit/NativeProof/scoped_word.py --package "$pkg" --archive "$ofuda"
python3 -B formal/lean/audit/NativeProof/quotient_core.py --package "$pkg" --archive "$ofuda"
python3 -B formal/lean/audit/NativeProof/length_bounds.py --package "$pkg" --ofuda "$ofuda"
python3 -B formal/lean/audit/NativeProof/signed_bounds.py --package "$pkg" --ofuda "$ofuda"
python3 -B formal/lean/audit/NativeProof/raw_bound_facts.py --package "$pkg" --ofuda "$ofuda"
python3 -B formal/lean/audit/NativeProof/countdown_domain.py --package "$pkg" --archive "$ofuda"
python3 -B formal/lean/audit/NativeProof/recursive_domains.py --package "$pkg" --archive "$ofuda"
python3 -B formal/lean/audit/NativeProof/recursive_core.py --package "$pkg" --archive "$ofuda"
python3 -B formal/lean/audit/NativeProof/nonrecursive_core.py --package "$pkg" --archive "$ofuda"
```

Frozen ARM64 compiler build `95368c4d18528cd5e6085aec9d8bc33362ab8ed26987bf18cff870d37e982082` passed 178 native proof unit tests, 13 ordinary release tests and both opt-in signed release tests. Its executable SHA-256 was `e1442e8f5621ae304b20710cd9a4bcdceedbe67510a3ed9992bc8ea69507091a`. The seven acceptance packages replayed all 317 obligations. Across all nine releases, every source obligation ID, class, span, digest, dependency and status matched build `4f81ace6`. The selector, steps and weights also matched for each of the 5,868 witnesses after removing the build-specific base digest. Both signed packages had empty assumption ledgers, passed independent verification, reproduced their witnesses under a locked rebuild and rejected the changed evidence and source contracts. Lean, Lake and elan were absent from the native commands’ search path.

| Signed revision | Proved | Ofuda SHA-256 for build `95368c4d` |
| --- | ---: | --- |
| `5d44e692` | 2,747/2,747 | `1294baf1c47c37df3dbc3af1cb9a93446bd6eddb3cc89d5dc56f85bead9c1f2a` |
| `00df9543` | 2,804/2,804 | `4daeb9c160a5bdd8eb490e019d9c20ed3d653ce53f95ecd5690876f54546bf5a` |

Frozen Kamotsu `f6f46672…989d9201` passed both signed regressions after the checked-mode scheduling change. Each revision passed independent verification before and after its locked rebuild with an empty assumption ledger. The checker rejected rehashed false evidence and both changed source contracts in each case. The seven acceptance fixtures replayed 317/317. All 2,804 ordered obligation IDs and replay statuses on `00df9543` matched the preceding coverage report.

| Signed revision | Replayed obligations | Ofuda SHA-256 for this build |
| --- | ---: | --- |
| `5d44e692` | 2,747 | `6aafc185302a21d41b403cdfdc541c9e0177a6c81c7ac5977f2c06fa2fa822f9` |
| `00df9543` | 2,804 | `58287b87c5fa9873263eed479153fb8e7037737f2ad9c4c9ad71630f2d8619cd` |

Reproduce the signed runs with `cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored`. Run `cargo test --release --locked --offline -p kamotsu --test parallel_loops` for scheduling and scalar fallback, and `cargo test --release --locked --offline -p makotoc --test cli` for ordinary compiler admission.

The ARM64 installer build `4f81ace6…bd3e4d` and the pinned Lean verifier independently accepted all 2,804 ordered source obligations on signed Norito `00df9543`. Both assumption ledgers were empty. The native Ofuda digest was `88e0355b3998e22c79c547d50e8a0b99e6a71f6853a74e5c6a79863df993b79e` and the matching Lean Ofuda digest was `08677d7e6a39a90cc4bf2330c2dd956f2c716e3044ac12b1fe38536bab053161`.

On `5d44e692`, native Ofuda `9f58958af28be66f650463c6b7e7d3e9cd8c1b11ec7fcbd5335cc9db7ed3295d` and Saniwa Ofuda `9341e1620f45a7620ee7aa16d1ee35eb20c929c933f678f11d94761a6f098d1b` agreed on every original statement, class, span, dependency and status. A clean second Saniwa build reproduced the Ofuda and all 2,747 proof objects byte for byte. The two archives supplied 2,744 candidate proof terms. Saniwa checked those against the regenerated statements and produced the last three using the original tactics. With the seven acceptance packages, all 5,868 reference objects contained Lean proof terms. The native receipts exercised 42 top-level selectors on `5d44e692`, 43 on `00df9543`, and 43 across all nine packages. These counts describe the published corpus. The four general correspondence tasks remain in the checklist above.

For the older revision, supply the original three package exports, both archived Saniwa releases with their adjacent evidence directories, and a fresh cache path to the helper. Use the frozen `4f81ace6` compiler and its own `formal/lean` sources. The paired check verifies each bundle and writes an entry for every obligation. [Candidate preparation](../formal/lean/audit/NativeProof/historical_lean_candidates.py) · [Paired verifier and controls](../formal/lean/audit/NativeProof/cross_profile.py)

```sh
python3 -B formal/lean/audit/NativeProof/historical_lean_candidates.py \
  --native "$native_ofuda" --old "$historical_lean_ofuda" --recent "$updated_lean_ofuda" \
  --packages "$packages" --lean-sources "$frozen/formal/lean" --cache "$fresh_cache"
KAMOTSU_EVIDENCE_CACHE="$fresh_cache" "$kamotsu" --package "$packages/norito" build --release --lean-proofs
python3 -B formal/lean/audit/NativeProof/cross_profile.py --package "$packages/norito" \
  --native "$kamotsu" "$native_ofuda" --reference "$kamotsu" "$packages/norito/target/release/norito.ofuda" \
  --selector-report "$report" --mutations
```

Build `f1fc2907…2f955` checked the signed-revision example under `makoto-linear/3`, released and independently verified all 2,814 obligations, reproduced its locked binary, certificate and lock, and printed `Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` All 2,814 original propositions matched the separately checked Lean certificate from the same source. The same native build released, independently verified and reproduced the shipped `parallel-map` (63 goals) and `scalar-text` (69 goals) packages with the Lean tools hidden.

Signed Norito `00df9543`, with SHA-2 `cd075577` and SIMD UTF-8 `09845600`, passed all 2,804 source obligations across 409 source files. Independent Lean-profile and native-profile verification regenerated identical Core and source goals with an empty assumption ledger. The frozen native compiler (`3b226f23…b2495b`, Kamotsu) reproduced all 2,807 files in its locked release. The released library Core is `sha256:f578fa16548253868a9e55483144320685cb8c29185eaa7d3a96c55f2ba6c79b`. The catalogue at `110d6d3` pinned this signed three-library closure. The current catalogue keeps Norito and SIMD UTF-8 and advances SHA-2 to `234a3df9`. Fresh GitHub checkouts passed all three revision and tracked-file SHA-256 checks. The signed SHA-2 prefix work is [commit `cd075577`](https://github.com/soramitsu/makoto-sha2/tree/cd075577ea22a764a9f4b30b2224db24146948c1) on `master`. [Optimized ARM64 evidence](../formal/native/README.md#optimized-release-qualification)

The installer build `8c868ef3…d0068` independently reproduced the updated signed library and its 2,804 evidence objects, certificate and lock. Rehashing a false witness, changing frame alignment and moving the text write each failed the regression. The example also passed release, independent replay of 2,814 witnesses and execution. Its verifier reproduced the ARM64 executable `4c6447d06ecadf217298edb5717e60799b8bec5989306622e585c398b8894d48`. The library Ofuda was `40fe2308f7c05a9bbe00083631de454e4152d71a1458c4fdbe38a560636d8e31` and the example Ofuda was `0cee0dfd4cab1da5d3daea9b0c54aa3a957d348835fa98daaa1fd9a5e9f0a8f0`.

The `makoto-linear/2` build with the audited Core digest check and the binder-name fix, `8c868ef3a8bfc01b0b98a42e43cbc6f6588a36bcd0823a152cdf21b00a5d0068`, passed the complete signed release regression, including both verification processes, the locked rebuild and all three mutations. It also replayed the 2,791-obligation catalogue and all 317 obligations in the seven acceptance packages. Each acceptance release, locked rebuild and negative source control passed. The signed binary example released with 2,757 witnesses and its independent verifier reproduced the executable. Its Ofuda digest was `7cbf1affeb0cd93988a2d905929be1a11fb5f116c253ff7d18a831f27e531f12`. All 2,757 goal IDs, proposition digests and replay statuses matched the build before the binder fix. All 2,791 catalogue obligation records also matched.

All 26 recursive declarations and all 2,747 obligations at the earlier signed Norito revision `5d44e692` passed native replay. The complete run includes the linked SHA-2 and SIMD UTF-8 code and every source example and assertion. Advancing a map entry to the key’s end instead of the value’s end left `collections::next_entry#s38.postcondition.1` open. Reading a signed byte as unsigned left `payload::read_signed#s19.postcondition.1` open.

- [x] Replay the prefix reader and writer and both array-reader returns. The signed prefix routines replayed 29/29 and 51/51. Returning zero after decoding or storing zero for the terminal quotient reopened the corresponding successful return.
- [x] Replay all 32 obligations for `payload::write_array`. Changing the length header from 1 to 2 left its loop invariant open.
- [x] Replay `payload::put_tagged`. Moving its tag store one byte forward into the prefix reopened its successful return.
- [x] Replay the backpatch invariant and successful return of `payload::finish_field`, including the overlapping copy and zero-shift paths.
- [x] Replay the signed malformed-frame, streamed-header, literal CRC and text assertions.
- [x] Replay all seven obligations comparing prepared and in-place frames. Changing the second payload byte from 9 to 8 reopened the buffer equality.
- [x] Replay the successful return of `frame::write_frame`. The checker verifies the shift between the payload and frame checksum intervals, the bytes copied at each offset and the preserved bytes outside the frame.
- [x] Confirm complete linked SHA-2, SIMD UTF-8 and collection coverage in the full signed package run, including the map-entry boundary assertions.
- [x] Qualify both signed revisions with `cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored`. Each test exports its three pinned source repositories and checks the inventory and all obligations, verifies the released Ofuda in separate processes before and after a byte-for-byte locked rebuild, and exercises evidence and source mutations.

## Compiler admission and native execution

- Ordinary compiler commands enforce public specification and example requirements, proof-kernel restrictions, capability ceilings and the requested assurance stage across the linked source packages. [Compiler admission](../crates/kamotsu/src/compiler.rs) · [CLI regressions](../crates/makotoc/tests/cli.rs)
- `read_byte` is verified for every byte or EOF response. Call-scoped scratch buffers start with their exact zero-filled contents. Native certificates record the corresponding input-progress and storage assumptions for packages that use them. `os_wipe` has a compiler-owned byte-store implementation. [Input checks](../crates/kamotsu/tests/binary_input.rs) · [Scratch and wipe checks](../crates/kamotsu/tests/host.rs)
- External file, socket, TLS and crypto operations still require effect contracts and a native runtime covered by the artifact guarantee. The compiler identifies and refuses those operations during goal generation. [Host ABI](../crates/makoto-core/src/host.rs)
- Eligible pointwise loops can execute across cores after source proof replay, dependency analysis and runtime range checks. Lean checks chunk coverage, preservation of read values, the pointwise output contract for every worker order, the worker's unsigned chunk arithmetic and the byte-distance comparison used to rule out overlapping writes across iterations. Signed right-shift maps use the scalar helper in workers. Its word-level proof covers 8-, 16-, 32- and 64-bit values and every unsigned 32-bit count. The native regression compares checked faults and dispatches a 65,535-word signed map. The S0 recognizer and machine-code translation remain trusted. [Signed shift proof](../formal/lean/audit/ParallelSignedShift.lean) [Checked-map theorem](../formal/lean/audit/ParallelMap.lean) · [Guard and schedule proofs](../formal/lean/Makoto/NativeLoops.lean) · [Chunk arithmetic proof](../formal/lean/audit/ParallelChunkWords.lean) · [End-to-end native test](../crates/kamotsu/tests/parallel_loops.rs)

- The Darwin ARM64 Norito streaming proofs cover the protocol-default and bounded header, arbitrary-seed CRC and bounded field backpatches. The signed-library checks now cover owned UTF-8 assignment, stateful field and byte writes, and the public compact Text encoder’s complete frame or unchanged caller heap on refusal. The complete Text encoder proof follows the argument registers into the linked CRC helper and checks every physical return across the full owned Text range. Whole-package source-to-machine refinement remains open. The benchmark results and per-image inventories identify the exact binaries and outstanding native obligations. [Norito release proofs](../formal/native/README.md) · [Prevalidated string measurements](../examples/norito/benchmark/typed.md)

## Acceptance fixtures

Cross-checkout witness reuse is exercised by `cargo test --locked --offline -p kamotsu --test shared_witnesses` on arm64 macOS. A warm native release of `transfer` replayed all 28 obligations with zero searches and reproduced the cold release bytes. [Two-checkout measurements](design/kamotsu-package-management.md#transfer-release-in-two-checkouts)

| Package | Obligations | Deliberate mutation |
| --- | ---: | --- |
| transfer | 28 | Remove the credit overflow guard |
| mask | 11 | Replace XOR with OR |
| fill | 54 | Write one element past the requested range |
| codec | 52 | Swap the byte positions in the decoder |
| divrem | 42 | Remove the signed minimum divided by minus one guard |
| search | 53 | Stall an iteration of binary search |
| ledger | 77 | Credit one extra unit |

All seven packages release and independently verify with native proofs, covering 317 of 317 obligations. The integration tests run in disposable package directories with an absent
`ELAN_HOME`. On the supported Apple silicon build host they verify executable artifacts.
Other hosts use the library artifact where the executable build recipe is unavailable.
[Native release tests](../crates/kamotsu/tests/native_proofs.rs)

The legacy Lean codec profile also replayed all 52 goals. Independent verification
accepted the artifact before and after a locked rebuild. Swapping the decoder's
byte positions left its postcondition open and prevented release.

## Linked Norito coverage

Coverage replays each actual witness. The JSON report records the selected translation for each accepted obligation and the first refusal for each open obligation.
Native compiler acceptance requires both base admission and complete replay. The checker
replayed **2,747 of 2,747 obligations** on the signed Norito revision
`5d44e69281dcc1b52056e0fe1913ba0489f5c8ad`, source tree
`sha256:96f72271f72daf68df85f85274468884a716c06266a41fbafa200ba87a462f23`. All 26 recursive declarations pass admission.
Ten independent source mutations to the interval, alias, quotient and sequence
measures each caused the changed declaration to be refused. The native coverage report SHA-256 was `f1cda518a3bde6362b0afddc1993d5923b4bb3954ade317e9b7ba08e19932cf4`. The binary in `examples/norito` has ten additional entry-point obligations.

Targeted native replay subsequently accepted all 94 `sha2::compress` obligations, all 82 `sha512::compress` obligations and all 60 `simdutf8::utf8_words` obligations. The selected `sha512::finalize` run accepted all 34 obligations, including the postcondition relating the loop's eight-word state to the specified final state. The separate SIMD UTF-8 package subsequently proved all 305 obligations and independently verified the released artifact, including all 148 for `valid_utf8`. Its locked rebuild reproduced all 305 witness files, the lock, the Ofuda and the library artifact byte for byte. Changing the three-byte lead to require three continuation bytes left `s43.postcondition.7` and `s78.invariant_entry.8` open. Both payload digit lemmas passed in full, with 34 obligations for `append_digit` and 20 for `digits_le`. Incrementing the recursive quotient left `digits_le#s4.assert.1` open. Swapping the high and low length words left `sha512::finalize#s51.postcondition.3` open. Use a disposable package copy for selected-item runs because `prove` updates its lock.

The signed `literal::prefix_crc` item replayed all 40 obligations. Changing the input byte shift from 8 to 7 left the inner loop entry invariant at statement 12 open.

## Current Norito library pin

The catalogue at `110d6d3` pinned signed Norito `00df9543`, SHA-2 `cd075577`
and SIMD UTF-8 `09845600`. The current catalogue advances SHA-2 to `234a3df9`;
the measurements in this section used `cd075577`. The installed version 3
checker accepted all 2,804 obligations for the library and all 2,814 for the
executable example. That checkout also supplied the examples required by the
public String and Receipt benchmarks. Their `typed.py --release` runs verified 2,838 and 2,845
obligations, respectively, during both Core and release C emission and passed
their comparisons with Rust. [Catalogue](../libraries/sources.toml) ·
[Typed benchmark commands](../examples/norito/benchmark/typed.md)

On fresh Git exports of those pins, `proof-coverage` matched the earlier
signed report on every obligation ID, in order, with zero open goals and zero
unadmitted definitions. Version 3 selected `pointwise_store` for
`sha512::finalize#s35.invariant_preserved.2` and
`literal::format#s38.invariant_preserved.2`. The other 2,802 selectors matched.
The `110d6d3` catalogue bundle contains 409 files across three packages. To
reproduce it, set `KAMOTSU_TEST_CATALOG` to that revision's
`libraries/sources.toml`. Its canonical source lock is `sha256:8c70f18d65d31e35fe7ff70c0195c07f06cca738088698395e8e1a4b0d15873e`.
[Bundle and relocation check](design/kamotsu-package-management.md#relocated-norito-source-bundle)

The version 3 verifier accepted signed Norito’s 2,804-goal Ofuda
`88e0355b3998e22c79c547d50e8a0b99e6a71f6853a74e5c6a79863df993b79e`.
The matching Lean verifier accepted Ofuda
`08677d7e6a39a90cc4bf2330c2dd956f2c716e3044ac12b1fe38536bab053161`
on the same package. The two certificates agree on every original proposition,
in order, and both have empty assumption ledgers. Version 3 also verified the
earlier 2,747-goal native release. Both native locked builds reproduced their
artifacts, certificates, locks and individual witnesses byte for byte.
[Cross-profile check](../formal/lean/audit/NativeProof/cross_profile.py)

### Earlier Norito library pin

Standalone native coverage replayed **2,791 of 2,791 obligations** for revision
`cf2f34d629a25e3f4bf0e9151d8e8cd38c62d571`. All linked definitions passed admission.
Native replay accepted every source goal. The catalogue’s separate public-example policy is described below.
The linked source tree was
`sha256:72939f75202fbaece2d6c4f98a87645c2293f4db9bffef732dba587b80903ae2`.
The run used disposable Git exports of the pinned Norito revision, SHA-2 revision
`b6d8dbc248bc61a219b3a70238fa664677696983` and SIMD UTF-8 revision
`09845600b07faa44e04d6ef9d793fef046bf02f1`.

To compare this source inventory and compiler Core with a relocated exact-pin bundle,
run `cargo test --release --locked --offline -p kamotsu --test source_bundles pinned_norito_bundle -- --ignored --nocapture`
with the three repositories available under `libraries/`. The package-management
qualification records the bundle's lock digest and the independent Git archive comparison.
[Relocated Norito source bundle](design/kamotsu-package-management.md#relocated-norito-source-bundle)

The frozen Kamotsu build was
`sha256:38c6dc2033b7b66dd40e6703627106b9727d570fc600bcce05aff54f0e261f16`.
The native coverage command regenerates the goals without indexing Lean proof scripts.
Native release and verification still bind those files as part of the source inventory.
The per-goal report SHA-256 was `9a5878d1a331e575cb6ca8f66fc33e6b2ffdaacf34afd2a2f9f0b2bf75f5f4d5`.

A later item-level run on the same pin proved all 12 obligations for
`text::write`, including the return postcondition. Changing the text copy
destination from the first byte after the length prefix to the start of the
prefix left exactly `text::write#s35.postcondition.1` open. Both runs used
build `sha256:de9910dfccd3088ec62871e8c387318b5cc2711028935411af3156c193e3279b`
with Lean and elan outside the tool search path.

A separate guarded read-equality run proved 84 of 85 obligations for
`frame::write_header`. It recovered `#s40.invariant_entry.5` from the previous
item run. Moving the flag write from index 39 to `start` left that invariant
open. The binary also proved `frame::write_word#s1.invariant_preserved.3`.
Moving each word store one slot past its intended destination left this
outside-write invariant open. These item runs used build
`sha256:e4292c026a5a2e49299db8c49b46e2d805f32ceabc487ca74d09bf80b9ea8e23`.

The checked byte-store and recurrence build
`sha256:f9b6eed30326a7a9d52f8967a64a80df990b2f4841f59da9de786681a4b8cb4b`
proved all **85** `frame::write_header`, **35** `frame::write_word` and
**19** `frame::crc64_xz` obligations on that same source tree with Lean hidden.
Moving each byte store one slot forward reopened both byte-content loop
invariants and an index bound. Flipping an extra bit when adding a byte to
the checksum left exactly `frame::crc64_xz#s3.invariant_preserved.2` open.
An earlier build also rejected changing the header’s fixed-layout flag to 1
and changing the word model’s byte shift from eight bits to seven.

Build `sha256:7cff69ca977b72df67ba1a9c91e91778156281bcbdd0a9136101240e846aa955`
proved all **36** `frame::inspect_header_bounded`, **21** `frame::seal_frame`
and **10** `payload::write_wide` obligations. Allowing flag 3 in place of 2
reopened both the rejected-header and successful-header postconditions.
Flipping one checksum bit before sealing reopened both successful-return
postconditions. Overlapping the high and low word stores by one byte left
exactly `payload::write_wide#s11.postcondition.1` open. On the same source
tree, reversing the padding-byte check reduced `frame::open_frame` from
**16/16** to **14/16** in build
`sha256:7ce05dfd4a596fd2b442746237c9b8bf6b76357c8850d6b9e3469868b44758ae`.

Build `sha256:5236fb4a595d343a8ed08403a08273b3b9c95eb666645d5956a282e3e37d018e`
proved **27/28** `payload::finish_field` obligations, including the shifted
copy invariant. XORing its stored byte with one reopened that invariant and
left the successful return open, for **26/28** proved.

Build `sha256:92c8d63888669ddc9ac6c8b425af3906e9bbc10823119a9172b78d259fc2cb7e`
proved **6/6** `payload::put_tagged` obligations. Moving the tag store from
`at` to `at + 1` overwrote a prefix byte and left the successful postcondition
open, with **6/7** proved.

Build `sha256:5a0d5e8b754ad6045dbb819aa9861ccfe4a1af9beefd823fa1a576a484686bee`
proved **28/28** `payload::finish_field` obligations. The same XOR mutation
left precisely the shifted-copy invariant open, with **27/28** proved.
Returning one byte beyond the actual end left precisely the successful
postcondition open, with **28/29** proved.

### Installed toolchain measurement

The local `0.1.0-proof-compiler.4` Apple silicon archive (SHA-256 `ace3a24b590688b38f22f2e4a15a41c6ecf48a23d27f5dffad6ba96105fd397b`) includes the checked-mode runtime-shift optimization. The installed compiler replayed the 42 scalar and 47 paired source obligations before C emission. Both generated kernels matched Rust on 65,535 words for all 64 legal shift counts. Ordinary `kamotsu build` also linked and ran standalone examples with shifts 32 and 63, proving 50 and 55 obligations respectively. Both executables retained the system dispatch import and returned the expected values at both ends of the array. Deleting the loop's shift bound in either package blocked checking, Core and C emission, building and execution. [Benchmark and reproduction commands](../examples/norito/benchmark/README.md#single-core-and-automatic-parallel-execution)

The locally packaged Apple silicon `makoto-linear/3` build `f1fc2907ef078c5721fd293aa4a9a4b1215c26e02ff1f7ca077508916cd2f955` installed and ran in an empty home without Lean, Lake or Elan. Both installed compilers checked the starter. Kamotsu released an unlocked package with its profile line removed, verified its certificate in a separate process and reproduced its locked release. The same binaries passed both pointwise benchmarks and rejected the changed multiplier. The ARM64 archive SHA-256 is `6969b2608d4d2ef7e04b3a36e183d76825eb85c0e19b403382ef98c2a4b3b0c2`. The corresponding 293-entry compiler source archive SHA-256 is `a92e735f13bc4989a4a60e64896b963b0e5df2c601d5ad235399048f9fd9fb53`.

Distribution `0.1.0-proof-compiler.3` uses `makoto-linear/3`. Its build is
`sha256:4f81ace63321720fc943440bb58aa5a4699cc2639e23e51ca339f1679bbd3e4d`.
The ARM64 macOS archive SHA-256 is `6c4870a12a6f3f725da2e600b1056722616f55addce99f2407d81fddbea94e8d`.
On ARM64 macOS, the installed compiler checked all seven acceptance fixtures
(317 obligations) and the parallel-map executable (63). Each package passed
separate verification before and after a byte-identical locked rebuild. The
installed map executable invokes `dispatch_apply_f`. Both timed mixing variants
also ran with Lean and elan absent and an empty evidence cache. The compiler
replayed all 34 scalar and all 39 paired-input obligations while emitting Core
and C. The resulting workers matched all 65,535 words from serial Makoto and Rust.
[Benchmark commands](../examples/norito/benchmark/README.md#single-core-and-automatic-parallel-execution)

The independent dispatch audit links the production grain and C callback arguments
to a partition of the input. Its theorem preserves the scalar output contract for
all callback orders under the checked memory-range conditions and synchronous
dispatch semantics. Reproduce it with `python3 formal/lean/audit/parallel_dispatch.py`
after building the Lean library. [Dispatch proof](../formal/lean/audit/ParallelDispatch.lean)

Run `python3 formal/lean/audit/parallel_guards.py --makotoc /path/to/makotoc`
to check the alias guards emitted for the scalar and paired loops by a particular
compiler binary. The audit rejects a missing check for the second input and a
comparison that treats the number of elements as a byte count. [Guard proof](../formal/lean/audit/ParallelGuards.lean)

The earlier `makoto-linear/2` Apple silicon installer archive with SHA-256 `7b9436fd4b074a5194ea3805aa24f9a8ad0fa0b9b1e561e9d1b665db31699903` contains compiler build `474380aa3b3795914055f452ad096651728113b34f17cbeefc563ba98cc4bd8b`. In a fresh home without Elan, Lean or Lake, its installed binaries checked and ran the starter and released a package with no manifest profile. That package passed independent verification and a locked rebuild. The installed compiler also checked the scalar and paired map programs (34 and 39 obligations) and rejected a changed multiplier.

The earlier locally built Apple silicon archive with SHA-256 `0f19d32adabdc43cc5c20a298701a8394ee85bac93767f9ff9725ac26122bd76` passed the real installer’s `--from-dir` path in a fresh home. With the proof tool search path limited to `/usr/bin:/bin`, its default starter completed `check`, `run`, native release and separate verification. The starter’s Ofuda selected `makoto-linear/2`. The same installed build released a disposable copy of `transfer` and the verifier replayed all 28 stored proof objects with the evidence cache disabled.

#### Earlier packaged compiler

The ARM64 macOS compiler in `0.1.0-proof-compiler.2` reports build
`sha256:751f006cefced96fa5a3c36d8d112d4025036e1a8c0d3933335e7938f5736156`.
With Lean hidden and the evidence cache disabled, ordinary `check` replayed all
**2,804** obligations for the corrected local Norito library using
`makoto-linear/2`. Ordinary `build` replayed all **2,814** for the binary
and the executable decoded its 51-byte frame. The same compiler replayed the
seven acceptance packages (317 goals) and the parallel map (63 goals).
Removing one addition from the map left its loop invariant open and stopped
code generation. Version 2 checks the derivation fields specified in
[Appendix A3](../kotowari/A3-native-linear.md).

Independent verification accepted the corrected library's Ofuda
`f405711c695621abefe5ca650bc418a830f6bbdd68880f671451cf8becde53e3`
before and after a locked rebuild. The rebuild reproduced the library artifact,
the certificate, the lock and all 2,804 evidence files byte for byte. The parallel
map also reproduced its 63 evidence files and executable, which imports
`dispatch_apply_f` and returns success.

The ARM64 macOS archive in distribution `0.1.0-proof-compiler.1` reported build
`sha256:ace440b3a19511a111da72da01f8583d9d973a548d569d86c5089385a3160e7c`.
It replayed **2,451 of 2,791 obligations** for the same catalogue pin and source tree,
with **340 obligations open** and all recursive definitions admitted. The packaged build
uses an earlier frozen solver snapshot than the source-tree measurement above.

The installed `makotoc obligations` enumerated all 2,791 goals. `kamotsu explain`
reported the first open goal, `sha2::rotr#d.spec_wf.2`, and `kamotsu audit` passed with
the legacy Lean sidecars present. The commands preserved the package lock. The native
coverage report SHA-256 was `cb860778d363352e186657f6adc4038b730ad715035ed590dd3e35b6be0d6596`.

With the corrected local Norito and SHA-2 sources, this same installed compiler
passed ordinary `kamotsu check` for all 2,804 obligations. It replayed 2,464
natively and 340 with Lean, preserving all three package locks. The SHA-512
padding proof unfolds the prefix model used by the current implementation.

### Local library examples

The corrected local package passed a native release and independent verification of **2,804/2,804** obligations. The binary built against it passed **2,814/2,814**. The verifier reproduced the executable byte for byte, and it printed `Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` Both releases used the `makoto-linear/2` build `c064d7ee6451cb9457f1346dff15b8a3334ad9f14a0955ecae7f8022c6ed6a4e` with the evidence cache disabled and Lean and elan outside the search path. The released Ofuda digests were `ca3879f425955c8148fd7a1545a672f704dc3882125fd4d96cbccde42d658fca` for the library and `647bf072a5f4b4681941c5be9e45bdbd2d7c37c025a2010fbf36f487f45ddc10` for the example. Follow the release and verification commands below with a disposable copy of the corrected sources.

#### Earlier mixed-profile measurements

The earlier catalogue pins lacked both required examples for `frame::inspect_header_bounded`,
`frame::extend_crc_range` and `sha512::update_prefix`. Signed Norito `00df9543` and SHA-2
`cd075577` supply these pairs. All 13 new obligations replayed natively with Lean
hidden.
The local working copies also update the Lean scripts for the streamed-header, CRC and
SHA-512 prefix obligations. The compiler's audited Lean base replayed serialized proofs
for the 11 migrated goals left open by build
`sha256:e0f99e3fd6b92fbb7fb4bef7b89e1cc0a57949e01655503d60b13793949f50e0`.

Ordinary compilation of the corrected local library accepted **all 2,804 obligations**.
Build `41d0e3b296fbedd7a61cc4632b87bf482554610a4aa895187a71543ba6adf4b5`
replayed 2,787 with the embedded checker and 17 with Lean 4.30.0. The run started
in a fresh package directory with the evidence cache disabled. It checked 153 functions,
86 specification functions, two lemmas and 172 examples. The existing lock retained
its original bytes. Core SHA-256 was `f578fa16548253868a9e55483144320685cb8c29185eaa7d3a96c55f2ba6c79b`.
Reproduce from the checkout containing the corrected Norito and SHA-2 sources with
`KAMOTSU_EVIDENCE_CACHE=off kamotsu --package libraries/norito check`.

The same compiler built `examples/norito` against those working copies through
ordinary `kamotsu build`. It accepted **all 2,814 obligations** (2,797 native,
17 Lean). The 33,768-byte executable printed
`Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` and exited successfully.

The frame writer proofs now follow the header specification through its
`bounded_metadata` helper. Saniwa independently replayed the two return
postconditions for `seal_frame` and `write_frame`, the loop-entry and
preservation obligations for `write_header`, and the loop-preservation obligation
for `write_frame` against this Core. On an earlier compiler build
(`d84568f467d54fdf32f96f9dd30d1fefed482beec74a9891f813cd2bbfad151d`),
ordinary `check` had reported the header loop's entry obligation as open. Repeating
that command with the repaired scripts accepted all 2,804 goals (2,764 native,
40 Lean).

## Source proofs for the signed Norito revision

The signed library completed the policy audit, ordinary check, native release, verification and locked rebuild regression. All 2,747 stored witnesses and the resulting library artifact, certificate and lock reproduced byte for byte. Independent verification rejected a changed mathematical witness after its digest was recomputed. The two source mutations left their expected obligations open. The binary example using this signed library separately released and verified **2,757/2,757** obligations. Its 33,656-byte ARM64 executable printed `Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` The release used build `8c868ef3a8bfc01b0b98a42e43cbc6f6588a36bcd0823a152cdf21b00a5d0068`. [Release regression](../crates/kamotsu/tests/native_proofs.rs)

The historical Lean compiler `acf10288…30542` generated 1,731 different proposition digests for this revision. Its `sha2::update#s3.div_zero.1` slice bound was 65,535. The paired release above uses the current bound of 67,108,864 and independently checks all 2,747 current propositions.

#### Earlier mixed-profile measurements

On Norito `5d44e69281dcc1b52056e0fe1913ba0489f5c8ad`, the larger Makoto slice
limit exposed an implicit assumption in the proof of `text::write`. A caller can
now pass an output slice longer than the 65,535-byte owned text buffer. At the
successful return, the function's own capacity check establishes that the
requested count fits the text buffer. The revised proof derives this fact from
the checked branch. Saniwa independently replayed its serialized evidence against
the signed source goal `778c5ec7c55d76fe498d60bb9a2094ea99b7bd6296748fe1faac1629e207f4fc`
and the current local library goal `96880872a314372e4ac5d4c6211a01522c33aafc797ff85e6e5bee7459181954`.

With the revised proof script and the signed library's original source and
contracts, ordinary `kamotsu --package libraries/norito check` accepted all
**2,747 obligations**. The frozen compiler `2835b653d8e23240a2ea4f4b1799539ed232f1634f7fb772750fc30e4a8d9314`
replayed 2,329 natively and 418 with Lean. The checked package contained 147
functions, 83 specification functions, 2 lemmas and 166 examples. Its Core
digest was `c4c98a9336d27b6b71d94e35dfc861864cf3534996db67dce8f5e918b8212620`.

The binary example's entry point generates ten obligations. Its proof for the
decoded byte uses the successful decoder's end bound, the checked length of
the text and the loop's index guard. All ten entry-point proofs passed the
Lean producer and replay. [Entry-point proof](../examples/norito/proofs/main/main.proof)

With that entry point and the same signed library, ordinary `kamotsu build`
accepted all **2,757 obligations** (2,338 native, 419 Lean) for Core
`977bd18b6180e468b55366a6d1253ce3dab9250ca060cd1a3a0631126130095d`.
The compiler linked a 33,768-byte S0 debug executable. Running it printed
`Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` and exited with status 0.

The SHA-512 test vector `sha512::widths_and_padding#s20.assert.1` exceeded
the 600-second producer watchdog on the loaded host. The library and binary
generated the same proposition under different declaration names. For this
measurement, the library term was supplied as a candidate with the binary's
declaration name and envelope. Saniwa checked it against the binary's own
definitions and goal, and the full build replayed those bytes again. A
separate source proof run also produced fresh
evidence for that binary goal using the original SHA-2 script. All four
test-vector obligations passed. To reproduce the source run in a temporary
package copy, use the following command.

```sh
KAMOTSU_JOBS=1 SANIWA_PRODUCER_SECONDS=1800 \
  kamotsu --package examples/norito prove --lean-proofs --item sha512::widths_and_padding
```

## Reproduce

Run from the Makoto repository root with the libraries checked out at the revisions in
`libraries/sources.toml`. The first command builds Kamotsu and its embedded kernel.

```sh
cargo build --locked --offline --release -p kamotsu
cargo test --locked --offline -p kamotsu --lib --test native_proofs --test manifest_profile
cargo test --locked --offline -p ukehi -p ofuda
k="$PWD/target/release/kamotsu"
out="$PWD/target/native-proof-coverage"
mkdir -p "$out"
for p in transfer mask fill codec divrem search ledger; do
  ELAN_HOME="$out/absent-elan" "$k" --package "examples/$p" check || exit
  "$k" --package "examples/$p" proof-coverage --report "$out/$p.json"
done
"$k" --package libraries/norito proof-coverage --report "$out/norito.json"
```

To measure the current Norito library pin while a library checkout has local edits,
export every dependency at the revision in the manifest. Keep all three
directories as siblings so the package resolves its normal path dependencies.

```sh
work=$(mktemp -d)
for p in sha2 simdutf8 norito; do
  rev=$(python3 -c 'import sys,tomllib; print(tomllib.load(open("libraries/sources.toml","rb"))["libraries"][sys.argv[1]]["revision"])' "$p")
  mkdir "$work/$p"
  git -C "libraries/$p" archive "$rev" | tar -x -C "$work/$p" || exit
done
ELAN_HOME="$work/absent-elan" PATH=/usr/bin:/bin KAMOTSU_EVIDENCE_CACHE=off \
  "$k" --package "$work/norito" proof-coverage --report "$out/norito-current.json"
```

To verify a release from a separate process, use the supported executable host and a
temporary working copy. The locked rebuild uses the profile selected by the first release.

```sh
work=$(mktemp -d)
mkdir "$work/transfer"
cp -R examples/transfer/src examples/transfer/Kamotsu.toml examples/transfer/Kotowari.toml "$work/transfer/"
export ELAN_HOME="$work/absent-elan"
"$k" --package "$work/transfer" check
"$k" --package "$work/transfer" run
"$k" --package "$work/transfer" build --release --native-proofs
"$k" --package "$work/transfer" build --release --locked
(cd "$work/transfer" && "$k" verify target/release/transfer.ofuda target/release/transfer)
```

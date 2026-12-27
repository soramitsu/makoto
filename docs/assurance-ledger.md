# Proof-obligation ledger

<!-- Generated from formal/ledger/ledger.toml by formal/ledger/ledger.py. -->

This ledger lists the proof obligations between the current S0 toolchain and
the later assurance stages of the [charter](../kotowari/00-charter.md). An
entry marked proved is a theorem about the stated model. It does not raise the
stage of a release. Both profiles remain at S0 and `verified_codegen` remains
unsatisfiable.

The recorded results were measured on the assurance sources based on `75826d8b`,
before they were merged with master at `5b436b4d` and with the goal scope checks
at `86823e5f`. Unless an entry says otherwise, they have not been measured again on
the merged sources. The drivers compare source digests, so on the merged sources
`--archive` reports `different sources` until the results are measured again.
`assurance_packet.py` also checks a packet only against the sources it was made
from and refuses later ones.

Run `python3.12 -B formal/ledger/ledger.py --write` after editing the source
file. The [task list](native-proof-tasks.md) holds the history and measured
coverage.

| Status | Meaning | Entries |
| --- | --- | ---: |
| proved | Proved for all inputs in the stated model | 8 |
| conditional | Proved under premises that are still open | 8 |
| refuted | Shown false or unsatisfiable, with a replacement named | 2 |
| tested | Checked on finitely many executions | 10 |
| trusted | Assumed | 2 |
| open | No proof or complete check yet | 10 |
| external | Needs hardware, objects, software or people outside this checkout | 2 |

## ARM64 correspondence

### ARM-01 A deterministic build cannot equal unrestricted Sail

**Status:** refuted

**Proof:** [no_single_result](../formal/native/reconciliation/SemanticsChoices.lean), [all_registers](../formal/native/reconciliation/SemanticsChoices.lean)

**Evidence:** Word `0xc87f0441` (LDXP with equal destinations) reaches PC 0x200 under UNDEF and PC 4 under NOP. The replacement goals are ARM-04 and equality under a shared resolution of choices.

**Negative controls:** A distinct-destination LDXP agrees on both builds.

**Reproduce:** [semantics_choices.md](../formal/native/reconciliation/semantics_choices.md)

### ARM-02 Ordered decoder and wrapper composition

**Status:** conditional

**Proof:** [steps](../formal/native/reconciliation/SemanticsLink.lean), [projected](../formal/native/reconciliation/SemanticsLink.lean)

**Assumes:** `SemanticsLink.Laws`: state loading, clear entry, body refinement, cleanup, and existence of a checked path for each unchecked return.

**Remaining:** Realize the laws from the LLVM text. Superseded as the main route by ARM-04.

**Evidence:** All 19 groups, 3,939 clauses, 11,235 call sites and 2,573 targets connect.

**Negative controls:** 12 false claims about symbols, risks, modes and paths.

**Reproduce:** [semantics_link.md](../formal/native/reconciliation/semantics_link.md)

### ARM-03 Exact readback from a fixed byte layout

**Status:** refuted

**Proof:** [storage_empty](../formal/native/reconciliation/SemanticsFinite.lean), [obligations_empty](../formal/native/reconciliation/SemanticsFinite.lean)

**Source:** [Storage](../formal/native/reconciliation/SemanticsABI.lean), [Obligations](../formal/native/reconciliation/SemanticsReached.lean)

**Evidence:** `Storage` has no instance once a state exists, because an input contains an unbounded depth. `Obligations` fails for every model that reaches an injective sequence of inputs. Results that assume `Storage` say nothing about a real image. The replacement is ARM-04.

**Negative controls:** Two changed definitions fail in `code_injective` and `readback_bounded`.

**Reproduce:** [semantics_threaded.md](../formal/native/reconciliation/semantics_threaded.md)

### ARM-04 Every C behavior is permitted by unrestricted Sail, with one persistent heap

**Status:** conditional

**Proof:** [refinement](../formal/native/reconciliation/SemanticsThreaded.lean), [prefixes](../formal/native/reconciliation/SemanticsThreaded.lean), [infinite](../formal/native/reconciliation/SemanticsThreaded.lean), [progress](../formal/native/reconciliation/SemanticsThreaded.lean), [instance_runs](../formal/native/reconciliation/SemanticsInstances.lean)

**Source:** [Duties](../formal/native/reconciliation/SemanticsThreaded.lean)

**Assumes:** `Duties` for the compiled C: early checks, bodies, destructors, exception flag, close, leaves and external wrapper primitives.

**Remaining:** ARM-06, ARM-08 and ARM-12. The instance that shows consistency is an abstract mirror, not compiled code.

**Negative controls:** 21 changed definitions or statements and 4 changed compiled functions fail at named theorems.

**Reproduce:** [semantics_threaded.md](../formal/native/reconciliation/semantics_threaded.md)

### ARM-05 Body duty for five scalar targets from their LLVM text

**Status:** proved

**Proof:** [body](../formal/native/reconciliation/SemanticsBodyDuty.lean), [threaded](../formal/native/reconciliation/SemanticsBodyDuty.lean), [cfinv](../formal/native/reconciliation/SemanticsBodies.lean), [axflag](../formal/native/reconciliation/SemanticsBodies.lean), [xaflag](../formal/native/reconciliation/SemanticsBodies.lean), [setpan](../formal/native/reconciliation/SemanticsBodies.lean), [sevl](../formal/native/reconciliation/SemanticsBodies.lean)

**Depends on:** ARM-09

**Assumes:** The LLVM reader and semantics, the transcription of five Sail clauses, and 256 free aligned stack bytes for a guaranteed return.

**Evidence:** All register states, heaps, link addresses and stack placements. Eight of 3,909 decoders reach these targets.

**Negative controls:** 10 malformed inputs, 9 changed bodies and 9 changed statements.

**Reproduce:** [semantics_bodies.md](../formal/native/reconciliation/semantics_bodies.md)

### ARM-06 Body duty for the other 2,568 targets

**Status:** open

**Source:** [Duties](../formal/native/reconciliation/SemanticsThreaded.lean)

**Depends on:** ARM-08

**Remaining:** 2,566 targets reach GMP, one reaches string allocation and DMB loses its barrier event in the generated C. Struct copies, memory, loops and exceptions also need rules in the LLVM semantics.

### ARM-07 Three complete SEVL decoders from their LLVM text

**Status:** proved

**Proof:** [follows](../formal/native/reconciliation/SemanticsDecoder.lean), [duty](../formal/native/reconciliation/SemanticsDecoder.lean), [decision](../formal/native/reconciliation/SemanticsDecoder.lean), [passed_seven](../formal/native/reconciliation/SemanticsCondition.lean)

**Depends on:** ARM-05, ARM-09

**Assumes:** The LLVM reader and semantics, the operand given by the caller, flags in the Sail environment that equal those in the heap, and 640 free aligned stack bytes for a guaranteed return.

**Evidence:** All instruction words, register states, heaps, link addresses and stack placements. A failed Sail assertion is a process stop in both.

**Negative controls:** 6 changed statements and 4 changed compiled functions. 2,344 native states agree with the interpreter, 144 of them stops.

**Reproduce:** [semantics_bodies.md](../formal/native/reconciliation/semantics_bodies.md)

### ARM-13 Five complete flag and PAN decoders from their LLVM text

**Status:** conditional

**Proof:** [follows](../formal/native/reconciliation/SemanticsFlagDecoder.lean), [duty](../formal/native/reconciliation/SemanticsFlagDecoder.lean), [again](../formal/native/reconciliation/SemanticsFlagDecoder.lean), [instances](../formal/native/reconciliation/SemanticsFlagDecoder.lean), [simulation](../formal/native/reconciliation/SemanticsFlagSimulation.lean)

**Depends on:** ARM-05, ARM-08, ARM-09

**Assumes:** `Lawful`: three GMP functions convert machine integers as documented. `Linked`: the linker keeps objects apart. `Boots` and `Shows`: the feature vector and the exception objects are initialized. `Passes` for SETPAN: the caller hands over the PAN bit. `Answers` for SETPAN T1: the environment gives the computed result of InITBlock. `instances` satisfies all of them together.

**Remaining:** Prove the start of the generated model and the caller that supplies the operand. Prove or replace the three GMP contracts. Compare the environment of InITBlock with the pinned Sail path.

**Evidence:** All instruction words, register states, heaps and placements, from the LLVM entry of CFINV, AXFLAG, XAFLAG and both encodings of SETPAN to the LLVM return, with Sail exceptions, their heap strings and the GMP calls. The only other stops are a refused stack slot, a refused heap object and a failed allocation inside GMP.

**Negative controls:** 17 changed definitions or statements and 10 changed compiled functions fail at named theorems. The reader refuses 11 changed lines. The compiled decoders with the real GMP agree with the interpreter on 668 states.

**Reproduce:** [semantics_flags.md](../formal/native/reconciliation/semantics_flags.md)

```sh
python3.12 -OBS formal/native/reconciliation/assurance_packet.py PACKET
```

### ARM-12 Dispatch, early checks, destructors, exception flag and return for the other decoders

**Status:** open

**Source:** [Duties](../formal/native/reconciliation/SemanticsThreaded.lean)

**Depends on:** ARM-08

**Remaining:** The other 3,901 decoders, and the code that selects a decoder from a fetched word. With contracts for 15 more library functions, among them GMP addition, comparison and bit tests, every library call of 69 decoders would have a meaning. The LLVM reader must also accept more instructions, and loops need invariants.

### ARM-08 Runtime primitives and GMP contracts

**Status:** conditional

**Proof:** [updateCorrect](../formal/native/reconciliation/RuntimeRepairFixed.lean), [appendSSCorrect](../formal/native/reconciliation/RuntimeRepairFixed.lean), [emptyNotWrong](../formal/native/reconciliation/RuntimeRepairDefects.lean), [undefinedPositive](../formal/native/reconciliation/RuntimeRepairDefects.lean)

**Assumes:** Contracts of 19 GMP functions, stated as definitions. Reading each C body as its Lean definition. LP64 and successful allocation.

**Remaining:** Reachable operands meet each precondition by observation, not by proof. GMP integer arithmetic and comparison, reals, strings and the static vector functions of the generated file have no contract. The alias condition of eight helpers rests on a lexical scan of 7,748 calls.

**Evidence:** Every bitvector helper that the model calls is proved for all widths below 2^64 and all operands that meet its precondition, except creation, destruction and printing. The repaired update_fbits repeats all 13 recorded execution sets with identical output. None of about 1.5 billion counted calls separates the original body from the repaired one. The repaired runtime is a candidate with its own hashes. The qualified runtime is unchanged.

**Negative controls:** 32 changed definitions, results and preconditions, 16 false claims, seven wrong runtime bodies and eight altered archives.

**Reproduce:** [runtime_repair.md](../formal/native/reconciliation/runtime_repair.md), [runtime_replay.md](../formal/native/reconciliation/runtime_replay.md)

```sh
python3.12 -OBS formal/native/reconciliation/runtime_replay_packet.py --evidence EVIDENCE --archive target/services-02/runtime-replay-20261222
```

### ARM-09 LLVM reader, optimizer, ARM64 backend, linker and loader

**Status:** trusted

**Assumes:** The printed module recompiles to the identical object, which shows reproducibility and does not verify the compiler.

### ARM-10 Direct execution of every target

**Status:** tested

**Remaining:** Universal statements for the same functions (ARM-06). 47 functions only exited exceptionally.

**Evidence:** 2,573 targets, 5,146 calls and 341 two-call programs.

**Negative controls:** Listed in the linked guide.

**Reproduce:** [closure_state.md](../formal/native/reconciliation/closure_state.md)

## S1 foundational semantics

### S1-01 Invariant rule for arbitrary decoded control

**Status:** proved

**Proof:** [sound](../formal/lean/audit/S1/DataRelations.lean), [complete](../formal/lean/audit/S1/DataRelations.lean), [total](../formal/lean/audit/S1/DataRelations.lean)

**Evidence:** Necessary and sufficient for safety under any response relation. The rule and the invariant are inputs.

**Negative controls:** Three rejected changes.

**Reproduce:** [DATA-INVARIANTS.md](../formal/lean/audit/S1/DATA-INVARIANTS.md)

### S1-02 Every value operation that stays in one frame

**Status:** proved

**Proof:** [sound](../formal/lean/audit/S1/DataFullRun.lean), [reached](../formal/lean/audit/S1/DataFullRun.lean), [refused](../formal/lean/audit/S1/DataFullRun.lean), [lawful](../formal/lean/audit/S1/DataFullConserve.lean), [entryAgrees](../formal/lean/audit/S1/DataFullAgree.lean)

**Depends on:** S1-01

**Evidence:** All operators, casts, enums, Option and Switch for arbitrary operands and widths. Exact fault conditions. Box identities conserved at every reached store, also when a run is rejected. 37,756 runs of 72 programs matched the Rust interpreter, which is a test.

**Negative controls:** 21 changed definitions, 6 changed interpreters and one changed program.

**Reproduce:** [data_full.md](../formal/lean/audit/S1/data_full.md)

```sh
python3.12 -B formal/lean/audit/S1/data_full.py --archive target/services-02/data-full-20261223
```

### S1-03 Programs that the Lean checker accepts never reach an invalid store

**Status:** proved

**Proof:** [neverInvalid](../formal/lean/audit/S1/DataStaticRun.lean), [progress](../formal/lean/audit/S1/DataStaticRun.lean), [outcome](../formal/lean/audit/S1/DataStaticRun.lean), [fromBytes](../formal/lean/audit/S1/DataStaticRun.lean), [statement](../formal/lean/audit/S1/DataStaticFlow.lean)

**Source:** [accepts](../formal/lean/audit/S1/DataStaticCheck.lean)

**Depends on:** S1-02

**Remaining:** Calls, loans, slices and Vec have their own entry (S1-10). Shared, ghost state, tasks and host effects are open (S1-04). A program with one such form is refused as a whole. The theorem is about the Lean checker, not the Rust validator (S1-08).

**Evidence:** For every complete program of the one-frame fragment, all admissible arguments and every step budget. A run returns a complete value of the declared type, or stops with one of six named faults or the budget. No premise mentions reached stores.

**Negative controls:** 33 changed definitions of the checker or its proof, five changed validators and three changed observations.

**Reproduce:** [data_static.md](../formal/lean/audit/S1/data_static.md)

```sh
python3.12 -B formal/lean/audit/S1/data_static.py --archive target/services-02/data-static-20261223
```

### S1-10 Programs with calls, loans, slices and Vec never reach an invalid store

**Status:** conditional

**Proof:** [placesFromBytesAt](../formal/lean/audit/S1/DataCallBytes.lean), [sureFromBytesAt](../formal/lean/audit/S1/DataCallBytes.lean), [valuesFromBytesAt](../formal/lean/audit/S1/DataCallBytes.lean), [neverInvalid](../formal/lean/audit/S1/DataCallSafe.lean), [published](../formal/lean/audit/S1/DataCallAsk.lean)

**Source:** [accepts](../formal/lean/audit/S1/DataCallCheck.lean), [serve](../formal/lean/audit/S1/DataCallFrame.lean)

**Depends on:** S1-02, S1-03

**Assumes:** The Lean checker accepts the program, and the decoder reads its bytes with some amount of fuel. `Sound` holds at every call that the run reaches: two loans of one array do not meet, and the precondition of a heap operation holds. `published` derives that precondition from the clauses of the published record of an operation. Six operations have no record, and Ukehi refuses programs with them. In tests the comparisons of loans are the `disjoint` goals of Ukehi. That a valid goal implies the premise in the reached store is not proved. `sureFromBytesAt` and `valuesFromBytesAt` do not need `Sound`, for programs whose calls raise no such question.

**Remaining:** The step from valid goals to the premise (S1-06), termination, and everything in S1-04. How much decoder fuel a package needs. The theorem is about the Lean checker, not the Rust validator (S1-08).

**Evidence:** For every budget and all admissible arguments, also borrowed ones, the run from package bytes returns complete values, with every box once, or stops with one of six named faults or with `limit`, which means that depth, steps or the fuel of the Lean evaluator ran out.

**Negative controls:** 49 changed definitions and statements, and changed validators, goals and observations in each guide.

**Reproduce:** [data_call.md](../formal/lean/audit/S1/data_call.md), [data_loan.md](../formal/lean/audit/S1/data_loan.md), [data_slice.md](../formal/lean/audit/S1/data_slice.md), [data_vec.md](../formal/lean/audit/S1/data_vec.md)

```sh
python3.12 -B formal/lean/audit/S1/data_vec.py --archive target/services-02/data-vec-20261223
```

### S1-08 The Rust validator accepts no program that can reach an invalid store

**Status:** tested

**Source:** [may_contain](../crates/makoto-validate/src/validate.rs), [main](../formal/lean/audit/S1/data_static.rs)

**Depends on:** S1-03

**Remaining:** A proof about the Rust validator, or a verified checker that runs in its place. Forms outside the fragment of S1-03.

**Evidence:** This comparison found that the validator compared indexed places by spelling (NP-06). After the repair, 1,173 generated functions give the same verdict except one with a recursive type and two that only the validator refuses. All 5,405 runs of accepted functions match and none is ill-formed. The validator before the repair accepts 40 functions that the checker refuses, 33 of them with an ill-formed run.

**Negative controls:** The spelling rules restored in a copy of the validator are rejected in exactly the 39 functions that the repair changes.

**Reproduce:** [data_static.md](../formal/lean/audit/S1/data_static.md)

### S1-04 Allocation, sharing, tasks and host effects in the general semantics

**Status:** open

**Proof:** [drawn](../formal/lean/audit/S1/DataBoxOracle.lean), [progresses](../formal/lean/audit/S1/DataBoxOracleStep.lean), [fromBytes](../formal/lean/audit/S1/DataBoxOracleEntry.lean), [owners](../formal/lean/audit/S1/DataBoxOracleOwners.lean), [advance](../formal/lean/audit/S1/DataBoxNestedStep.lean), [fromBytes](../formal/lean/audit/S1/DataBoxNestedEntry.lean), [owners](../formal/lean/audit/S1/DataBoxNestedEntry.lean), [exactOutcome](../formal/lean/audit/S1/HostBuffers.lean), [exactReply](../formal/lean/audit/S1/GateRandom.lean), [site6](../formal/lean/audit/S1/GateReleased.lean), [site13](../formal/lean/audit/S1/GateReleased.lean), [draw](../formal/lean/audit/S1/GateLoop.lean), [waitingIff](../formal/lean/audit/S1/GateLoop.lean), [exactSignature](../formal/lean/audit/S1/HostSignatures.lean), [declared](../formal/lean/audit/S1/HostDispatch.lean), [exactInvocation](../formal/lean/audit/S1/HostDispatch.lean), [exactStep](../formal/lean/audit/S1/HostStep.lean), [safe](../formal/lean/audit/S1/HostStep.lean), [wp](../formal/lean/audit/S1/HostStep.lean), [reprepare](../formal/lean/audit/S1/HostRepeat.lean), [draw](../formal/lean/audit/S1/GateLive.lean), [lawful](../formal/lean/audit/S1/HostEngine.lean), [wpHost](../formal/lean/audit/S1/HostWP.lean), [nestedReturn](../formal/lean/audit/S1/HostWPCases.lean), [sound](../formal/lean/audit/S1/GateBytesResult.lean), [noWindowWP](../formal/lean/audit/S1/GateDriveNoWP.lean), [sound](../formal/lean/audit/S1/HostPrefixProof.lean), [lawful](../formal/lean/audit/S1/HostBoxEngine.lean), [checked](../formal/lean/audit/S1/HostBoxRun.lean), [remaining](../formal/lean/audit/S1/HostBoxEntry.lean), [fromBytes](../formal/lean/audit/S1/HostBoxEntry.lean), [published](../formal/lean/audit/S1/EchoLockTasks.lean), [synchronized](../formal/lean/audit/S1/EchoLockReplay.lean), [serial](../formal/lean/audit/S1/EchoLockTrace.lean), [preserved](../formal/lean/audit/S1/EchoLockTrace.lean), [agrees](../formal/lean/audit/S1/HostReserveStep.lean), [inventory](../formal/lean/audit/S1/HostReserveStep.lean), [lawful](../formal/lean/audit/S1/HostReserveEngine.lean), [fromBytes](../formal/lean/audit/S1/HostReserveRun.lean), [Exec.finish](../formal/lean/audit/S1/EchoRecordDrive.lean), [execute](../formal/lean/audit/S1/EchoRecordCall.lean), [soundFromBytes](../formal/lean/audit/S1/EchoRecordSafe.lean), [permitted](../formal/lean/audit/S1/EchoRecordSchedule.lean), [lockFromBytes](../formal/lean/audit/S1/EchoRecordSchedule.lean), [step](../formal/lean/audit/S1/CallNesting.lean), [performing](../formal/lean/audit/S1/CallParentStep.lean), [replay](../formal/lean/audit/S1/HostParentRun.lean), [deliver](../formal/lean/audit/S1/GateEntryState.lean), [continuation](../formal/lean/audit/S1/GateEntryRun.lean), [run](../formal/lean/audit/S1/GateEntryTop.lean), [sound](../formal/lean/audit/S1/GateEntryResult.lean), [fromRun](../formal/lean/audit/S1/GateEntrySafe.lean), [allTapes](../formal/lean/audit/S1/GateEntryLoop.lean), [every](../formal/lean/audit/S1/GateEntryEvery.lean), [noWindow](../formal/lean/audit/S1/GateEntryLimit.lean), [eitherRun](../formal/lean/audit/S1/GateEntryLoop.lean), [everyDraw](../formal/lean/audit/S1/GateEntryEvery.lean), [localStep](../formal/lean/audit/S1/HostHeapLocal.lean), [equivalent](../formal/lean/audit/S1/HostHeapProof.lean), [functionIff](../formal/lean/audit/S1/HostHeapEntry.lean), [quietStep](../formal/lean/audit/S1/HostHeapQuiet.lean), [sound](../formal/lean/audit/S1/HostHeapCheck.lean), [transfer](../formal/lean/audit/S1/SharedCells.lean), [spawn](../formal/lean/audit/S1/SharedCells.lean), [allocation](../formal/lean/audit/S1/SharedCells.lean), [clone](../formal/lean/audit/S1/SharedCells.lean), [sameRecord](../formal/lean/audit/S1/EchoSharedCore.lean), [windows](../formal/lean/audit/S1/EchoSharedRun.lean), [fromBytes](../formal/lean/audit/S1/EchoSharedTask.lean), [fromWorker](../formal/lean/audit/S1/EchoSharedTask.lean), [preserved](../formal/lean/audit/S1/EchoSharedPool.lean), [registered](../formal/lean/audit/S1/EchoSharedPool.lean), [loopFromBytes](../formal/lean/audit/S1/EchoSharedLoop.lean), [ordinary](../formal/lean/audit/S1/EchoSharedLoop.lean), [outsideCall](../formal/lean/audit/S1/HostWriteSet.lean), [syncSlots](../formal/lean/audit/S1/SharedValues.lean), [copied](../formal/lean/audit/S1/SharedValues.lean), [collected](../formal/lean/audit/S1/EchoSharedValues.lean), [finalDrops](../formal/lean/audit/S1/EchoSharedValues.lean), [complete](../formal/lean/audit/S1/EchoSharedEntry.lean), [preserves](../formal/lean/audit/S1/AtomicWords.lean), [decoded](../formal/lean/audit/S1/EchoAtomicCore.lean), [program](../formal/lean/audit/S1/EchoAtomicRun.lean), [measured](../formal/lean/audit/S1/EchoAtomicHistory.lean), [guardResult](../formal/lean/audit/S1/EchoAtomicGuard.lean), [fromBytes](../formal/lean/audit/S1/EchoAtomicBalance.lean), [effectMore](../formal/lean/audit/S1/HostHeapStock.lean), [compare](../formal/lean/audit/S1/HostHeapBound.lean), [cutoff](../formal/lean/audit/S1/HostHeapCutoff.lean), [accepted](../formal/lean/audit/S1/HostHeapOnce.lean), [sameTransfer](../formal/lean/audit/S1/HostTaskStep.lean), [sound](../formal/lean/audit/S1/HostTaskSound.lean), [callSafe](../formal/lean/audit/S1/HostTaskCall.lean), [callTotal](../formal/lean/audit/S1/HostTaskCall.lean), [sound](../formal/lean/audit/S1/HostTaskPair.lean), [extend](../formal/lean/audit/S1/HostTaskGate.lean), [fromBytes](../formal/lean/audit/S1/HostTaskBytes.lean), [follows](../formal/lean/audit/S1/HostTaskRun.lean), [fire](../formal/lean/audit/S1/TaskBudget.lean), [terminates](../formal/lean/audit/S1/TaskTermination.lean), [checked_termination](../formal/lean/audit/S1/TaskWorkerBound.lean), [termination](../formal/lean/audit/S1/HostTaskCost.lean), [bounded](../formal/lean/audit/S1/HostTaskTermination.lean), [cutoff](../formal/lean/audit/S1/HostTaskCount.lean), [total](../formal/lean/audit/S1/HostTaskFork.lean), [fromBytes](../formal/lean/audit/S1/HostTaskLaunch.lean), [joined](../formal/lean/audit/S1/HostTaskOutcomes.lean), [outcomes](../formal/lean/audit/S1/HostTaskOutcomes.lean), [agreement](../formal/lean/audit/S1/HostTaskAgreement.lean), [Tracked.empty](../formal/lean/audit/S1/EchoPending.lean), [spawnRights](../formal/lean/audit/S1/EchoPendingStep.lean), [reconstruct](../formal/lean/audit/S1/EchoPendingHistory.lean), [obeys](../formal/lean/audit/S1/EchoPendingMachine.lean), [ordinaryParent](../formal/lean/audit/S1/EchoPendingParent.lean), [synchronized](../formal/lean/audit/S1/EchoPendingCount.lean), [reviewed](../formal/lean/audit/S1/EchoPendingDecode.lean), [allSchedules](../formal/lean/audit/S1/EchoPendingExit.lean), [atLoad](../formal/lean/audit/S1/EchoPendingExit.lean), [advertised](../formal/lean/audit/S1/EchoWake.lean), [sleeping](../formal/lean/audit/S1/EchoWake.lean), [deliveredWake](../formal/lean/audit/S1/EchoWake.lean), [projects](../formal/lean/audit/S1/EchoWakeSteps.lean), [canWake](../formal/lean/audit/S1/EchoWakeProgress.lean), [invariant](../formal/lean/audit/S1/EchoWakeProgress.lean), [decreases](../formal/lean/audit/S1/EchoWakeBound.lean), [released](../formal/lean/audit/S1/EchoWakeExit.lean), [source](../formal/lean/audit/S1/GateFixedLoop.lean), [together](../formal/lean/audit/S1/GateFixedRun.lean), [criterion](../formal/lean/audit/S1/GateFixedResult.lean), [sound](../formal/lean/audit/S1/GateFixedResult.lean), [allZeros](../formal/lean/audit/S1/GateFixedCases.lean), [delayed](../formal/lean/audit/S1/GateFixedCases.lean), [alwaysError](../formal/lean/audit/S1/GateFixedCases.lean), [firstCall](../formal/lean/audit/S1/HostRandomStart.lean), [firstTransition](../formal/lean/audit/S1/HostRandomModel.lean), [prepareOfCheck](../formal/lean/audit/S1/HostScalarReady.lean), [prepareOfCheck](../formal/lean/audit/S1/HostReadReady.lean), [recorded](../formal/lean/audit/S1/HostRangeReady.lean), [afterChecks](../formal/lean/audit/S1/HostRangeReplay.lean), [atomic](../formal/lean/audit/S1/HostTicketTypes.lean), [readClear](../formal/lean/audit/S1/HostTicketClear.lean), [stepModels](../formal/lean/audit/S1/HostStaticWrite.lean), [site](../formal/lean/audit/S1/HostStaticSite.lean), [progress](../formal/lean/audit/S1/HostStaticSite.lean), [preserved](../formal/lean/audit/S1/HostStaticSite.lean), [localStep](../formal/lean/audit/S1/HostStaticLocal.lean), [instructionSafe](../formal/lean/audit/S1/HostStaticSequence.lean), [sequenceSafe](../formal/lean/audit/S1/HostStaticSequence.lean), [functionParts](../formal/lean/audit/S1/HostStaticFlow.lean), [assignStep](../formal/lean/audit/S1/HostFlowAssign.lean), [returnStep](../formal/lean/audit/S1/HostFlowReturn.lean), [looped](../formal/lean/audit/S1/HostFlowControl.lean), [switchStep](../formal/lean/audit/S1/HostFlowBranch.lean), [statement](../formal/lean/audit/S1/HostFlowStatement.lean), [advance](../formal/lean/audit/S1/HostFlowAdvance.lean), [neverInvalid](../formal/lean/audit/S1/HostFlowDrive.lean), [entry](../formal/lean/audit/S1/HostFlowEntry.lean), [protectedEntry](../formal/lean/audit/S1/HostFlowBytes.lean), [fromBytes](../formal/lean/audit/S1/HostFlowBytes.lean), [closedCalls](../formal/lean/audit/S1/HostFlowSelection.lean), [borrowLend](../formal/lean/audit/S1/HostStackBorrow.lean), [callStep](../formal/lean/audit/S1/HostStackCall.lean), [stackReturn](../formal/lean/audit/S1/HostStackReturn.lean), [push](../formal/lean/audit/S1/HostStackTransfer.lean), [pop](../formal/lean/audit/S1/HostStackTransfer.lean), [consoleEvent](../formal/lean/audit/S1/HostStackConsole.lean), [fromSelection](../formal/lean/audit/S1/HostFlowBytes.lean), [placesWithLend](../formal/lean/audit/S1/DataCallPlaces.lean), [sureWithLend](../formal/lean/audit/S1/DataCallPlaces.lean), [Output.bytesView](../formal/lean/audit/S1/DataCallFrame.lean), [Output.bytesOfView](../formal/lean/audit/S1/DataCallFrame.lean), [consoleBytes](../formal/lean/audit/S1/HostConsoleRule.lean), [instructionFixed](../formal/lean/audit/S1/HostStackFixed.lean), [assignFixed](../formal/lean/audit/S1/HostStackFixed.lean), [restored](../formal/lean/audit/S1/HostFlowDrive.lean), [onlyStepLimit](../formal/lean/audit/S1/HostFlowCeiling.lean), [boundedEntry](../formal/lean/audit/S1/HostFlowCeiling.lean), [stageOk](../formal/lean/audit/S1/EchoAllocationSwitch.lean), [agrees](../formal/lean/audit/S1/EchoAllocationSwitch.lean), [fromBytes](../formal/lean/audit/S1/EchoAllocationSwitch.lean), [localSame](../formal/lean/audit/S1/EchoFixedSlots.lean), [hostSame](../formal/lean/audit/S1/EchoFixedSlots.lean), [advance](../formal/lean/audit/S1/EchoFixedStep.lean), [accounted](../formal/lean/audit/S1/EchoFixedBytes.lean), [fromBytes](../formal/lean/audit/S1/EchoFixedBytes.lean), [verified](../formal/lean/audit/S1/HostClosure.lean), [start](../formal/lean/audit/S1/EchoClosure.lean), [preserved](../formal/lean/audit/S1/HostSpawn.lean), [scheduled](../formal/lean/audit/S1/EchoSpawn.lean), [handoff](../formal/lean/audit/S1/EchoSpawnStart.lean), [released](../formal/lean/audit/S1/HostDetach.lean), [routed](../formal/lean/audit/S1/EchoDetach.lean), [scheduled](../formal/lean/audit/S1/EchoDetach.lean), [keep](../formal/lean/audit/S1/EchoTransfer.lean), [visits](../formal/lean/audit/S1/EchoTransfer.lean), [service](../formal/lean/audit/S1/EchoTransfer.lean), [cleanup](../formal/lean/audit/S1/EchoTransfer.lean), [fromBytes](../formal/lean/audit/S1/EchoTransfer.lean), [setup](../formal/lean/audit/S1/EchoTransfer.lean), [advance](../formal/lean/audit/S1/HostEchoAccepted.lean), [saturates](../formal/lean/audit/S1/HostEchoShutdown.lean), [afterPoll](../formal/lean/audit/S1/HostEchoShutdown.lean), [Site.capture](../formal/lean/audit/S1/HostEchoLockReady.lean), [progress](../formal/lean/audit/S1/HostEchoLockStep.lean), [linked](../formal/lean/audit/S1/EchoBoundaries.lean), [receive](../formal/lean/audit/S1/EchoReceiveTrace.lean), [execute](../formal/lean/audit/S1/EchoReceiveRun.lean), [Site.trace](../formal/lean/audit/S1/EchoReceiveCode.lean), [Bundle.prepared](../formal/lean/audit/S1/EchoCloseRun.lean), [Bundle.finished](../formal/lean/audit/S1/EchoCloseRun.lean), [Bundle.closing](../formal/lean/audit/S1/EchoCloseRun.lean), [Bundle.noParent](../formal/lean/audit/S1/EchoCloseRun.lean), [dispatch](../formal/lean/audit/S1/EchoWorkerDispatch.lean), [service](../formal/lean/audit/S1/EchoWorkerService.lean), [Interleaves.funded](../formal/lean/audit/S1/EchoWorkerOrder.lean), [Scheduled.replay](../formal/lean/audit/S1/EchoWorkerTally.lean), [complete](../formal/lean/audit/S1/EchoWorkerPublish.lean), [unchanged](../formal/lean/audit/S1/EchoWorkerMixed.lean), [Mixed.exactValue](../formal/lean/audit/S1/EchoWorkerMixed.lean), [checked](../formal/lean/audit/S1/EchoStartCode.lean), [Worker.handoff](../formal/lean/audit/S1/EchoStartHandoff.lean), [Worker.visit](../formal/lean/audit/S1/EchoStartRun.lean), [senderReady](../formal/lean/audit/S1/EchoFrameCallRun.lean), [fromBytes](../formal/lean/audit/S1/EchoFrameCallCode.lean), [advance](../formal/lean/audit/S1/EchoWriteback.lean), [Moved.boundaries](../formal/lean/audit/S1/EchoWritebackCall.lean), [follow](../formal/lean/audit/S1/EchoInnerLoop.lean), [linked](../formal/lean/audit/S1/EchoInnerCheck.lean), [Bundle.run](../formal/lean/audit/S1/EchoInnerCheck.lean), [Bridge.advance](../formal/lean/audit/S1/EchoHandoffControl.lean), [Bridge.roundClear](../formal/lean/audit/S1/EchoHandoffClear.lean), [Bridge.nonpositive](../formal/lean/audit/S1/EchoHandoffExit.lean), [Bridge.exitControl](../formal/lean/audit/S1/EchoHandoffLeave.lean), [Link.acquire](../formal/lean/audit/S1/EchoExitLock.lean), [Link.route](../formal/lean/audit/S1/EchoExitRun.lean), [Link.liveFinish](../formal/lean/audit/S1/EchoCloseLiveRun.lean), [Bundle.wakeLive](../formal/lean/audit/S1/EchoCloseLiveWake.lean), [Bundle.noParentLive](../formal/lean/audit/S1/EchoCloseLiveWake.lean), [Counts.capture](../formal/lean/audit/S1/EchoWorkerCapture.lean), [Counts.publish](../formal/lean/audit/S1/EchoWorkerPublishStep.lean), [certified](../formal/lean/audit/S1/EchoTurnSite.lean), [Site.cycle](../formal/lean/audit/S1/EchoTurnCycle.lean), [Site.follow](../formal/lean/audit/S1/EchoTurnRoute.lean), [Site.run](../formal/lean/audit/S1/EchoTurnRun.lean), [round](../formal/lean/audit/S1/EchoParentRound.lean), [configure](../formal/lean/audit/S1/EchoParentRead.lean), [listen](../formal/lean/audit/S1/EchoParentListen.lean), [certified](../formal/lean/audit/S1/EchoParentRun.lean), [Fork.detach](../formal/lean/audit/S1/EchoParentSpawn.lean), [Fork.scheduled](../formal/lean/audit/S1/EchoParentWorker.lean), [acceptedPositive](../formal/lean/audit/S1/EchoParentBridge.lean), [Request.fork](../formal/lean/audit/S1/EchoParentBridge.lean), [Run.serve](../formal/lean/audit/S1/EchoParentBridge.lean), [Fork.handle](../formal/lean/audit/S1/EchoParentRoute.lean), [handled](../formal/lean/audit/S1/EchoParentRoute.lean)

**Source:** [draw](../formal/lean/audit/S1/DataBoxOracle.lean), [main](../formal/lean/audit/S1/DataBoxOracleCases.lean), [function](../formal/lean/audit/S1/DataBoxNestedEntry.lean), [Facts](../formal/lean/audit/S1/HostBuffers.lean), [run](../formal/lean/audit/S1/GateLoop.lean), [bind](../formal/lean/audit/S1/gate.py), [accepts](../formal/lean/audit/S1/HostSignatures.lean), [sites](../formal/lean/audit/S1/windows_host.py), [step](../formal/lean/audit/S1/HostStep.lean), [engine](../formal/lean/audit/S1/HostEngine.lean), [verify](../formal/lean/audit/S1/GateBytesResult.lean), [checkBytes](../formal/lean/audit/S1/HostPrefixProof.lean), [entry](../formal/lean/audit/S1/HostBoxEntry.lean), [run](../formal/lean/audit/S1/EchoLock.lean), [request](../formal/lean/audit/S1/EchoLockTasks.lean), [check](../formal/lean/audit/S1/echo_lock.py), [prepare](../formal/lean/audit/S1/HostReserve.lean), [choose](../formal/lean/audit/S1/HostReserveStep.lean), [entry](../formal/lean/audit/S1/HostReserveRun.lean), [checkBytes](../formal/lean/audit/S1/EchoRecordSafe.lean), [verifyLock](../formal/lean/audit/S1/EchoRecordSchedule.lean), [join](../formal/lean/audit/S1/CallParent.lean), [delivery](../formal/lean/audit/S1/HostParentRun.lean), [replay](../formal/lean/audit/S1/host_parent.py), [checkMain](../formal/lean/audit/S1/GateEntryShape.lean), [verify](../formal/lean/audit/S1/GateEntryResult.lean), [replay](../formal/lean/audit/S1/gate_entry.py), [samples](../formal/lean/audit/S1/GateEntryReply.lean), [Exact](../formal/lean/audit/S1/GateEntryEvery.lean), [Mode](../formal/lean/audit/S1/GateEntryInner.lean), [EveryDraw](../formal/lean/audit/S1/GateEntryEvery.lean), [Local](../formal/lean/audit/S1/HostHeapChoice.lean), [generate](../formal/lean/audit/S1/HostHeapStep.lean), [verify](../formal/lean/audit/S1/HostHeapCheck.lean), [main](../formal/lean/audit/S1/HostHeapCases.lean), [rights](../formal/lean/audit/S1/SharedCells.lean), [extract](../formal/lean/audit/S1/EchoSharedCore.lean), [advance](../formal/lean/audit/S1/EchoSharedRun.lean), [verifyLock](../formal/lean/audit/S1/EchoSharedTask.lean), [replay](../formal/lean/audit/S1/echo_shared.py), [gaps](../formal/lean/audit/S1/EchoSharedLoop.lean), [verifyLoop](../formal/lean/audit/S1/EchoSharedLoop.lean), [wrapped](../formal/lean/audit/S1/SharedValues.lean), [build](../formal/lean/audit/S1/EchoSharedEntry.lean), [replay](../formal/lean/audit/S1/echo_frames.py), [add](../formal/lean/audit/S1/AtomicWords.lean), [locations](../formal/lean/audit/S1/EchoAtomicCore.lean), [request](../formal/lean/audit/S1/EchoAtomicRun.lean), [consume](../formal/lean/audit/S1/EchoAtomicBalance.lean), [replay](../formal/lean/audit/S1/echo_atomic.py), [threshold](../formal/lean/audit/S1/HostHeapCutoff.lean), [once](../formal/lean/audit/S1/HostHeapOnce.lean), [dispatch](../formal/lean/audit/S1/HostTaskMachine.lean), [rules](../formal/lean/audit/S1/HostTaskStep.lean), [driver](../formal/lean/audit/S1/HostTaskPair.lean), [tick](../formal/lean/audit/S1/HostTaskRun.lean), [replay](../formal/lean/audit/S1/host_tasks.py), [spends](../formal/lean/audit/S1/TaskBudget.lean), [finishes](../formal/lean/audit/S1/TaskTermination.lean), [allowance](../formal/lean/audit/S1/TaskWorkerBound.lean), [price](../formal/lean/audit/S1/HostTaskCeiling.lean), [count](../formal/lean/audit/S1/HostTaskCount.lean), [variants](../formal/lean/audit/S1/task_rights.py), [launch](../formal/lean/audit/S1/TaskExtract.lean), [driver](../formal/lean/audit/S1/HostTaskFork.lean), [matchesPlan](../formal/lean/audit/S1/HostTaskAgreement.lean), [fixtures](../formal/lean/audit/S1/task_fork.py), [owner](../formal/lean/audit/S1/EchoPending.lean), [ordinaryStep](../formal/lean/audit/S1/EchoPendingStep.lean), [History](../formal/lean/audit/S1/EchoPendingHistory.lean), [dispatch](../formal/lean/audit/S1/EchoPendingMachine.lean), [Position](../formal/lean/audit/S1/EchoPendingParent.lean), [entryLoop](../formal/lean/audit/S1/EchoPendingDecode.lean), [Complete](../formal/lean/audit/S1/EchoPendingExit.lean), [replay](../formal/lean/audit/S1/echo_pending.py), [post](../formal/lean/audit/S1/EchoWake.lean), [needs](../formal/lean/audit/S1/EchoWakeSteps.lean), [Ending](../formal/lean/audit/S1/EchoWakeProgress.lean), [budget](../formal/lean/audit/S1/EchoWakeBound.lean), [Finishes](../formal/lean/audit/S1/EchoWakeExit.lean), [replay](../formal/lean/audit/S1/echo_wake.py), [Hit](../formal/lean/audit/S1/GateFixedResult.lean), [Criterion](../formal/lean/audit/S1/GateFixedResult.lean), [TicketTypes](../formal/lean/audit/S1/HostTicketTypes.lean), [Frame](../formal/lean/audit/S1/HostStaticSite.lean), [advance](../formal/lean/audit/S1/HostStaticSite.lean), [sequence](../formal/lean/audit/S1/HostStaticSequence.lean), [main](../formal/lean/audit/S1/HostStaticProbe.lean), [function](../formal/lean/audit/S1/HostStaticFlow.lean), [Inv](../formal/lean/audit/S1/HostFlowState.lean), [Reason](../formal/lean/audit/S1/HostFlowDrive.lean), [Protected](../formal/lean/audit/S1/HostFlowBytes.lean), [main](../formal/lean/audit/S1/HostStaticFlowProbe.lean), [main](../formal/lean/audit/S1/HostFlowInvoke.lean), [main](../formal/lean/audit/S1/HostFlowSend.lean), [selection](../formal/lean/audit/S1/HostFlowSelection.lean), [borrow](../formal/lean/audit/S1/HostStackBorrow.lean), [consoleStep](../formal/lean/audit/S1/HostStackConsole.lean), [Stacked](../formal/lean/audit/S1/HostFlowState.lean), [AtCall](../formal/lean/audit/S1/HostFlowState.lean), [main](../formal/lean/audit/S1/HostStackProbe.lean), [main](../formal/lean/audit/S1/HostStackInvoke.lean), [main](../formal/lean/audit/S1/HostConsoleGate.lean), [Origin.lengths](../formal/lean/audit/S1/HostFlowState.lean), [main](../formal/lean/audit/S1/HostLoanInvoke.lean), [main](../formal/lean/audit/S1/HostConsoleReadyProbe.lean), [main](../formal/lean/audit/S1/HostConsoleProbe.lean), [main](../formal/lean/audit/S1/HostDepthSelectionProbe.lean), [layout](../formal/lean/audit/S1/EchoFixedSlots.lean), [Drops](../formal/lean/audit/S1/EchoFixedBytes.lean), [relay](../formal/lean/audit/S1/HostClosure.lean), [Snapshot](../formal/lean/audit/S1/HostSpawn.lean), [consume](../formal/lean/audit/S1/HostDetach.lean), [dispatch](../formal/lean/audit/S1/EchoDetach.lean), [check](../formal/lean/audit/S1/echo_transfer.py), [launch](../formal/lean/audit/S1/EchoTransfer.lean), [repeatVisits](../formal/lean/audit/S1/EchoTransfer.lean), [main](../formal/lean/audit/S1/EchoTransferProbe.lean), [tick](../formal/lean/audit/S1/HostEchoAccepted.lean), [verify](../formal/lean/audit/S1/HostEchoShutdown.lean), [main](../formal/lean/audit/S1/HostEchoShutdownProbe.lean), [verifyBytes](../formal/lean/audit/S1/HostEchoLockStep.lean), [main](../formal/lean/audit/S1/HostEchoLockProbe.lean), [main](../formal/lean/audit/S1/EchoBoundariesProbe.lean), [verifyBytes](../formal/lean/audit/S1/EchoReceiveCode.lean), [main](../formal/lean/audit/S1/EchoReceiveProbe.lean), [verify](../formal/lean/audit/S1/EchoCloseRun.lean), [main](../formal/lean/audit/S1/EchoCloseProbe.lean), [main](../formal/lean/audit/S1/EchoWorkerServiceProbe.lean), [main](../formal/lean/audit/S1/EchoWorkerPublishProbe.lean), [main](../formal/lean/audit/S1/EchoStartProbe.lean), [main](../formal/lean/audit/S1/EchoFrameCallProbe.lean), [main](../formal/lean/audit/S1/EchoWritebackProbe.lean), [verifyBytes](../formal/lean/audit/S1/EchoInnerCheck.lean), [main](../formal/lean/audit/S1/EchoInnerProbe.lean), [main](../formal/lean/audit/S1/EchoHandoffProbe.lean), [main](../formal/lean/audit/S1/EchoHandoffExitProbe.lean), [main](../formal/lean/audit/S1/EchoExitProbe.lean), [main](../formal/lean/audit/S1/EchoCloseLiveProbe.lean), [verify](../formal/lean/audit/S1/EchoTurnSite.lean), [main](../formal/lean/audit/S1/EchoTurnProbe.lean), [verifyBytes](../formal/lean/audit/S1/EchoParentCheck.lean), [main](../formal/lean/audit/S1/EchoParentProbe.lean), [main](../formal/lean/audit/S1/EchoParentBridgeProbe.lean)

**Depends on:** S1-02, S1-10

**Remaining:** Static progress for allocation across calls, general Vec layouts and projections, Shared allocation with failure, SharedClone, general ghost state and byte strings, Arg::Const beyond read-only byte arrays, Spawn, WithLock, atomics and scheduling. The allocation proof still permits named language faults. S1-12 covers a restricted scratch call rule, immutable slice snapshots and constant byte loans, five console output forms and completed byte reads. Workspace exhaustion, blocking, output history, formatting, flushing and execution of arbitrary host calls in the general interpreter remain open.

**Evidence:** The one-frame oracle proof permits BoxTryNew calls in branches, switches and loops, including repeated draws at the same site. Each success issues one fresh identity. Refusal retires the argument owners, and either outcome consumes one draw. Every ordinary return accounts for exactly the input owners and the fresh identities actually issued. The abstract host outcomes agree exactly with integer-list buffer facts. Lean proved the two released gate bounds and the first nonzero successful result for the modeled draw loop over any admitted finite prefix. The 51 host tags map one to one to the model with exact effects. The Windows comparison checked 36 host declarations and 57 call sites. For prepared calls the store transition has exactly the modeled outcomes and permits immediate reuse. The projected gate loop returns the first successful nonzero byte. The call machine proves a bounded host rule for prepared instructions. From the checked bytes, Gate draw has a correct execution for every returning prefix and no uniform step bound. The Crypto signing wrapper satisfies its four decoded postconditions for every admitted reply. Successful nested calls with boxes and host effects preserve control and account for issued and retired owners. Finite successful Echo mutex firings on one cell replay sequentially and preserve other cells. An external association supplies its handle. Whole vector reservations in supported layouts consume exactly the required allocation draws and preserve element owners across an exclusive loan. Successful growth retires previous storage and takes a fresh identity. The released Echo closure preserves all valid counter inputs at depth two with 26 steps and fuel. This derives preservation across finite same-cell traces, and a unique publication and unlock from each checked capture and valid mutex. Successful host runs compose under a valid caller with checked return delivery and a successful continuation, preserving reply order and the returned host state. Gate's released entry has a depth-three execution returning zero for every admitted returning random prefix. The proof preserves the exact random effects and chosen unused tape. At depth three every admitted Gate entry stream and budget produces a resource limit or a correct zero return at the first accepted reply. A stream of errors rules out guaranteed return. The shared loop induction now proves the standalone draw result for every host stream at depth two. Its returned byte comes from the first successful nonzero reply. Mixed host, box and vector conditions characterize every pair of allocation and host streams. The finite checker handles allocation paths before a host call and tracks owners through suspended frames. The released Echo handle projection checks allocation failures, clone and spawn, nonexclusive cell rights, the worker handle and the mutex identity at the service lock. Both spawn outcomes preserve the pool rights invariant. The parent references survive repeated launches when intervening effects respect their checked write sets. The address-free interpreter restores Echo's parent frame after argument collection and on the second allocation denial. Host operations preserve every slot outside their write set. All five atomic operations preserve the typed integer specification under the continuation premises. For accounted Echo histories, the shutdown test recognizes an empty outstanding list when the accepted count fits a u64. The control rank and stability under appending unused identities give a single fuel check for every fixed control budget. The policy observes the cursor and program state without the unused names. A suspended mixed call retains worker and cell rights. Under the local driver rules the shared scheduler preserves typed frames and can always advance a running pool. The external Gate fork and join driver meets these rules for all positive depths with separate task worlds. A decreasing sum of live task allowances establishes bounded termination with progress. Every schedule of the projected worker returns within 11 steps. Gate with explicit limits returns within both fuel values plus ten transitions. The direct worker driver executes the selected closure and its nested calls. For the checked capture-free layout it agrees with the projected result set, forces the worker predicate on successful spawn and bounds every schedule. Local dispatch obligations derive Echo accounting on arbitrary running prefixes. In the checked projection every exit has counted exactly the nonzero connection limit, even if workers run between the load and branch. Every enabled schedule of the Echo wait projection terminates from a reachable poll with either initial permit. The bound includes coalesced signals, suspension, delivery and return. Service work is represented by a completion action. At the two certified depths, the released Gate draw and entry return on a given adaptive stream exactly when a finite prefix reaches an accepted byte. A common sufficient step and fuel budget preserves the exact remaining stream and charges. Otherwise both runs exhaust every finite budget. Static models with typed ticket destinations imply dispatch and are preserved through every admitted host reply. Checked prefixes may interleave host calls and local operations with named language faults. An isolated checked activation preserves its frame across branches, loops, assignments, host calls and returns for every admissible input and reply tape. A rejection names a language fault or a reached resource limit. The selection proof synchronizes suspended activations and continuations across direct calls with value or shared arguments, including byte constants and checked ranges. A depth stop identifies a direct call to an allowed slot. Exclusive slice lengths survive nested calls and returns. Console byte events use checked views. Above the scanned depth and initial rank a limit identifies step exhaustion. Echo projections account for the allocation switches, task handoff, two closure moves, service handle drops and restoration of caller permissions at detach. Returning service paths use the saved continuation at nested calls. Every finite list of valid projected Echo launches preserves caller permissions and produces one service capture per granted worker. Successful setup supplies the required handle slots. The decoded Echo listener counts attempts with saturation and its fired poll detects completion under aligned histories below the wrap boundary. The lock step derives the loans from the typed worker store, publishes the exact pair and resumes the original caller with both handles. Windows Echo uses one worker for receive and close and one table for listener and completion. Starting from zero, every order-preserving merge of worker reports gives the exact saturated totals when dispatched on that mutex, including in traces with unrelated actions. The Windows worker starts from its closure frame. For every drain from a ready prefix the worker updates its byte count and stop flag and preserves the received count and socket through all sends and shifts. The Windows Echo outer loop threads stores and host replies from initialization to close. Its counter requests use exactly the received and sent counts from each batch. Publication uses the supplied scheduler position and valid mutex. Windows Echo checks listener startup, accepting and counting the socket, both fork outcomes and closure entry. The granted worker uses that socket and parent tag through the receive history and close.

**Negative controls:** Ten successful oracle executions, eleven malformed variants, two invalid inputs and five resource limits. The nested audit adds 21 executions and 14 controls. Host controls include short and failed writes, invalid windows, malformed witnesses, zero-only prefixes, nine reduced-premise counterexamples, seven release changes and four changed Core projections. The host observer rejected two changes per declaration and two per call site. All 57 sites handled two synthetic replies each with 183 further negative controls. The gate probe checked nine traces and four refusals. The extended host audit checked 2,964 theorem declarations, nine typed draws, 18 signing wrapper calls, 38 additional draw refusals and 20 altered signing declarations or contracts. The mixed engine checked eight runs and nine controls. Echo covered 288 callback executions, two orders, four unlock replays and 21 refusals. Forty nested calls, ten direct loans, one canonical byte entry and eight refusals for vector growth. The expanded audit covered 451 theorem declarations, 256 additional bounded callback runs and three wrapper and site controls. The parent replay audited 134 theorem declarations and the shared lock proof replayed 288 callback runs and four unlock paths. The entry audit checked 181 declarations, all 255 nonzero bytes both immediately and after retries, four budget refusals and twelve input controls. The enlarged audit covered 211 theorem declarations, six waiting prefixes and 18 step and fuel boundary checks. The revised entry and combined audits checked 224 and 35 declarations with 510 paired runs and five resource refusals. The expanded 404-declaration replay checked ten inputs on all allocation paths, 27 false postconditions, four budget pairs and ten refusals. The sharing replay audited 198 declarations, 12 allocation paths, three repeated launches and 30 refusals. The expanded sharing replay checked 230 declarations, all 43 intervening sites and nine additional controls. The 277-declaration frame replay checked 24 allocation paths and six complete transfers. It refused 48 invalid transfers. The 111-declaration replay checked 66 scheduler outcomes, 12 counter calls, 16 decisions and four attempts. It rejected 12 wrong handles, 19 program edits, six invalid events and trailing data. The 454-declaration replay checked ten inputs, 60 safety runs and 30 returns. It refused 37 false policies and two uncovered host executions, and distinguished safety from return at two short budgets. The 137-declaration replay passed 36 schedules and refused six unavailable transitions. The worker audit checked 88 conclusions. The extended 271-declaration Gate replay also checked 50 exact transition counts. The comparison audited 206 declarations across four compiler inputs, six passing budgets and 18 negative controls. The 163-declaration replay exercised 19 schedules including six stale samples and five boundary checks. It refused 21 edited instructions or declarations and trailing data. The wait replay checked 233 declarations, 78,724 schedules, 2,306 blocked and 5,420 awakened prefixes. At most 20 steps were needed for the six initial pools. Trailing data was refused. The 254-declaration entry replay includes a permanent zero source, an error source and a first accepted byte after every finite number of zeros. The 36-declaration bundle audit carries the criterion through the canonical package check. All 57 sites passed the repeated-call checks on synthetic states. Static and runtime checks protected 78 destinations. Four TLS sites used the actual casts and nine range checks for three lengths. Eleven of 32 rules v2 bodies pass from entry. The original Echo send loop and Crypto prefix function gave 33 returns on synthetic replies. Controls cover 132 limits, 99 invalid replies and a counter overflow. Closed selections cover 19 of 32 Windows service functions and ten of 57 host sites. Tests reject missing and changed callees, exercise depth limits in Gate and Files and check two projected console events in Gate main. With exclusive loans and byte output, closed selections cover 29 of 32 Windows service bodies and 51 of 57 host sites. The scan rejects 18 smaller depths and a recursive Gate call. Echo and TLS exercise loan restoration. The original service exercises three control traces, four allocation outcomes, six worker launches and six refusals. The probes reject changes to declarations, instructions, grants and frames. Eight visits include consecutive refusals and five grants. Eight changes to slots, permissions or inputs were refused. Checked 66 counter windows, 132 decisions, one wrap boundary and 16 worker lock cases. The probes refused five listener edits, two invalid runs and 11 worker controls. Probes ran 15 receive traces, 54 close paths, six ordered merges and two misordered streams. The latter lost credit. Three short callback budgets failed. Probes checked ten receive entries, seven loop exits, frame and send openings, two short sends and two shifts. Missing local tables, progress type, preconditions and changed bytes were rejected. Covered every exit, ten lock callbacks, two restarts, root and nested closes, stale unused temporaries and 18 short budgets. Probed four grants and four denials with twelve mutation refusals, five setups including both shared allocation failures and three accepts. Rejected changed instructions, intrinsics, loopback data, depth and Core bytes.

**Reproduce:** [data_box_oracle.md](../formal/lean/audit/S1/data_box_oracle.md), [data_box_nested.md](../formal/lean/audit/S1/data_box_nested.md), [real_goals.md](../formal/lean/audit/S1/real_goals.md), [host_box.md](../formal/lean/audit/S1/host_box.md), [TASK-RIGHTS.md](../formal/lean/audit/S1/TASK-RIGHTS.md)

### S1-05 Scalar releases from bytes to total correctness

**Status:** conditional

**Proof:** [sound](../formal/lean/audit/S1/CoreVCEntryRelease.lean), [total](../formal/lean/audit/S1/CoreVCEntryRelease.lean)

**Assumes:** A qualified arithmetic kernel and acceptance by the Lean checker of the scalar fragment.

**Remaining:** Everything outside the projected scalar fragment, and correspondence with the Rust verifier (S1-07).

**Negative controls:** Listed in the linked guides.

**Reproduce:** [CORE-VC-VERIFIED.md](../formal/lean/audit/S1/CORE-VC-VERIFIED.md), [CORE-VC-ENTRY.md](../formal/lean/audit/S1/CORE-VC-ENTRY.md)

### S1-06 AllGoals implies Correct for arbitrary Core programs

**Status:** open

**Proof:** [possible](../formal/lean/audit/S1/FilesKernel.lean), [protectedBytes](../formal/lean/audit/S1/FilesReleased.lean), [recorded](../formal/lean/audit/S1/StatsRefinement.lean), [realized_iff](../formal/lean/audit/S1/StatsRefinementTerms.lean), [satJoin](../formal/lean/audit/S1/StatsJoins.lean), [digitWindow](../formal/lean/audit/S1/EchoGuards.lean), [unchanged](../formal/lean/audit/S1/Prefix.lean), [credential](../formal/lean/audit/S1/TlsPaths.lean), [sound](../formal/lean/audit/S1/StatsConstructorRun.lean), [accepts](../formal/lean/audit/S1/StatsConstructorVerdict.lean), [correct](../formal/lean/audit/S1/StatsConstructorPackage.lean), [exactPromise](../formal/lean/audit/S1/StatsConstructorBridge.lean), [binding](../formal/lean/audit/S1/StatsConsumerBind.lean), [sound](../formal/lean/audit/S1/StatsConsumerGoal.lean), [correct](../formal/lean/audit/S1/StatsConsumerPackage.lean), [exchange](../formal/lean/audit/S1/StatsCounterLoan.lean), [rule](../formal/lean/audit/S1/StatsCounterRule.lean), [localRun](../formal/lean/audit/S1/EchoRecordRun.lean), [Exec.logic](../formal/lean/audit/S1/EchoRecordLogic.lean), [updates](../formal/lean/audit/S1/EchoRecordTable.lean), [sound](../formal/lean/audit/S1/EchoRecordTable.lean), [valid](../formal/lean/audit/S1/DataScalarReplay.lean), [settled](../formal/lean/audit/S1/DataScalarReplay.lean), [sound](../formal/lean/audit/S1/GateBundle.lean), [equivalent](../formal/lean/audit/S1/HostConditionProof.lean), [invariantIff](../formal/lean/audit/S1/HostInvariant.lean), [functionIff](../formal/lean/audit/S1/HostConditionFunction.lean), [packageFromBytes](../formal/lean/audit/S1/HostConditionPackage.lean), [gate](../formal/lean/audit/S1/HostConditionCases.lean), [prefixCall](../formal/lean/audit/S1/HostConditionCases.lean), [liftEntry](../formal/lean/audit/S1/HostOrdinary.lean), [correct](../formal/lean/audit/S1/HostFinite.lean), [defined](../formal/lean/audit/S1/HostFiniteFiles.lean), [certified](../formal/lean/audit/S1/HostFiniteFiles.lean), [exactRun](../formal/lean/audit/S1/HostHeapBridge.lean), [entryIff](../formal/lean/audit/S1/HostHeapFinite.lean), [certified](../formal/lean/audit/S1/HostHeapFinite.lean), [octetHeap](../formal/lean/audit/S1/HostFiniteInstances.lean), [escapeHeap](../formal/lean/audit/S1/HostFiniteInstances.lean), [compareRuns](../formal/lean/audit/S1/HostHeapBridge.lean), [acceptedRun](../formal/lean/audit/S1/HostHeapDeclarations.lean), [extendTable](../formal/lean/audit/S1/HostHeapLifting.lean), [gate](../formal/lean/audit/S1/HostHeapLifting.lean), [prefixCall](../formal/lean/audit/S1/HostHeapLifting.lean), [equivalent](../formal/lean/audit/S1/HostHeapContracts.lean), [fromBytes](../formal/lean/audit/S1/HostHeapContracts.lean), [files](../formal/lean/audit/S1/HostHeapContracts.lean), [octet](../formal/lean/audit/S1/HostHeapContracts.lean), [escape](../formal/lean/audit/S1/HostHeapContracts.lean), [initial](../formal/lean/audit/S1/HostDepthScan.lean), [stepOK](../formal/lean/audit/S1/HostDepthStep.lean), [effect](../formal/lean/audit/S1/HostDepthCall.lean), [sameControl](../formal/lean/audit/S1/HostDepthControl.lean), [transfer](../formal/lean/audit/S1/HostDepthProof.lean), [scalar](../formal/lean/audit/S1/HostDepthScalar.lean), [hostRow](../formal/lean/audit/S1/HostDepthPackage.lean), [sound](../formal/lean/audit/S1/HostDepthGate.lean), [spliceValue](../formal/lean/audit/S1/HostQuestionFacts.lean), [windowSound](../formal/lean/audit/S1/HostQuestionFacts.lean), [expanded](../formal/lean/audit/S1/HostQuestions.lean), [unchanged](../formal/lean/audit/S1/HostQuestions.lean), [retains](../formal/lean/audit/S1/HostQuestions.lean), [generated](../formal/lean/audit/S1/HostQuestionSound.lean), [supported](../formal/lean/audit/S1/HostQuestionChecks.lean), [controls](../formal/lean/audit/S1/HostQuestionChecks.lean), [rangeBounds](../formal/lean/audit/S1/HostQuestionRange.lean), [loanValue](../formal/lean/audit/S1/HostQuestionRange.lean), [outside](../formal/lean/audit/S1/HostQuestionFixed.lean), [named](../formal/lean/audit/S1/HostQuestionFixed.lean), [expanded](../formal/lean/audit/S1/HostQuestionFixedFacts.lean), [generated](../formal/lean/audit/S1/HostQuestionFixedFacts.lean), [fixedTuples](../formal/lean/audit/S1/HostQuestionChecks.lean), [matchesPost](../formal/lean/audit/S1/PairQuestionFacts.lean), [matchesAssertion](../formal/lean/audit/S1/PairQuestionFacts.lean), [demanded](../formal/lean/audit/S1/PairQuestionFacts.lean), [lockShape](../formal/lean/audit/S1/ThreadQuestions.lean), [lockValid](../formal/lean/audit/S1/ThreadQuestionFacts.lean), [lockFrame](../formal/lean/audit/S1/ThreadQuestionFacts.lean), [spawnFrame](../formal/lean/audit/S1/ThreadQuestionFacts.lean), [updated](../formal/lean/audit/S1/EchoValues.lean), [portValue](../formal/lean/audit/S1/EchoValues.lean), [portCorrect](../formal/lean/audit/S1/EchoValues.lean), [exactRange](../formal/lean/audit/S1/HostQuestionStatus.lean), [sound](../formal/lean/audit/S1/HostQuestionStatus.lean), [scalarSound](../formal/lean/audit/S1/HostQuestionSound.lean), [indexState](../formal/lean/audit/S1/HostQuestionRangeState.lean), [rangeStep](../formal/lean/audit/S1/HostQuestionRangeStep.lean), [loanAfter](../formal/lean/audit/S1/HostQuestionRangeLoan.lean), [rangeUse](../formal/lean/audit/S1/HostQuestionRangeUse.lean), [created_iff](../formal/lean/audit/S1/ThreadConstructorFacts.lean), [createdCall](../formal/lean/audit/S1/ThreadConstructorFacts.lean), [wrongPost](../formal/lean/audit/S1/ThreadConstructorCases.lean), [value](../formal/lean/audit/S1/EchoDecimal.lean), [truth](../formal/lean/audit/S1/EchoPort.lean), [sound](../formal/lean/audit/S1/EchoModel.lean), [enter](../formal/lean/audit/S1/DataCallExtend.lean), [Obligation.withTypes](../formal/lean/audit/S1/DataGoalExtend.lean), [promises_iff](../formal/lean/audit/S1/EchoParse.lean), [total](../formal/lean/audit/S1/EchoParseRun.lean), [totalOriginal](../formal/lean/audit/S1/EchoParseOriginal.lean), [fromBytes](../formal/lean/audit/S1/EchoParseBytes.lean), [scalarCount](../formal/lean/audit/S1/HostScalarInputs.lean), [scalarShape](../formal/lean/audit/S1/HostScalarShape.lean), [scalarState](../formal/lean/audit/S1/HostScalarState.lean), [scalarStep](../formal/lean/audit/S1/HostScalarStep.lean), [scalarPost](../formal/lean/audit/S1/HostScalarWP.lean), [scalarWP](../formal/lean/audit/S1/HostScalarWP.lean), [resultClause](../formal/lean/audit/S1/EchoRowFacts.lean), [valid](../formal/lean/audit/S1/EchoRowBridge.lean), [total](../formal/lean/audit/S1/EchoRowBridge.lean), [bufferStep](../formal/lean/audit/S1/HostBufferStep.lean), [fixedStep](../formal/lean/audit/S1/HostFixedStep.lean), [jointModel](../formal/lean/audit/S1/HostFixedFollows.lean), [symbolicCases](../formal/lean/audit/S1/HostSymbolicWP.lean), [symbolicStep](../formal/lean/audit/S1/HostSymbolicWP.lean), [symbolicPost](../formal/lean/audit/S1/HostSymbolicWP.lean), [symbolicWP](../formal/lean/audit/S1/HostSymbolicWP.lean), [equalRows.sound](../formal/lean/audit/S1/DataGoalExtend.lean), [mean.withLayout](../formal/lean/audit/S1/DataSpecExtend.lean), [Promises.withLayout](../formal/lean/audit/S1/DataSpecExtend.lean), [extension](../formal/lean/audit/S1/DataSubsetCheck.lean), [correct](../formal/lean/audit/S1/DataSubsetProof.lean), [modeled](../formal/lean/audit/S1/DataSubsetProof.lean), [valid](../formal/lean/audit/S1/DataSubsetScalar.lean), [discharge](../formal/lean/audit/S1/DataSubsetCert.lean), [certified](../formal/lean/audit/S1/DataSubsetCert.lean), [Scalar.certified](../formal/lean/audit/S1/DataSubsetCert.lean), [checkedWP](../formal/lean/audit/S1/HostStaticWP.lean), [prefixWP](../formal/lean/audit/S1/HostStaticWP.lean), [discharge](../formal/lean/audit/S1/HostFlowDuties.lean), [condition](../formal/lean/audit/S1/HostFlowContracts.lean), [selectionSound](../formal/lean/audit/S1/HostFlowContracts.lean), [packageSound](../formal/lean/audit/S1/HostFlowContracts.lean), [checks](../formal/lean/audit/S1/HostFlowWrapper.lean), [satisfiesFromBytes](../formal/lean/audit/S1/HostFlowWrapper.lean), [decoded](../formal/lean/audit/S1/HostFlowPrefix.lean), [fromBytes](../formal/lean/audit/S1/HostFlowPrefix.lean), [walked](../formal/lean/audit/S1/HostFlowGoals.lean), [matchesGenerator](../formal/lean/audit/S1/HostFlowGoals.lean), [allGoalsCorrect](../formal/lean/audit/S1/HostFlowGoals.lean), [allObservations](../formal/lean/audit/S1/HostFlowGoals.lean), [justified](../formal/lean/audit/S1/HostWindowRows.lean), [valid](../formal/lean/audit/S1/HostWindowRows.lean), [certified](../formal/lean/audit/S1/HostWindowRows.lean), [checked](../formal/lean/audit/S1/HostWindowRows.lean), [executable](../formal/lean/audit/S1/EchoSelectedRows.lean), [unique](../formal/lean/audit/S1/EchoPortLiteral.lean), [forced](../formal/lean/audit/S1/EchoPortLiteral.lean), [sound](../formal/lean/audit/S1/EchoPortAssertions.lean), [certified](../formal/lean/audit/S1/EchoPortAssertions.lean), [transfer](../formal/lean/audit/S1/EchoPair.lean), [afterFirst](../formal/lean/audit/S1/EchoPair.lean), [afterSecond](../formal/lean/audit/S1/EchoPair.lean), [valid](../formal/lean/audit/S1/EchoPair.lean), [sound](../formal/lean/audit/S1/EchoSelection.lean), [certified](../formal/lean/audit/S1/EchoSelection.lean), [initialRows](../formal/lean/audit/S1/HostFlowGoals.lean), [nextRows](../formal/lean/audit/S1/HostFlowGoals.lean), [finish](../formal/lean/audit/S1/HostFlowGoals.lean), [checks](../formal/lean/audit/S1/HostFlowSequence.lean), [allGoalsCorrect](../formal/lean/audit/S1/HostFlowSequence.lean), [allObservations](../formal/lean/audit/S1/HostFlowSequence.lean), [certified](../formal/lean/audit/S1/HostFlowSequence.lean), [ready](../formal/lean/audit/S1/EchoShiftInput.lean), [preserved](../formal/lean/audit/S1/EchoShiftInput.lean), [shifted](../formal/lean/audit/S1/EchoShiftInput.lean), [withSlices](../formal/lean/audit/S1/EchoShiftTyped.lean), [total](../formal/lean/audit/S1/EchoShiftTyped.lean), [ready](../formal/lean/audit/S1/EchoFrameInput.lean), [promises_iff](../formal/lean/audit/S1/EchoFramePost.lean), [exactResult](../formal/lean/audit/S1/EchoFrameTyped.lean), [executes](../formal/lean/audit/S1/EchoFrameTyped.lean), [entry](../formal/lean/audit/S1/EchoTestEntries.lean), [certified](../formal/lean/audit/S1/EchoTestEntries.lean), [parses](../formal/lean/audit/S1/EchoTyped.lean), [frames](../formal/lean/audit/S1/EchoTyped.lean), [shifts](../formal/lean/audit/S1/EchoTyped.lean), [certified](../formal/lean/audit/S1/EchoTyped.lean), [finishAny](../formal/lean/audit/S1/HostFlowGoals.lean), [checked](../formal/lean/audit/S1/HostFlowPositions.lean), [keptOnReturn](../formal/lean/audit/S1/HostFlowKept.lean), [returnAction](../formal/lean/audit/S1/HostFlowKept.lean), [ordinary](../formal/lean/audit/S1/HostFlowOrdinary.lean), [plainGoal](../formal/lean/audit/S1/HostFlowOrdinary.lean), [ordinaryStep](../formal/lean/audit/S1/HostFlowLocal.lean), [valid](../formal/lean/audit/S1/HostLocalRules.lean), [localFacts](../formal/lean/audit/S1/HostFlowOrdinary.lean), [smaller](../formal/lean/audit/S1/HostFlowResume.lean), [choose](../formal/lean/audit/S1/HostFlowTiming.lean), [branchAction](../formal/lean/audit/S1/HostArmAction.lean), [armRows](../formal/lean/audit/S1/HostArmSuffix.lean), [armSuffix](../formal/lean/audit/S1/HostArmSuffix.lean), [constantValid](../formal/lean/audit/S1/HostLocalRules.lean), [initialPending](../formal/lean/audit/S1/HostPending.lean), [Pending.leave](../formal/lean/audit/S1/HostPending.lean), [Pending.headStep](../formal/lean/audit/S1/HostPendingHead.lean), [armJoin](../formal/lean/audit/S1/HostArmJoin.lean), [needed](../formal/lean/audit/S1/HostFlowResume.lean), [hostTail](../formal/lean/audit/S1/HostFlowResume.lean), [popped](../formal/lean/audit/S1/HostFlowResume.lean), [switchJoin](../formal/lean/audit/S1/HostSwitchJoin.lean), [switchAction](../formal/lean/audit/S1/HostSwitchAction.lean), [switchDispatch](../formal/lean/audit/S1/HostSwitchAction.lean), [checkedCase](../formal/lean/audit/S1/HostCaseTiming.lean), [caseTime](../formal/lean/audit/S1/HostCaseTiming.lean), [interval](../formal/lean/audit/S1/HostGuardRows.lean), [valid](../formal/lean/audit/S1/HostGuardRows.lean), [checked](../formal/lean/audit/S1/HostGuardRows.lean), [single](../formal/lean/audit/S1/HostFlowSequence.lean), [borrowed](../formal/lean/audit/S1/HostBorrow.lean), [rangeInput](../formal/lean/audit/S1/HostLoanInput.lean), [loanReply](../formal/lean/audit/S1/HostLoanReply.lean), [rangeCall](../formal/lean/audit/S1/HostLoanJoin.lean), [leafStart](../formal/lean/audit/S1/HostLeafLogic.lean), [directAction](../formal/lean/audit/S1/HostDirectAction.lean), [directStep](../formal/lean/audit/S1/HostDirectStep.lean), [childStep](../formal/lean/audit/S1/HostLeafRun.lean), [checked](../formal/lean/audit/S1/HostPortRows.lean), [borrowChecks](../formal/lean/audit/S1/HostBorrowFlow.lean), [fixed](../formal/lean/audit/S1/HostPortRun.lean), [executes](../formal/lean/audit/S1/HostPortRun.lean), [certified](../formal/lean/audit/S1/HostPortRun.lean), [entriesChecked](../formal/lean/audit/S1/HostPortEntries.lean), [returned](../formal/lean/audit/S1/HostIntegerEntry.lean), [integerResult](../formal/lean/audit/S1/HostIntegerEntry.lean), [typed](../formal/lean/audit/S1/HostPortTyped.lean), [reserve](../formal/lean/audit/S1/HostTimeAllowance.lean), [Leaf.bound](../formal/lean/audit/S1/HostLeafBound.lean), [uniformSlices](../formal/lean/audit/S1/HostByteBound.lean), [uniformBytes](../formal/lean/audit/S1/HostUniformBytes.lean), [timedChildStep](../formal/lean/audit/S1/HostTimedChild.lean), [timedDirectStep](../formal/lean/audit/S1/HostTimedDirect.lean), [timedChecks](../formal/lean/audit/S1/HostTimedChecks.lean), [terminates](../formal/lean/audit/S1/HostPortTotal.lean), [complete](../formal/lean/audit/S1/HostPortTotal.lean), [loopPlan](../formal/lean/audit/S1/HostLoopJoin.lean), [loopJoin](../formal/lean/audit/S1/HostLoopJoin.lean), [loopRank](../formal/lean/audit/S1/HostLoopRank.lean), [loopEnter](../formal/lean/audit/S1/HostLoopAction.lean), [loopTop](../formal/lean/audit/S1/HostLoopAction.lean), [loopGuard](../formal/lean/audit/S1/HostLoopAction.lean), [loopBack](../formal/lean/audit/S1/HostLoopAction.lean), [popWindow](../formal/lean/audit/S1/HostLoopAction.lean), [backCost](../formal/lean/audit/S1/HostLoopTiming.lean), [checks](../formal/lean/audit/S1/HostLoopLive.lean), [allGoalsCorrect](../formal/lean/audit/S1/HostLoopContracts.lean), [valid](../formal/lean/audit/S1/HostSendProof.lean), [checked](../formal/lean/audit/S1/HostSendRows.lean), [certified](../formal/lean/audit/S1/HostSendLoop.lean), [entry](../formal/lean/audit/S1/HostIntegerEntry.lean), [withEdge](../formal/lean/audit/S1/HostTimedEdges.lean), [standardCall](../formal/lean/audit/S1/HostValueJoin.lean), [valueCall](../formal/lean/audit/S1/HostValueJoin.lean), [valued](../formal/lean/audit/S1/HostScalarEdge.lean), [valueAction](../formal/lean/audit/S1/HostValueAction.lean), [valueBound](../formal/lean/audit/S1/HostValueTiming.lean), [timedValueStep](../formal/lean/audit/S1/HostTimedValue.lean), [valueChecks](../formal/lean/audit/S1/HostValueChecks.lean), [justified](../formal/lean/audit/S1/HostFilesRules.lean), [checked](../formal/lean/audit/S1/HostFilesRows.lean), [runs](../formal/lean/audit/S1/HostFilesRun.lean), [certified](../formal/lean/audit/S1/HostFilesRun.lean), [valuePair](../formal/lean/audit/S1/HostValuePair.lean), [paired](../formal/lean/audit/S1/HostPairEdge.lean), [pairBound](../formal/lean/audit/S1/HostTreeBound.lean), [timedPairStep](../formal/lean/audit/S1/HostTimedValues.lean), [pairChecks](../formal/lean/audit/S1/HostPairChecks.lean), [checked](../formal/lean/audit/S1/HostTlsRows.lean), [runs](../formal/lean/audit/S1/HostTlsRun.lean), [strengthen](../formal/lean/audit/S1/HostEntryStore.lean), [lengths](../formal/lean/audit/S1/HostEntryStore.lean), [result](../formal/lean/audit/S1/HostCredentialTyped.lean), [capacity](../formal/lean/audit/S1/HostCredentialRun.lean), [certified](../formal/lean/audit/S1/HostCredentialRun.lean), [consoleStep](../formal/lean/audit/S1/HostFlowConsole.lean), [childProgress](../formal/lean/audit/S1/HostLeafRun.lean), [timedValueStep](../formal/lean/audit/S1/HostNestedValue.lean), [Wrapper.nullaryCall](../formal/lean/audit/S1/HostNullaryEdge.lean), [nullaryStep](../formal/lean/audit/S1/HostNullaryStep.lean), [nullaryReturn](../formal/lean/audit/S1/HostNullaryReturn.lean), [work](../formal/lean/audit/S1/HostNestedWork.lean), [nestedChecks](../formal/lean/audit/S1/HostNestedChecks.lean), [checked](../formal/lean/audit/S1/HostFilesMainRows.lean), [certified](../formal/lean/audit/S1/HostFilesMainRun.lean), [runs](../formal/lean/audit/S1/HostFilesExpected.lean), [certified](../formal/lean/audit/S1/HostFilesCover.lean), [sourceCorrect](../formal/lean/audit/S1/HostFilesSource.lean), [packageCorrect](../formal/lean/audit/S1/HostFilesWhole.lean), [Row.runs](../formal/lean/audit/S1/HostFilesExamples.lean), [certified](../formal/lean/audit/S1/HostFilesRelease.lean), [mutableLoans](../formal/lean/audit/S1/HostMutableJoin.lean), [mutableAdmissible](../formal/lean/audit/S1/HostMutableJoin.lean), [mutableEnter](../formal/lean/audit/S1/HostMutableEnter.lean), [loanReturn](../formal/lean/audit/S1/HostLoanReturn.lean), [preserved](../formal/lean/audit/S1/HostLentLengths.lean), [close](../formal/lean/audit/S1/HostLentState.lean), [request](../formal/lean/audit/S1/HostLentAction.lean), [step](../formal/lean/audit/S1/HostLentAction.lean), [mutableChecks](../formal/lean/audit/S1/HostLentChecks.lean), [checked](../formal/lean/audit/S1/HostSignRows.lean), [result](../formal/lean/audit/S1/HostSignRun.lean), [certified](../formal/lean/audit/S1/HostSignRun.lean), [consoleStep](../formal/lean/audit/S1/HostNestedConsole.lean), [dispatch](../formal/lean/audit/S1/HostNestedDispatch.lean), [build](../formal/lean/audit/S1/HostNestedBody.lean), [invoke](../formal/lean/audit/S1/HostNestedBody.lean), [ordinary](../formal/lean/audit/S1/HostNestedApply.lean), [rootChecks](../formal/lean/audit/S1/HostNestedApply.lean), [loanEdge](../formal/lean/audit/S1/HostNestedLoan.lean), [borrowed](../formal/lean/audit/S1/HostNestedBorrow.lean), [independent](../formal/lean/audit/S1/HostSignWrapper.lean), [uniformWrapper](../formal/lean/audit/S1/HostSignWrapper.lean), [checked](../formal/lean/audit/S1/HostVectorRows.lean), [fromChild](../formal/lean/audit/S1/HostVectorRun.lean), [certified](../formal/lean/audit/S1/HostCryptoCover.lean), [checked](../formal/lean/audit/S1/HostCryptoExamples.lean), [checked](../formal/lean/audit/S1/HostCryptoSpecs.lean), [valid](../formal/lean/audit/S1/HostCryptoRun.lean), [certified](../formal/lean/audit/S1/HostCryptoRun.lean), [transfer](../formal/lean/audit/S1/HostSourceReserve.lean), [allGoals](../formal/lean/audit/S1/HostSourceReserve.lean), [reserveCorrect](../formal/lean/audit/S1/HostFilesReserve.lean), [reserveCorrect](../formal/lean/audit/S1/HostCryptoReserve.lean), [checkedLent](../formal/lean/audit/S1/HostNestedLent.lean), [lentStep](../formal/lean/audit/S1/HostNestedLentOps.lean), [lentHost](../formal/lean/audit/S1/HostNestedLentHost.lean), [timedPairStep](../formal/lean/audit/S1/HostNestedPair.lean), [lentReturn](../formal/lean/audit/S1/HostLentReturn.lean), [credentialLoans](../formal/lean/audit/S1/HostUpgradeJoin.lean), [step](../formal/lean/audit/S1/HostReaderStep.lean), [enter](../formal/lean/audit/S1/HostReaderEnter.lean), [checks](../formal/lean/audit/S1/HostReaderChecks.lean), [checked](../formal/lean/audit/S1/HostUpgradeRows.lean), [checked](../formal/lean/audit/S1/HostServeRows.lean), [runs](../formal/lean/audit/S1/HostTlsSize.lean), [upgrade](../formal/lean/audit/S1/HostTlsCalls.lean), [serve](../formal/lean/audit/S1/HostTlsCalls.lean), [checked](../formal/lean/audit/S1/HostTlsMainRows.lean), [checked](../formal/lean/audit/S1/HostTlsExamples.lean), [certified](../formal/lean/audit/S1/HostTlsCover.lean), [certified](../formal/lean/audit/S1/HostTlsRelease.lean), [upgradeCall](../formal/lean/audit/S1/HostTlsJoin.lean), [build](../formal/lean/audit/S1/HostSharedBody.lean), [invoke](../formal/lean/audit/S1/HostSharedInvoke.lean), [rootChecks](../formal/lean/audit/S1/HostSharedRoot.lean), [certified](../formal/lean/audit/S1/HostTlsWhole.lean), [reserveCorrect](../formal/lean/audit/S1/HostTlsReserve.lean), [sameStep](../formal/lean/audit/S1/HostCapacityControl.lean), [effect](../formal/lean/audit/S1/HostCapacityEffect.lean), [transport](../formal/lean/audit/S1/HostCapacityDrive.lean), [liftSafety](../formal/lean/audit/S1/HostCapacityEntry.lean), [certified](../formal/lean/audit/S1/HostGateCover.lean), [both](../formal/lean/audit/S1/HostGateRun.lean), [checked](../formal/lean/audit/S1/HostGateExamples.lean), [checked](../formal/lean/audit/S1/HostGateHelpers.lean), [verified](../formal/lean/audit/S1/HostGateRows.lean), [reserve](../formal/lean/audit/S1/HostGateReserve.lean), [certified](../formal/lean/audit/S1/HostGateWhole.lean), [replayValid](../formal/lean/audit/S1/EchoStatsRows.lean), [checked](../formal/lean/audit/S1/EchoStatsRows.lean), [valid](../formal/lean/audit/S1/HostEchoServeProof.lean), [verified](../formal/lean/audit/S1/HostEchoServeRows.lean), [verified](../formal/lean/audit/S1/HostEchoMainRows.lean), [visitsChecked](../formal/lean/audit/S1/HostEchoMain.lean), [verified](../formal/lean/audit/S1/EchoSpecs.lean), [Bundle.contracts](../formal/lean/audit/S1/EchoDeclarations.lean), [checked](../formal/lean/audit/S1/EchoProgram.lean), [table](../formal/lean/audit/S1/EchoProgramTable.lean), [settle](../formal/lean/audit/S1/EchoProgramBodies.lean), [bodies](../formal/lean/audit/S1/EchoProgramWork.lean), [certified](../formal/lean/audit/S1/EchoProgramRelease.lean), [lifted](../formal/lean/audit/S1/EchoStatsTrace.lean), [update](../formal/lean/audit/S1/EchoStatsUpdate.lean), [create](../formal/lean/audit/S1/EchoStatsCreate.lean), [checked](../formal/lean/audit/S1/EchoStatsRun.lean), [Ready.shift](../formal/lean/audit/S1/EchoBuffer.lean), [drain](../formal/lean/audit/S1/EchoDrain.lean), [Drain.safe](../formal/lean/audit/S1/EchoDrainSafe.lean), [ready](../formal/lean/audit/S1/HostEchoSendInput.lean), [total](../formal/lean/audit/S1/HostEchoSendTyped.lean), [window](../formal/lean/audit/S1/EchoReceive.lean), [drainReady](../formal/lean/audit/S1/EchoWorkerSend.lean), [verified](../formal/lean/audit/S1/EchoWorkerCode.lean), [Batch.account](../formal/lean/audit/S1/EchoWorkerRound.lean), [Network.accounted](../formal/lean/audit/S1/EchoNetwork.lean), [checked](../formal/lean/audit/S1/EchoWorkerNetwork.lean), [effect](../formal/lean/audit/S1/HostLocalReplayStep.lean), [simulate](../formal/lean/audit/S1/HostLocalReplay.lean), [satisfies](../formal/lean/audit/S1/HostLocalReplayEntry.lean), [atFrames](../formal/lean/audit/S1/EchoStatsTestRun.lean), [total](../formal/lean/audit/S1/EchoStatsTestRun.lean), [slotsPreserved](../formal/lean/audit/S1/HostReturnSlots.lean), [returned](../formal/lean/audit/S1/HostReturnSlots.lean), [restored](../formal/lean/audit/S1/EchoWorkerRestore.lean), [Context.countAt](../formal/lean/audit/S1/EchoInnerCall.lean), [Context.nextAt](../formal/lean/audit/S1/EchoInnerResult.lean), [preservePath](../formal/lean/audit/S1/EchoInnerSlots.lean), [Steps.preserves](../formal/lean/audit/S1/EchoInnerPaths.lean), [Site.ticket](../formal/lean/audit/S1/EchoTurnReady.lean)

**Source:** [bind](../formal/lean/audit/S1/files_released.py), [check](../formal/lean/audit/S1/echo_stats.py), [recognize](../formal/lean/audit/S1/StatsRefinement.lean), [account](../formal/lean/audit/S1/windows_claims.py), [goals](../formal/lean/audit/S1/StatsConstructor.lean), [verifyAt](../formal/lean/audit/S1/StatsConstructorPackage.lean), [generate](../formal/lean/audit/S1/StatsConsumerGoal.lean), [verifyAt](../formal/lean/audit/S1/StatsConsumerPackage.lean), [compare](../formal/lean/audit/S1/stats_consumer.py), [generate](../formal/lean/audit/S1/StatsCounterGenerate.lean), [declared](../formal/lean/audit/S1/StatsCounterSpec.lean), [verify](../formal/lean/audit/S1/EchoRecordTable.lean), [replay](../formal/lean/audit/S1/echo_record.py), [check](../formal/lean/audit/S1/GateBundle.lean), [compare](../formal/lean/audit/S1/gate_bundle.py), [generate](../formal/lean/audit/S1/HostConditions.lean), [conditions](../formal/lean/audit/S1/HostConditionFunction.lean), [whole](../formal/lean/audit/S1/HostConditionPackage.lean), [replay](../formal/lean/audit/S1/host_conditions.py), [settled](../formal/lean/audit/S1/HostFinite.lean), [verifyFiles](../formal/lean/audit/S1/HostFiniteFiles.lean), [absent](../formal/lean/audit/S1/HostHeapBridge.lean), [replay](../formal/lean/audit/S1/host_finite.py), [declarations](../formal/lean/audit/S1/HostHeapDeclarations.lean), [ready](../formal/lean/audit/S1/HostHeapLifting.lean), [covers](../formal/lean/audit/S1/HostHeapContracts.lean), [promises](../formal/lean/audit/S1/HostHeapContracts.lean), [scan](../formal/lean/audit/S1/HostDepthScan.lean), [quiet](../formal/lean/audit/S1/HostDepthCall.lean), [verify](../formal/lean/audit/S1/HostDepthGate.lean), [replay](../formal/lean/audit/S1/gate_depth.py), [windowTerms](../formal/lean/audit/S1/HostQuestionWindow.lean), [originalFrame](../formal/lean/audit/S1/HostQuestionWindow.lean), [windowReply](../formal/lean/audit/S1/HostQuestions.lean), [goals](../formal/lean/audit/S1/HostQuestions.lean), [main](../formal/lean/audit/S1/HostQuestionProbe.lean), [host_sources](../formal/lean/audit/S1/real_goals.py), [checkRange](../formal/lean/audit/S1/HostQuestionRange.lean), [checkedLoan](../formal/lean/audit/S1/HostQuestionRange.lean), [pass](../formal/lean/audit/S1/HostQuestionRange.lean), [replyUsing](../formal/lean/audit/S1/DataGoalGen.lean), [tuple](../formal/lean/audit/S1/HostQuestionFixed.lean), [projection](../formal/lean/audit/S1/HostQuestionFixed.lean), [terms](../formal/lean/audit/S1/HostQuestionFixed.lean), [expand](../formal/lean/audit/S1/HostQuestionFixed.lean), [write](../formal/lean/audit/S1/PairQuestions.lean), [update](../formal/lean/audit/S1/PairQuestions.lean), [goals](../formal/lean/audit/S1/PairQuestions.lean), [main](../formal/lean/audit/S1/PairQuestionProbe.lean), [withLock](../formal/lean/audit/S1/ThreadQuestions.lean), [spawn](../formal/lean/audit/S1/ThreadQuestions.lean), [projected](../formal/lean/audit/S1/HostQuestions.lean), [main](../formal/lean/audit/S1/ThreadQuestionProbe.lean), [check](../formal/lean/audit/S1/windows_values.py), [literal_proof](../formal/lean/audit/S1/windows_values.py), [clause](../formal/lean/audit/S1/HostQuestionStatus.lean), [scalarClause](../formal/lean/audit/S1/HostQuestions.lean), [main](../formal/lean/audit/S1/HostQuestionRangeProbe.lean), [main](../formal/lean/audit/S1/ThreadConstructorProbe.lean), [check](../formal/lean/audit/S1/EchoModel.lean), [verify](../formal/lean/audit/S1/EchoModel.lean), [main](../formal/lean/audit/S1/EchoModelProbe.lean), [check](../formal/lean/audit/S1/echo_model.py), [Agrees](../formal/lean/audit/S1/DataCallExtend.lean), [enabled](../formal/lean/audit/S1/EchoParseRun.lean), [verify](../formal/lean/audit/S1/EchoParseBytes.lean), [main](../formal/lean/audit/S1/EchoParseProbe.lean), [ScalarResult](../formal/lean/audit/S1/HostScalarStep.lean), [main](../formal/lean/audit/S1/HostScalarProbe.lean), [row](../formal/lean/audit/S1/EchoRowBridge.lean), [verify](../formal/lean/audit/S1/EchoRowBridge.lean), [main](../formal/lean/audit/S1/EchoRowSyntax.lean), [main](../formal/lean/audit/S1/EchoRowProbe.lean), [check](../formal/lean/audit/S1/echo_rows.py), [BufferResult](../formal/lean/audit/S1/HostBufferStep.lean), [Agrees](../formal/lean/audit/S1/HostFixedAgreement.lean), [SymbolicResult](../formal/lean/audit/S1/HostSymbolicWP.lean), [main](../formal/lean/audit/S1/HostBufferProbe.lean), [main](../formal/lean/audit/S1/HostFixedModelProbe.lean), [check](../formal/lean/audit/S1/DataSubsetCheck.lean), [AllGoals](../formal/lean/audit/S1/DataSubsetProof.lean), [Correct](../formal/lean/audit/S1/DataSubsetProof.lean), [Certified](../formal/lean/audit/S1/DataSubsetCert.lean), [verify](../formal/lean/audit/S1/DataSubsetCert.lean), [accepts](../formal/lean/audit/S1/DataSubsetScalar.lean), [main](../formal/lean/audit/S1/DataSubsetProbe.lean), [staticBlock](../formal/lean/audit/S1/HostStaticWP.lean), [Duties](../formal/lean/audit/S1/HostFlowDuties.lean), [Obligations](../formal/lean/audit/S1/HostFlowContracts.lean), [recognize](../formal/lean/audit/S1/HostFlowWrapper.lean), [promise](../formal/lean/audit/S1/HostFlowPrefix.lean), [main](../formal/lean/audit/S1/HostWrapperProbe.lean), [questions](../formal/lean/audit/S1/HostFlowGoals.lean), [AllGoals](../formal/lean/audit/S1/HostFlowGoals.lean), [Correct](../formal/lean/audit/S1/HostFlowGoals.lean), [Layout](../formal/lean/audit/S1/HostWindowRows.lean), [verifyBytes](../formal/lean/audit/S1/HostWindowRows.lean), [main](../formal/lean/audit/S1/HostWindowProbe.lean), [selected](../formal/lean/audit/S1/EchoSelectedRows.lean), [inferred](../formal/lean/audit/S1/EchoPortAssertions.lean), [main](../formal/lean/audit/S1/EchoPortAssertionsProbe.lean), [main](../formal/lean/audit/S1/EchoShiftProbe.lean), [main](../formal/lean/audit/S1/EchoFrameProbe.lean), [candidates](../formal/lean/audit/S1/EchoPair.lean), [verify](../formal/lean/audit/S1/EchoSelection.lean), [main](../formal/lean/audit/S1/EchoSelectionProbe.lean), [Suffix](../formal/lean/audit/S1/HostFlowGoals.lean), [chain](../formal/lean/audit/S1/HostFlowTiming.lean), [questions](../formal/lean/audit/S1/HostFlowSequence.lean), [Correct](../formal/lean/audit/S1/HostFlowSequence.lean), [verifyBytes](../formal/lean/audit/S1/HostFlowSequence.lean), [main](../formal/lean/audit/S1/HostSequenceProbe.lean), [verified](../formal/lean/audit/S1/EchoShiftTyped.lean), [main](../formal/lean/audit/S1/EchoShiftTypedProbe.lean), [check](../formal/lean/audit/S1/EchoFrameInput.lean), [contract](../formal/lean/audit/S1/EchoFramePost.lean), [expected](../formal/lean/audit/S1/EchoFrameTyped.lean), [main](../formal/lean/audit/S1/EchoFrameTypedProbe.lean), [signature](../formal/lean/audit/S1/EchoTestEntries.lean), [main](../formal/lean/audit/S1/EchoTestEntriesProbe.lean), [verify](../formal/lean/audit/S1/EchoTyped.lean), [main](../formal/lean/audit/S1/EchoTypedProbe.lean), [returned](../formal/lean/audit/S1/HostFlowGoals.lean), [pos](../formal/lean/audit/S1/HostFlowPositions.lean), [plain](../formal/lean/audit/S1/HostFlowOrdinary.lean), [accepts](../formal/lean/audit/S1/HostLocalRules.lean), [main](../formal/lean/audit/S1/HostLocalProbe.lean), [localOp](../formal/lean/audit/S1/HostFlowOrdinary.lean), [ticks](../formal/lean/audit/S1/HostFlowTiming.lean), [verifyLayouts](../formal/lean/audit/S1/HostFlowSequence.lean), [main](../formal/lean/audit/S1/HostArmProbe.lean), [Pending](../formal/lean/audit/S1/HostPending.lean), [Resumes](../formal/lean/audit/S1/HostFlowResume.lean), [paths](../formal/lean/audit/S1/HostFlowTiming.lean), [main](../formal/lean/audit/S1/HostJoinProbe.lean), [casePaths](../formal/lean/audit/S1/HostFlowTiming.lean), [main](../formal/lean/audit/S1/HostSwitchProbe.lean), [verifyBytes](../formal/lean/audit/S1/HostGuardRows.lean), [main](../formal/lean/audit/S1/HostGuardProbe.lean), [Transfer](../formal/lean/audit/S1/HostFlowSequence.lean), [borrow](../formal/lean/audit/S1/HostBorrow.lean), [Child](../formal/lean/audit/S1/HostLeafRun.lean), [main](../formal/lean/audit/S1/HostLoanProbe.lean), [verifyBytes](../formal/lean/audit/S1/HostPortRows.lean), [entriesBytes](../formal/lean/audit/S1/HostPortEntries.lean), [Bound](../formal/lean/audit/S1/HostLeafBound.lean), [TimedChild](../formal/lean/audit/S1/HostTimedChild.lean), [Total](../formal/lean/audit/S1/HostPortTotal.lean), [main](../formal/lean/audit/S1/HostPortProbe.lean), [main](../formal/lean/audit/S1/HostPortEntryProbe.lean), [duration](../formal/lean/audit/S1/HostLoopTiming.lean), [Active](../formal/lean/audit/S1/HostLoopLive.lean), [questions](../formal/lean/audit/S1/HostLoopContracts.lean), [groups](../formal/lean/audit/S1/HostSendTerms.lean), [verifyBytes](../formal/lean/audit/S1/HostSendRows.lean), [loopBytes](../formal/lean/audit/S1/HostSendLoop.lean), [main](../formal/lean/audit/S1/HostSendProbe.lean), [main](../formal/lean/audit/S1/HostLoopRankProbe.lean), [Edge](../formal/lean/audit/S1/HostTimedEdges.lean), [valueLine](../formal/lean/audit/S1/HostValueTiming.lean), [verifyBytes](../formal/lean/audit/S1/HostFilesRows.lean), [main](../formal/lean/audit/S1/HostFilesProbe.lean), [main](../formal/lean/audit/S1/HostFilesInvoke.lean), [declared](../formal/lean/audit/S1/HostCredentialTyped.lean), [verifyBytes](../formal/lean/audit/S1/HostCredentialRun.lean), [main](../formal/lean/audit/S1/HostTlsProbe.lean), [main](../formal/lean/audit/S1/HostCredentialInvoke.lean), [Running](../formal/lean/audit/S1/HostNestedPlan.lean), [Uniform](../formal/lean/audit/S1/HostFilesCover.lean), [verify](../formal/lean/audit/S1/HostFilesRelease.lean), [main](../formal/lean/audit/S1/HostFilesMainProbe.lean), [main](../formal/lean/audit/S1/HostFilesMainInvoke.lean), [main](../formal/lean/audit/S1/HostFilesCoverProbe.lean), [main](../formal/lean/audit/S1/HostFilesExpectedProbe.lean), [main](../formal/lean/audit/S1/HostFilesExamplesProbe.lean), [byMutable](../formal/lean/audit/S1/HostMutableJoin.lean), [Open](../formal/lean/audit/S1/HostLentState.lean), [program](../formal/lean/audit/S1/HostSignRun.lean), [main](../formal/lean/audit/S1/HostSignProbe.lean), [main](../formal/lean/audit/S1/HostSignInvoke.lean), [Callee](../formal/lean/audit/S1/HostNestedBody.lean), [verifyBytes](../formal/lean/audit/S1/HostCryptoRun.lean), [main](../formal/lean/audit/S1/HostVectorProbe.lean), [main](../formal/lean/audit/S1/HostVectorInvoke.lean), [main](../formal/lean/audit/S1/HostCryptoExamplesProbe.lean), [main](../formal/lean/audit/S1/HostCryptoCoverProbe.lean), [main](../formal/lean/audit/S1/HostCryptoSpecsProbe.lean), [Uniform](../formal/lean/audit/S1/HostSourceReserve.lean), [Stage](../formal/lean/audit/S1/HostReaderStage.lean), [release](../formal/lean/audit/S1/HostTlsRelease.lean), [plan](../formal/lean/audit/S1/HostSharedPlan.lean), [verify](../formal/lean/audit/S1/HostTlsWhole.lean), [main](../formal/lean/audit/S1/HostUpgradeProbe.lean), [main](../formal/lean/audit/S1/HostServeProbe.lean), [main](../formal/lean/audit/S1/HostUpgradeJoinProbe.lean), [main](../formal/lean/audit/S1/HostTlsMainProbe.lean), [main](../formal/lean/audit/S1/HostTlsExamplesProbe.lean), [main](../formal/lean/audit/S1/HostTlsSizeProbe.lean), [main](../formal/lean/audit/S1/HostUpgradeInvoke.lean), [main](../formal/lean/audit/S1/HostServeInvoke.lean), [main](../formal/lean/audit/S1/HostTlsMainInvoke.lean), [Same](../formal/lean/audit/S1/HostCapacityEffect.lean), [verify](../formal/lean/audit/S1/HostGateWhole.lean), [main](../formal/lean/audit/S1/HostGateCapacityProbe.lean), [main](../formal/lean/audit/S1/HostGateExamplesProbe.lean), [main](../formal/lean/audit/S1/HostGateHelpersProbe.lean), [verifyBytes](../formal/lean/audit/S1/EchoStatsRows.lean), [main](../formal/lean/audit/S1/EchoStatsProbe.lean), [accepts](../formal/lean/audit/S1/HostEchoServeTerms.lean), [main](../formal/lean/audit/S1/HostEchoServeProbe.lean), [main](../formal/lean/audit/S1/HostEchoMainProbe.lean), [value](../formal/lean/audit/S1/EchoExampleValues.lean), [decideTerm](../formal/lean/audit/S1/EchoExampleBounds.lean), [accepts](../formal/lean/audit/S1/EchoExamplePort.lean), [main](../formal/lean/audit/S1/EchoDeclarationsProbe.lean), [release](../formal/lean/audit/S1/EchoProgramRelease.lean), [main](../formal/lean/audit/S1/EchoProgramProbe.lean), [verifyBytes](../formal/lean/audit/S1/EchoStatsRun.lean), [main](../formal/lean/audit/S1/EchoStatsRunProbe.lean), [verify](../formal/lean/audit/S1/HostEchoSendTyped.lean), [main](../formal/lean/audit/S1/HostEchoSendTypedProbe.lean), [verify](../formal/lean/audit/S1/EchoWorkerNetwork.lean), [main](../formal/lean/audit/S1/EchoWorkerNetworkProbe.lean), [verifyBytes](../formal/lean/audit/S1/EchoStatsTestRun.lean), [main](../formal/lean/audit/S1/EchoStatsTestProbe.lean), [main](../formal/lean/audit/S1/EchoInnerProbe.lean), [main](../formal/lean/audit/S1/EchoTurnProbe.lean)

**Depends on:** S1-01, S1-03, S1-04, S1-08, S1-09, S1-10, S1-11

**Remaining:** S1-09 covers the Lean generator for a fragment with value and reference arguments, slices and direct recursion. S1-12 adds finite tables, calls with checked instantiations of lemma conclusions and two Windows reader packages. A theorem for all rules v2 Core is still missing, including heap operations, tasks, other intrinsics, refinements, general ghost code and recursive specifications. S1-10 still requires conditions at individual calls. Transcript comparisons do not prove that Ukehi agrees with the Lean generator on arbitrary inputs.

**Evidence:** Direct proofs cover all 419 Windows rules v2 questions, including all 199 absent from the ordinary comparison. A separate rule connects three ordered counter constructor questions to the returned value and checked contract. A combined proof table accepts ordinary and constructor rows in the same package. A consumer row passes an exact constructor result through a field read or outward coercion to the ordinary generator. The exclusive update rule covers all four fields of the input tuple, the actual refinement and all four decoded guarantees. Three Echo bodies form a checked set closed under direct calls. The original test executes all four updates. Gate binds the entry and draw results to the same decoded Core as the ordinary proofs of its test, predicate and both contract examples. The scalar rule also proves the Files byte predicate. Mixed host conditions characterize safety and bounded return on all admitted streams, with a single invariant for unbounded fuel. The package rule takes legal inputs and contract meanings as parameters. The finite package theorem lifts to mixed host execution with bodyless host declarations. Excluding BoxTryNew and VecTryReserve also preserves the allocator cursor and stock. Both versions cover Octet and the separate Escape reader. For the forward result, both allocator declarations may be present without bodies. Accepted host executions have exactly the same outcome and unchanged allocator history. For the mixed host and allocator interpreter, the original decoded contract predicates and one fuel value per budget suffice for all fuel settings. The package proof still requires the conditions for all legal inputs and budgets. The canonical Gate bundle with a checked call bound implies mixed AllGoals and Correct at every initial allocation cursor and positive depth, with arbitrary console input and host outcomes. Optional host generation preserves every ordinary list and matches 59 of 74 Windows bodies and 685 of 847 questions. With the actual host facts and argument correspondence it derives the four written-window hypotheses. The status clause and caller simulation remain separate. The optional range rule matches six additional Windows bodies and 105 more questions, reaching 65 of 74 bodies and 790 of 847 questions. Valid bounds questions imply the ordered endpoints and length bound. Accepted loan facts imply the exact slice bytes and length. The fixed-size generator matches all 43 Crypto questions and 803 of 847 Windows questions from 67 of 74 bodies. The six hypotheses follow given admitted replies, matching terms and the stated interpretation of the host observation. The counter pass derives 23 additional matching questions across four Echo bodies, reaching 71 of 74 Windows bodies and 826 of 847 questions. Given matching values, the postconditions coincide with the decoded counter promises and the assertions with the specification reader. The optional task projection matches the last 21 questions in three Echo bodies. This completes generation for 74 of 74 bodies and 847 of 847 questions in the Windows archives. The incoming lock question establishes the recognized counter invariant given the represented lock value. Runtime ownership and general simulation remain open. The value audit adds 159 Echo statements and six Gate statements, including all examples, the decimal recurrence, line framing and the overlapping shift. The status check now covers the first window clause and calls without write windows. Nonmoving range checks on live byte arrays establish the actual shared argument and length under the incoming state and validity premises. The projected constructor facts on actual results are equivalent to refinement and declared contract validity. For a canonical Core passing the Echo definition check, every following meaning agrees with both reviewed specification functions on every byte list and all integer indices for decimal. The concrete check uses the evaluator. The parser proof transfers successful executions back to the original program. Given validity of its own obligations, the decoded parser terminates with sufficient resources and returns the specified optional port for every byte slice shorter than 2^64. Every admitted reply at a prepared scalar host statement preserves the generated model and the old valuation. The continuation rule applies to arbitrary saved callers. The generated Echo parser proof table now discharges all 40 semantic validity premises. For bytes passing the table and parser check, this yields the contract and termination with sufficient resources under every following meaning. The concrete decision uses the evaluator. The continuation equivalence covers all generated and prepared host calls with related stores. Fixed outputs use a joint model of the original equations and the chosen observations. An independently checked selection preserves contracts, generated rows and successful executions in the original Core. The scalar checker discharges 16 obligations for four functions across Gate, Files and TLS. Static preparation and generated host statements compose in the driver across a host-only prefix with arbitrary saved callers. The selection proof derives the execution judgment from local contract checks, with a separate package coverage premise. The one-call wrapper rule establishes the decoded sign_prefix clauses for every sufficiently large budget. Validity of the ordered questions implies contract satisfaction for checked host-call wrappers returning a copied status. The byte checker proves all eight Crypto sign_prefix questions for every meaning. The joint Echo checker discharges 115 questions for six bodies, including the parser and three callers in the same program. Together with the scalar checker it covers all 131 questions in the ten rules v2 bodies selected by the ordinary subset checker. The sequence theorem extends the host implication to any positive number of marked direct calls followed by a copy of the final status. Safety permits limits and the totality bound is linear in body length. One byte check proves the exact port and frame results, preservation of frame input, the shift length and retained bytes, and the three nullary caller results for all streams with sufficient resources. The sequence rule includes ordinary local operations, ghost assertions, bounds and variant checks, and checked return operands with the final exclusive parameters. The host theorem handles terminal conditions with two returning arms and byte range checks on whole locals. It gives lower and upper execution tick bounds. A normal branch exit retains the proof for the parent block. Nested empty blocks pop without spending statement ticks. The outermost block must return. The selected switch arm carries its pattern and bindings into the symbolic join. Both Echo configuration callers passed all seven generated row checks. A host caller can lend one checked shared range to an ordinary callee. A successful return restores the caller under the callee postcondition. One byte check covers 47 obligations in Echo 8, 9 and 17. Each reader terminates for all admitted replies at depth two given sufficient steps and fuel. The bound is existential. The ranked host rule establishes the 23 send_all obligations, both returns and total execution for the admitted inputs and replies. Its conservative bound exceeds 64-bit counters. The Windows Files entry returns a U8 for all admitted replies at depth two with 96 steps and 964 fuel. Its helper comparison uses the actual byte read by the caller. The Windows TLS credential reader preserves the caller's output capacity and returns -22 or a count within that capacity at depth two with 65 steps and 654 fuel. All three Windows Files bodies and both declaration examples are covered by one decoded Core certificate. All 16 questions hold and every admissible entry satisfies its source promises with uniform budgets. Both mutable sign_prefix calls in Windows Crypto sign preserve the actual lent slice lengths and deliver their outputs before execution resumes. The result is 0 or 3 for every admitted reply. One checked Windows Crypto program binds 26 body questions, 14 example questions and three specification refinements to its four bodies. Both Files and Crypto satisfy the allocator package goals and source contracts at every initial cursor under the host model. The TLS program proof covers 99 ordered function questions and 20 example questions. All five bodies satisfy their source promises in the host and allocation models. The entry bound includes both four-frame paths and the shared input range. All four Windows Gate bodies satisfy their contracts in the host and allocation models. The proof transports retry safety to every positive stack depth and preserves the two divergence permissions. The independent Echo counter proof validates 23 generated questions. One interpretation satisfies the 189 function, four specification and 40 example obligations of the reviewed Windows Echo program. Its 16 bodies include an empty worker closure. Projected launches enter the checked service. The Windows Echo constructor and update satisfy the direct host entry condition at depth one with step and fuel bounds of three and 24 respectively. The update connects the four final generated claims to the returned store. The Windows Echo network projection executes the three callees with the actual returned host world and remaining replies. Across at most one million rounds the counts acknowledge a prefix of the visible bytes and each continuing round preserves its unprocessed suffix. The Echo record test executes four nested updates and the constructor with all eight claims checked on their actual caller stores. Successful mixed host runs preserve caller loan metadata and return typed live mutable values. Echo restores the sender progress record with the same count as the callee result. Local worker paths preserve host destinations and ticket types. The range check adds tickets only for declared index locals.

**Negative controls:** The release checks refused 292 changes. Echo execution covered nine counter inputs and four caller updates. The constructor audit found two false cases and three unsupported changes. The mixed table refused 14 changes. Three consumer runs, 17 changed fixtures and five changed Echo inputs. One prefix and no complete consumer among 287 original bodies. The Echo update audit rejected ten changed functions, nine altered tables and four execution or byte controls. The combined replay checked 34 declarations, two false goals, ten bundle refusals and five comparison regressions. The scalar scan visited 74 Windows and 213 pinned archive bodies. The 85-declaration replay applies both policies to Gate and Crypto. It rejects uniform Gate termination, malformed reached calls and zero entry depth. The mixed verifier checked Transfer's 20 receipts and eight example questions. It rejected ten Transfer changes and 66 declaration mutations across 15 Windows inputs. The expanded replay checked 107 declarations and 20 Gate and Crypto runs with or without the two extra declarations. The combined check audited 115 declarations with Octet and Escape kernel instances. The Gate depth replay audited 145 declarations and rejected 15 controls including nested calls, recursion and reads. The host comparison checked 803 declarations, four supported window forms, 15 negative controls, 15 declaration edits, two missing effects and three print edits. Both passes matched 3,788 pinned questions across 213 bodies. The 825-declaration audit includes range bounds and byte loans. Two settings readers refused 22 edits. Both generator modes matched all 3,788 pinned questions. The audit checked 863 declarations and six fixed-size layouts. All three released operations refused 30 changed clauses and 18 changed projection declarations in total. The audit checked 879 declarations, 13 changed bodies and three uses of an incomplete contract. All prior IDs and 3,788 pinned questions are preserved. The 909-declaration audit and task probe cover missing effects, six changes of signature and four transfer edits. Both comparisons preserve all 3,788 pinned questions. The combined release audit passed 469 rejection checks. A generated match cannot replace a missing direct proof. The 1,232-declaration audit compared all 36 host statuses. Probes exercised 18 range sites, 52 loans, 364 range refusals and four failed changes at two isolated constructor sites. All ten changed Echo equations retained a countdown interpretation and failed the exact definition check. The parser probe matched 40 obligations and 268 inputs per program. Ten controls included a different length limit with the same number of rows. Synthetic typed stores exercised all 36 scalar sites with six count arguments and four ranged calls. The probe rejected 332 mutations. The parser audit rejects seven table edits and a changed length guard with 40 goals that rejects the port 1. The remaining 21 sites exercised two buffer responses each on synthetic stores. The probes rejected 414 buffer changes and 70 references beyond the original specification table. The selected Windows functions cover 52 of 74 bodies conditional on validity. All 22 single add-backs, 80 row changes and nine certificate controls failed. Two copies of each decoded host call produced the expected static and symbolic successor for all five Windows services. The wrapper probe refuses 13 changes to the wrapper or callee and nine to declarations or clauses. The wrapper audit refused 42 changes to canonicality, premises, conclusions, layouts and the four source clauses. Five Echo probes refused 200 changes and exercised 681 frame cases, 56 shifts, 21 port inputs and three callers. The sequence probe checked the original Crypto wrapper, 12 returns and 48 budget limits in four longer programs and 29 rejections. Typed Echo probes refused 103 more changes and invalid inputs and exercised a two-line buffer with an unfinished tail. The mixed probe checked four questions, eight returns, 32 budget limits and seven refusals. Two returning paths used four and seven ticks. The branch probe checked 18 returns, 18 limits and four rejected range or layout changes. The nested join probe checked 18 returns, 18 limits, two false ranges, a stale result and a missing return. The option switch checked 18 returns and 18 limits with four refusals. The seven Echo rows refused 54 changes to claims, hypotheses and layouts. Two Echo readers used 36 simulated reply cases. All 72 returns, 94 limits and six reply refusals matched. Rejected three same-count edits, two changed calls, invalid bytes, six signature edits and two type mismatches. The sender refused 23 false claims, 281 omitted premises, 38 missing binders and ten edits to the program, rank or certificate. The file caller and helper refused 37 row and program changes. The probe checked 262 exact returns, 524 short budgets, 256 depth limits and 2,090 invalid replies. The credential audit checked 18 exact returns, 36 short budgets, 18 depth limits and 54 invalid replies. It rejected nine premise, claim or program edits, six changed declarations and trailing data. The Files audit exercised every input byte, 19 simulated entry paths, 116 replies, 68 projected console events, 24 table changes, 12 call changes and 12 declaration examples with altered inputs, outcomes or order. Six sign paths exercised 12 loan returns, two console events, 12 short budgets and six depth limits. The audit rejected 21 false claims, 47 premise deletions, four program edits, trailing data, 24 invalid replies and 24 changed lengths. Eight vector and entry executions checked all four statuses and 22 replies. The tests refused 41 table edits, 21 contract edits, 39 specification changes, 44 invalid replies, a changed entry with no questions and two invalid allocator declarations in each program. The upgrade, serve and main trials checked 23 returns, 165 replies, 54 console events, 46 short budgets and 36 depth limits. They rejected 330 invalid replies. The matching row checks rejected 85 false conclusions and 376 premise deletions. Gate ran the full byte range and 24 returns after retries. The capacity controls include 24 waiting limits and 12 depth limits. The Echo counter probe refused 20 false claims, 20 dropped binders, 196 missing premises and 19 edits. The joint Echo replay refused 16 omitted and 16 extra bodies. Controls include 116 worker premise deletions, 20 false worker claims, a stale listener counter, changed relay arguments, 44 false declaration claims, six missing guards and 14 reversed example signs. One constructor and 256 counter updates returned. The probe checked 514 budget limits and rejected four edits and two invalid inputs. Seven sender executions, two complete frames, an incomplete suffix and a short write. The probes refused eight sender declaration changes, three invalid arguments, 18 loop edits and three layout edits. Checked 11 resumed frames, two complete executions, five limits, six source edits and five trace changes. Checked the original sender signature, progress type and writable slots. Rejected both type and ghost flag edits to each of two range destinations.

**Reproduce:** [real_goals.md](../formal/lean/audit/S1/real_goals.md), [stats_consumer.md](../formal/lean/audit/S1/stats_consumer.md)

### S1-09 Valid obligations make programs correct, also with calls that pass values and references

**Status:** proved

**Proof:** [safe](../formal/lean/audit/S1/DataGoalSound.lean), [faultless](../formal/lean/audit/S1/DataGoalSound.lean), [fromBytes](../formal/lean/audit/S1/DataGoalSound.lean), [total](../formal/lean/audit/S1/DataGoalSound.lean), [safeAlone](../formal/lean/audit/S1/DataGoalAlone.lean), [fromBytesCalls](../formal/lean/audit/S1/DataGoalAlone.lean), [totalCalls](../formal/lean/audit/S1/DataGoalAlone.lean), [safeCalls](../formal/lean/audit/S1/DataGoalStack.lean), [fromBytesStack](../formal/lean/audit/S1/DataGoalStack.lean), [totalStack](../formal/lean/audit/S1/DataGoalReturn.lean), [totalBytesStack](../formal/lean/audit/S1/DataGoalReturn.lean), [meaningFollows](../formal/lean/audit/S1/DataGoalMeaning.lean), [meaningUnique](../formal/lean/audit/S1/DataGoalMeaning.lean), [follows](../formal/lean/audit/S1/DataCountdown.lean), [unique](../formal/lean/audit/S1/DataCountdown.lean), [body](../formal/lean/audit/S1/DataCountdown.lean)

**Source:** [goals](../formal/lean/audit/S1/DataGoalGen.lean), [symex.rs](../crates/ukehi/src/symex.rs), [recognized](../formal/lean/audit/S1/DataCountdown.lean), [admitted](../formal/lean/audit/S1/DataCountdown.lean), [main](../formal/lean/audit/S1/DecimalProbe.lean)

**Depends on:** S1-02, S1-03

**Remaining:** Calls with ghost arguments or with aliases of exclusive reference arguments, other intrinsics, unrestricted slice and Vec operations, refined or recursive types, and general reasoning about lemmas and ghost statements. Existence of meanings for arbitrary recursive definitions, including the complete linked libraries, remains open. The validator checks contract expression types. General agreement with Ukehi and exclusion of longer cycles by the validator remain unproved. See S1-12 for the measured comparisons.

**Evidence:** For every function that the Lean checker accepts and for which the Lean generator has an answer, in every program that the Lean decoder reads: scalars, structs, arrays, slices as reference parameters, Option, enums and boxes with all control statements, checks and assertions, and contracts with quantifiers, match and specification functions. Specification functions may have any meaning. One that follows their definitions exists, and is unique, if their bodies stay inside the fragment and none of them calls itself, directly or through others. For all admissible arguments that meet the preconditions, with slices no longer than the limit that the obligations assume, and every budget: if the obligations are valid, the run from package bytes returns a value that satisfies the postconditions, or stops with `limit`. That means that the stack depth, the steps or the fuel of the Lean evaluator ran out. A function that may not diverge returns when these are large enough, if its termination obligations are valid too. A function without calls, references and slices may stand in any program of S1-10. If the obligations of all functions with a body are valid, the same holds for functions that call each other with values, shared and exclusive references, and for termination calls must form no cycle except direct recursion. The generator is a Lean definition. In a test it gave the same 28,491 obligations as Ukehi for 4,976 executable functions. Guarded countdown tables in dependency order have a following meaning and all following meanings agree at every declared function on arbitrary arguments. Echo brings the observed Windows total to 15 of 15 tables.

**Negative controls:** 85 changed definitions and statements, 38 changed versions of Ukehi and an archive from other Ukehi sources. The countdown probe rejects fourteen edits and admits a changed arithmetic expression and an acyclic table.

**Reproduce:** [data_goal.md](../formal/lean/audit/S1/data_goal.md), [real_goals.md](../formal/lean/audit/S1/real_goals.md)

```sh
python3.12 -B formal/lean/audit/S1/data_goal.py --archive target/services-02/data-goal-20261223
```

### S1-11 Accepted certificates make obligations valid

**Status:** proved

**Proof:** [certified](../formal/lean/audit/S1/DataCertRun.lean), [certifiedRun](../formal/lean/audit/S1/DataCertRun.lean), [certifiedTotal](../formal/lean/audit/S1/DataCertRun.lean), [certificatesTotal](../formal/lean/audit/S1/DataCertRun.lean), [certificatesCalls](../formal/lean/audit/S1/DataCertAlone.lean), [certificatesCallsTotal](../formal/lean/audit/S1/DataCertAlone.lean), [certificatesStack](../formal/lean/audit/S1/DataCertAlone.lean), [certificatesStackTotal](../formal/lean/audit/S1/DataCertAlone.lean), [doubles](../formal/lean/audit/S1/DataCertInstance.lean)

**Source:** [question](../formal/lean/audit/S1/DataCertGoal.lean)

**Depends on:** S1-09, NP-01

**Remaining:** S1-12 adds selected bounds, sliced, cases and polynomial proofs. Other selectors, general quantified and structured obligations, and correspondence with the Rust verifier (S1-07) remain open.

**Evidence:** For every scalar obligation that the raw goal language expresses, and every certificate that the replay in Lean accepts for the route `direct`. With S1-09 the certificates of a function, or of all functions that call each other, replace the validity of their obligations. For one released program all steps from the certificate files to the result are kernel theorems. `doubles` has the content of these files as a premise, and the driver generates and checks a module that proves it. That the files are those of the release is a finite check.

**Negative controls:** 31 changed translations, statements and data, two changed inputs and eight changed release files.

**Reproduce:** [data_cert.md](../formal/lean/audit/S1/data_cert.md)

```sh
python3.12 -B formal/lean/audit/S1/data_cert.py --archive target/services-02/data-cert-20261223
```

### S1-12 Finite package evidence and Windows source instances

**Status:** proved

**Proof:** [correct](../formal/lean/audit/S1/DataPackage.lean), [filesCorrect](../formal/lean/audit/S1/DataPackageFiles.lean), [boundsCorrect](../formal/lean/audit/S1/DataPackageBounds.lean), [packageCorrect](../formal/lean/audit/S1/DataPackageCases.lean), [printed](../formal/lean/audit/S1/DataGoalStack.lean), [certified](../formal/lean/audit/S1/ProductBounds.lean), [boundaryResult](../formal/lean/audit/S1/OctetProof.lean), [correct](../formal/lean/audit/S1/DataPackageLaws.lean), [existsMeaning](../formal/lean/audit/S1/DataLawRoutes.lean), [valid](../formal/lean/audit/S1/DataLawRoutes.lean), [productCorrect](../formal/lean/audit/S1/ProductPackage.lean), [complete](../formal/lean/audit/S1/OctetComplete.lean), [complete](../formal/lean/audit/S1/EscapeComplete.lean), [correct](../formal/lean/audit/S1/DataScalarExamples.lean), [filesCorrect](../formal/lean/audit/S1/DataExampleFiles.lean), [octet](../formal/lean/audit/S1/ReaderExamples.lean), [escape](../formal/lean/audit/S1/ReaderExamples.lean), [function](../formal/lean/audit/S1/TransferKernel.lean), [transcriptMeaning](../formal/lean/audit/S1/DataExampleTranscript.lean), [guarded](../formal/lean/audit/S1/DataGhostCases.lean), [reachable](../formal/lean/audit/S1/DataGhostCases.lean), [typed](../formal/lean/audit/S1/DataConst.lean), [refused](../formal/lean/audit/S1/DataConstCases.lean), [workLent](../formal/lean/audit/S1/DataGoalRule.lean)

**Source:** [verifyAt](../formal/lean/audit/S1/DataPackage.lean), [verifyFiles](../formal/lean/audit/S1/DataPackageFiles.lean), [output](../formal/lean/audit/S1/DataCallFrame.lean), [covers](../formal/lean/audit/S1/DataCertBounds.lean), [instantiateLemma](../formal/lean/audit/S1/DataGoalGen.lean), [readSite](../formal/lean/audit/S1/DataCallFrame.lean), [questions](../formal/lean/audit/S1/DataExampleGoals.lean), [goals](../formal/lean/audit/S1/DataLemmaQuestions.lean), [goals](../formal/lean/audit/S1/DataSpecQuestions.lean), [generate](../formal/lean/audit/S1/transfer_kernel.py), [transcript](../formal/lean/audit/S1/DataExampleTranscript.lean)

**Depends on:** S1-09, S1-11

**Remaining:** The theorem covers the modeled static check, calls, generator, layering and proved replay routes. Scalar example verification requires empty specification and lemma lists. Of 74 bodies in the fifteen Windows releases, the generator refuses 20 rules v2 bodies with 199 questions. A transcript match establishes no receipt validity. The three proved instances use rules v1. General rules v2, including S1-04 and S1-06, and correspondence with production verification remain open.

**Evidence:** A successful finite check uniquely identifies the decoded program. Its bodies satisfy safety and required termination for every stream of completed byte reads. The definition-aware checker proves existence of an interpretation and correctness for every interpretation satisfying the checked equations. Kernel proofs cover the Windows octet, escape and transfer bodies and scalar examples. Transfer uses 20 archived function receipts. A separate evaluator accepted all 18 product receipts. The console and reader comparison matched all 433 questions in eleven fixtures. The fifteen-release comparison matched 648 of 847 questions including all 253 declaration questions. The seven acceptance programs and both linked libraries matched 3,788 questions.

**Negative controls:** Missing or extra rows, spurious receipts, malformed evidence, changed weights, invalid Core, damaged reader guards, wrong or missing lemma arguments, an unguarded assertion, 13 malformed constant cases, invalid scratch loans, reversed or changed examples and changed declaration transcripts. The product checks reject 49 changes. The call-site observers reject 31 changes to ledger and Norito.

**Reproduce:** [data_package.md](../formal/lean/audit/S1/data_package.md), [data_cert.md](../formal/lean/audit/S1/data_cert.md), [real_goals.md](../formal/lean/audit/S1/real_goals.md), [scratch.md](../formal/lean/audit/S1/scratch.md), [data_lemma_sum.md](../formal/lean/audit/S1/data_lemma_sum.md), [data_lemma_digits.md](../formal/lean/audit/S1/data_lemma_digits.md)

```sh
python3.12 -B formal/lean/audit/S1/data_package.py --work /tmp/s1-package
```

### S1-07 Real Rust interpreter calls refine the typed model

**Status:** conditional

**Proof:** [refinement_suffices](../formal/lean/audit/NativeProof/RuntimeRefinement.lean)

**Source:** [Refines](../formal/lean/audit/NativeProof/RuntimeRefinement.lean)

**Assumes:** `Refines` for the relation of every real call that returns true.

**Remaining:** A semantics for the Rust interpreter and a proof of `Refines`. Current evidence extracts source shapes and compares executions.

**Negative controls:** 25 source edits and five changed outcome conversions.

```sh
bash formal/lean/audit/NativeProof/check.sh
```

## Native source proofs

### NP-01 Embedded arithmetic checker

**Status:** conditional

**Proof:** [sound](../formal/lean/audit/NativeProof/RuntimeVerdict.lean)

**Source:** [AUDITED_CORE_DIGEST](../crates/kamotsu/src/native_proof/kernel.rs)

**Depends on:** S1-07

**Assumes:** The Rust interpreter runs the audited Core as the model does.

**Remaining:** S1-07. The audited digest is unchanged.

**Negative controls:** Mutations in the audit driver.

```sh
bash formal/lean/audit/NativeProof/check.sh
```

### NP-02 Branching recursive records

**Status:** tested

**Source:** [helper](../crates/ukehi/src/render/recursive.rs), [treeNodes](../formal/lean/audit/NativeProof/CarrierServiceFixture.lean.inc), [treeGuard](../formal/lean/audit/NativeProof/CarrierServiceFixture.lean.inc)

**Remaining:** A theorem about the renderer for all record declarations.

**Evidence:** The renderer began to accept two self links while the audit still pinned the one-link version. The audit now proves, for every tree of one emitted type, that the predicate checks every node and equals the unfolding used by the native checker.

**Negative controls:** Eight changed declarations, nine changed choices and 100 changed source shapes.

```sh
cd formal/lean && lake env python3 -B audit/NativeProof/carrier_defaults.py --mutations --declarations
```

### NP-03 Obligation coverage of the fixtures and Norito

**Status:** tested

**Remaining:** Functional refinement of Norito (REF-01).

**Evidence:** The seven fixtures close 317 obligations and the pinned Norito revision closes 2,804, each equal to the recorded baseline by ID and goal digest. The patched catalog export closes 2,810, was verified by a separate process with Lean hidden, and its locked rebuild gave the same 2,810 evidence files. SHA-2 closes 661.

**Negative controls:** 38 production tests include altered evidence and false contracts.

**Reproduce:** [native-proof-tasks.md](../docs/native-proof-tasks.md)

### NP-04 Two signed Norito releases

**Status:** tested

**Source:** [qualify_signed_norito](../crates/kamotsu/tests/native_proofs.rs)

**Remaining:** Functional refinement of Norito (REF-01).

**Evidence:** The frozen compiler replays all 2,747 obligations of Norito `5d44e692` and all 2,804 of `00df9543` with Lean hidden, with an empty assumption ledger. Each release was verified, rebuilt from its lock with the same evidence files, and verified again. The tests need Norito `5d44e692` and SHA-2 `c73c4b95` and `cd075577`, which a shallow checkout does not contain.

**Negative controls:** For each revision, evidence with zero weights is refused, and a wrong frame alignment and a wrong write position each leave their named postcondition open.

```sh
cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored
```

### NP-05 Goal translation, wire decoder and front end

**Status:** trusted

**Source:** [separate_identities](../crates/ukehi/src/scope.rs), [single_scope](../crates/kamotsu/src/native_proof/mod.rs), [fact](../crates/ukehi/src/ground/context.rs)

**Assumes:** The components listed in docs/native-proof-soundness.md. The audits pin and model parts of them.

**Evidence:** The rules look a variable up by its identity and do not track which binder is nearest. Two parts of the evaluator then read a bound variable as an outer one with the same identity. One took a later arm of a `match`. The other replaced the variable of a quantifier by the value of a goal variable, so `x = 0 ⊢ ∀ x, x = 0` was accepted. The checker now refuses a goal in which one identity stands for two variables at one place, at its entrance, for each subgoal and at each translation. Opening a quantifier gives the copies in the premises new identities. No goal of a source program is known to reach either place. The first was found by reading and the second by NP-10, neither by an independent review. All 6,592 recorded goals keep their result, and the 2,810 Norito certificates and the executable are unchanged except for the compiler digest.

### NP-06 Checked places in the Core validator

**Status:** tested

**Source:** [may_contain](../crates/makoto-validate/src/validate.rs), [lapsed_check](../crates/makoto-front/src/lib.rs)

**Assumes:** The validator is trusted for native certificates. S1-08 compares part of it with a proved checker.

**Remaining:** A proof that validated Core never uses a lapsed check, for all of Core 0.2.

**Evidence:** The validator kept a bounds or variant check in force after the place could have changed. Ukehi emits no obligation for a check that the validator keeps, so a program could be proved and still write out of bounds. Three defects are repaired. A later check of a Vec renewed an older index, which ordinary source could reach: all obligations of the example were proved and its release wrote past the end of a heap block. An index with another name for the same element kept its facts. A loan of a subslice kept facts about the elements. The front end reports such a program as `E0668`.

**Negative controls:** Seven reverted parts of the repair each fail a named test. The unrepaired validator fails the search in NP-08.

**Reproduce:** [03-core.md](../kotowari/03-core.md)

```sh
cargo test --release --locked --offline -p kamotsu --test stale_index
```

### NP-07 Writes below a payload

**Status:** tested

**Source:** [refined_prefixes](../crates/ukehi/src/symex.rs)

**Remaining:** The general statement belongs to S1-06.

**Evidence:** Ukehi refused every write below an in-place payload binding with the internal error `U0002`, because it asked for the type of the payload record itself. That refusal also hid the variant half of NP-06: with the encoder repaired and the validator not, a proved release could write through a null pointer. Both are repaired together. The refinement of each component on the path is still an obligation.

**Negative controls:** A write that breaks a struct invariant below the payload stays open.

```sh
cargo test --release --locked --offline -p kamotsu --test stale_index
```

### NP-08 Search for proved programs that fail

**Status:** tested

**Source:** [Runner](../formal/search/search.py), [main](../formal/search/controls.py)

**Remaining:** This is an observation about these programs. It covers no allocation failure, tasks, host calls or Lean profile.

**Evidence:** No accepted program broke a proved claim in 5,512 runs of generated programs: 2,067 programs with stored data, 1,945 with 13,999 arithmetic claims, 1,000 with 8,253 claims about calls and loops, 300 with 2,049 claims about collections, and 200 compiled programs with 1,310 compared functions. The compiler refused 965 of the 6,500 programs, and 23 reached the time limit. All of these were data programs with seeds from 1178 on. Those 1,822 seeds ran again on 2026-12-24 with a limit of 25 minutes: 1,248 ran without a finding, 574 were refused and none reached the limit.

**Negative controls:** 11 defects planted in the compiler, one at a time, were each found.

**Reproduce:** [README.md](../formal/search/README.md)

```sh
python3.12 -B formal/search/search.py --compiler target/release/kamotsu --family data --seeds 0 3000 --limit 180
```

### NP-09 Length of a Vec after an element is written

**Status:** open

**Source:** [Lowering](../crates/kamotsu/src/native_proof/lower.rs)

**Remaining:** `v[i] = 1; v[j] = 2;` stays open for a Vec even under `i < v.len() && j < v.len()`. The translation reads the length of a slice after an element write and does not read it through the updated `elems` field of a Vec. This refuses correct programs and accepts no wrong one.

### NP-10 False goals given to the native checker

**Status:** tested

**Source:** [main](../formal/search/goals.py), [run](../formal/search/goal_claims.rs)

**Depends on:** NP-05

**Remaining:** This is an observation about these goals. Certificates come from the proof search and from an attack that tries each profile, each translation and each single proof step. Deeper proof trees come only from the search. Goals outside the evaluator's language are skipped.

**Evidence:** 15,205 goals of 303 programs were changed into 105,475 versions. The evaluator found values that satisfy the hypotheses of 79,451 of them and falsify 32,776. The checker accepted none of the false goals and 14,429 of the unchanged ones. The attack tried 25,434,609 translations and submitted 0 certificates for false goals. So no translation of a false goal gave inequalities that contradict each other, and the verifier had nothing to refuse.

**Negative controls:** 31 defects planted in the rules, one at a time. Each led to an accepted false goal.

**Reproduce:** [README.md](../formal/search/README.md)

```sh
python3.12 -B formal/search/goals.py --work /path/to/folder --seeds 0 40 --attack 2000
```

## Memory and runtime

### MEM-01 Provenance, allocation failure, locks, cancellation and tasks in the real runtime

**Status:** open

**Remaining:** Prove the host contracts for the C runtime and allocators. Existing results cover models, sanitizer runs, finite schedules and one read-through of the C sources by the maintaining agent. Only programs with tasks are compiled with stack probes. Without them, exhaustion of the stack is not guaranteed to be fail-stop for a frame above 56 MB (macOS) or about 120 MB (Linux).

## Later stages

### S2-01 S2 validated front end

**Status:** open

**Depends on:** S1-06

**Remaining:** Translation validation of parsing, typing, ownership and lowering for every accepted program.

### S3-01 S3 verified code generation

**Status:** open

**Depends on:** S1-06, S2-01, ARM-04, MEM-01

**Remaining:** Refinement from Core through the emitted C, the compiler and the linker to the binary. `verified_codegen` must stay false until then.

### S3-02 Emitted C agrees with the reference interpreter

**Status:** tested

**Source:** [main](../formal/search/native.py), [check](../formal/search/native_claims.rs)

**Remaining:** This is an observation about these functions and inputs on macOS ARM64. Functions with shared values, locks, tasks or ghost arguments and failed allocations are left out.

**Evidence:** The interpreter and the emitted C agree on 3,226 functions of 835 programs, 496 of them with `Box`, `Vec` or nested data. 168,447 calls returned and 3,376 stopped with the same fault at the same place. Checked, release and library code ran with full optimization and with sanitizers, and no allocation was left over.

**Negative controls:** 21 kinds of change to the emitted C are each noticed. The compiler before the repairs gives the same C for the same programs, except for two exported method names.

**Reproduce:** [README.md](../formal/search/README.md)

```sh
python3.12 -B formal/search/native.py --work /path/to/folder --mutations 3 --jobs 4
```

### S4-01 S4 self-hosted compiler and verifier

**Status:** open

**Depends on:** S3-01

**Remaining:** A compiler and verifier written in Makoto and verified against the same specification.

## Applications and hosts

### REF-01 Whole-package functional refinement of Norito

**Status:** open

**Remaining:** A specification of the complete codec and proofs that every public function refines it.

### HOST-01 Linux ARM64 and x86-64 qualification and performance gates

**Status:** external

**Remaining:** A physical x86-64 host, and qualified static TLS builds on both Linux targets.

### SEC-01 Independent review and leakage properties

**Status:** external

**Remaining:** No independent external review has taken place. Timing and leakage claims need a stated threat model.

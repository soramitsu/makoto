"""Check the first accept, both spawn outcomes and child dispatch on the reviewed Windows Echo release."""

import argparse
from pathlib import Path

import echo_boundaries
import echo_composition as composition
import echo_setup
import real_goals as real

machine = composition.machine
ROOTS = [
    "HostCellOwners",
    "HostCellRunBoth",
    "HostCellDeclineBytes",
    "HostCellFiniteRetryBytes",
    "HostCellAfterProgram",
    "HostCellConstructorService",
    "HostCellConstructorPolicy",
    "HostCellPostCountProgram",
    "HostCellPostCountTrace",
    "HostEchoListenContract",
    "HostCellLifetimeProbe",
    "HostCellRetireExit",
    "HostCellBufferProgram",
    "HostCellWorkerBalance",
]
PENDING = [
    "HostCellOrdinary",
    "HostCellApproach",
    "HostCellAtLaunch",
    "HostCellVisit",
    "HostCellFork",
    "HostCellArguments",
    "HostEchoChild",
    "HostCellService",
    "HostCellScheduled",
    "HostCellReturnPath",
    "HostCellReturnFrame",
    "HostCellReturn",
    "HostCellReturnLink",
    "HostCellLifetime",
    "HostCellDenial",
    "HostCellDrained",
    "HostCellLifetimeProbe",
    "HostCellRetire",
    "HostCellRetireExit",
    "HostCellFuel",
    "HostCellDispatch",
    "HostCellWorkerStart",
    "HostCellWorkerReceive",
    "HostCellWorkerClose",
    "HostCellWorkerAction",
    "HostCellWorkerProgram",
    "HostCellWorkerTail",
    "HostCellWorkerAnswer",
    "HostCellWorkerFinish",
    "HostCellDecisionPath",
    "HostCellDecisionFork",
    "HostCellDecisionRead",
    "HostCellDecisionParent",
    "HostCellDecisionProgram",
    "HostCellDecisionExit",
    "HostCellDecisionComplete",
    "HostCellDecisionBound",
    "HostCellDecisionBytes",
    "HostCellTurns",
    "HostCellChoices",
    "HostCellChoicesRows",
    "HostCellChoicesAll",
    "HostCellChoicesSafety",
    "HostCellChoicesBound",
    "HostCellChoicesSetup",
    "HostCellChoicesProgram",
    "HostCellAllowance",
    "HostCellRunBudget",
    "HostCellRunTwice",
    "HostCellRunThreshold",
    "HostCellRunBytes",
    "HostCellAliases",
    "HostCellOwners",
    "HostCellWorkerOwners",
    "HostCellWorkerRetains",
    "HostCellWorkerBalance",
    "HostCellPositiveControl",
    "HostCellPositiveData",
    "HostCellPositiveFrame",
    "HostCellPositiveAction",
    "HostCellPositiveProgram",
    "HostCellParserControl",
    "HostCellParserData",
    "HostCellParserRun",
    "HostCellParserDrive",
    "HostCellParserFrame",
    "HostCellParserNested",
    "HostCellParserProgram",
    "HostCellRunIssue",
    "HostCellRunFork",
    "HostCellRunJobs",
    "HostCellRunLanes",
    "HostCellRunPair",
    "HostCellRunInterleave",
    "HostCellRunComplete",
    "HostCellRunSchedules",
    "HostCellRunBetween",
    "HostCellRunStage",
    "HostCellRunBoth",
    "HostCellBufferDepth",
    "HostCellBufferControl",
    "HostCellBufferCapture",
    "HostCellBufferLock",
    "HostCellDeclinePath",
    "HostCellDeclineRun",
    "HostCellDeclineSchedule",
    "HostCellDeclineBytes",
    "HostCellFiniteCurrent",
    "HostCellFiniteInput",
    "HostCellFiniteEntry",
    "HostCellFiniteSetup",
    "HostCellFinitePool",
    "HostCellFiniteProgram",
    "HostCellFiniteId",
    "HostCellFiniteAccept",
    "HostCellFiniteFork",
    "HostCellFiniteSchedule",
    "HostCellFiniteBytes",
    "HostCellFiniteService",
    "HostCellFiniteWakeControl",
    "HostCellFiniteWakeData",
    "HostCellFiniteWake",
    "HostCellFiniteDetach",
    "HostCellFiniteDetachClose",
    "HostCellFiniteDetachPoll",
    "HostCellFiniteDetachCut",
    "HostCellFiniteDetachRun",
    "HostCellFiniteDetachBytes",
    "HostCellFiniteNotify",
    "HostCellFiniteOrder",
    "HostCellFiniteBound",
    "HostCellFiniteResults",
    "HostCellFiniteRetirePool",
    "HostCellFiniteRetireOwners",
    "HostCellFiniteRetire",
    "HostCellFiniteTrace",
    "HostCellFiniteEnding",
    "HostCellFiniteReturn",
    "HostCellFiniteThreshold",
    "HostCellFinitePark",
    "HostCellFiniteParkWake",
    "HostCellFiniteParkTask",
    "HostCellFiniteParkRetire",
    "HostCellFiniteLate",
    "HostCellFiniteFinish",
    "HostCellFiniteRetry",
    "HostCellFiniteRetryRun",
    "HostCellFiniteRetryBytes",
    "HostEchoListenReplay",
    "HostEchoListenDrive",
    "HostEchoListenEntry",
    "HostEchoListenContract",
    "HostCellBufferAction",
    "HostCellBufferProgram",
    "HostCellCompleteControl",
    "HostCellCompleteEntry",
    "HostCellCompleteProgram",
    "HostCellCompleteFirst",
    "HostCellCompleteReport",
    "HostCellNestedData",
    "HostCellNestedDrive",
    "HostCellNestedReturn",
    "HostCellNestedSender",
    "HostCellNestedProgram",
    "HostCellAfterCode",
    "HostCellAfterStep",
    "HostCellAfterControl",
    "HostCellAfterAction",
    "HostCellAfterResult",
    "HostCellAfterProgram",
    "HostCellConstructorSite",
    "HostCellConstructorValue",
    "HostCellConstructorMake",
    "HostCellConstructorSchedule",
    "HostCellConstructorWrap",
    "HostCellConstructorPair",
    "HostCellConstructorEcho",
    "HostCellConstructorRun",
    "HostCellConstructorHandoff",
    "HostCellConstructorService",
    "HostCellConstructorFresh",
    "HostCellConstructorGoals",
    "HostCellConstructorSound",
    "HostCellConstructorProgress",
    "HostCellConstructorRights",
    "HostCellConstructorPolicy",
    "HostCellPostCountReady",
    "HostCellPostCountLock",
    "HostCellPostCountProgram",
    "HostCellPostCountBudget",
    "HostCellPostCountCall",
    "HostCellPostCountResult",
    "HostCellPostCountTrace",
]
STEP = "HostLive.StaticFlow.CellStep"
ACCEPT = STEP + ".Mutex.Accept"
TARGETS = {
    "Raw": (
        "continuedStep continuedRun withinBudget returnedBound continuedBound runBound "
        "stepEither runEither insufficient"
    ),
    STEP + ".Constructor": (
        "fetched called payload prepared Ready.separate Ready.atSlot issued recognized verified "
        "exclusive transferred identified paired Echo.checked Echo.installed Echo.wraps Echo.atomic "
        "Echo.stores Echo.middle Echo.initial Echo.resumed Echo.twoSteps Echo.forced Echo.fromBytes "
        "Echo.witness Echo.splice Echo.handoff "
        "reassigned sameCaller fresh scanned delivered preserve reachable sound fromBytes "
        "rights defined progress safeProgress progressFromBytes recovered issuedSlot keeps "
        "localRule policy safe"
    ),
    ACCEPT + ".Nested.After.PostCount": (
        "received ready denied acquired firing failure classified fromBytes unspentStep shorten "
        "remaining spentLock shallowLock first constrained running cut shallow finished numbers dispatch succeeds"
    ),
    ACCEPT + ".Nested.After": (
        "source reframe quiet advance atBranch control preserved restored sites nextSite "
        "updateCount continued fromBytes"
    ),
    ACCEPT + ".Nested": (
        "flat statement effect simulate senderSlots initialBooks senderRetired clearReport "
        "senderReturn resumes nested delivered fromBytes"
    ),
    ACCEPT + ".Parser.Offset": "advance returning",
    ACCEPT + ".Complete": (
        "control line Line.readyToSend reached classified localRun fromBytes first verified join continueFromBytes"
    ),
    ACCEPT + ".Finite.Trace": "ordinary setup visit toSpawn",
    ACCEPT + ".Finite.Ending": "post ordinary afterGrant ended resultAt execution fromBytes",
    ACCEPT + ".Finite.Late": "commute cleanup afterAdd fromBytes",
    ACCEPT + ".Finite.Park": "switched installed complete worker fromBytes cleared retireFromBytes",
    ACCEPT + ".Finite.Park.Recheck": "repeated readOne execution fromBytes",
    ACCEPT + ".Finite.Retire": (
        "advance polledResident beforePoll aligned released erasedBoth cleanup fromBytes"
    ),
    ACCEPT + ".Again": (
        "effects instructions recovered twiceFromBytes liftRun issued answers branch secondFork "
        "job quietInput quietLive quietSpawn exhausted cutoff jobs Lane.bound Lane.move "
        "PairRun.move PairRun.progress PairRun.reachable PairRun.terminal Lane.turnsLeft "
        "Lane.available Plays.reachable PairRun.all PairRun.possible PairRun.bound Lane.finished "
        "PairRun.finished complete Job.starts initialized schedulesFromBytes "
        "Between.forks Between.workerStep Between.conversion Stage.move Stage.parent "
        "Stage.classify Stage.canStop Stage.bound Stage.bounded betweenFromBytes"
    ),
    ACCEPT + ".Decline": (
        "traced closeAction prepared Pending.installed returned suffix liftRun issued "
        "resumedStep finished increment scheduled exactBudget fromBytes"
    ),
    ACCEPT + ".Finite": (
        "observed supplied unchanged walked exhausted entered prepared Setup.reached "
        "Setup.resident program fromBytes Current.callStep Current.identity loopValues "
        "accepted Accepted.links launched Setup.issued alternatives replies transfer spawnedFromBytes "
        "serving serviceFromBytes Serving.notify Serving.initial waiting Waiting.poll Waiting.worker "
        "Waiting.next Waiting.orders Waiting.bound Waiting.terminal allFromBytes"
    ),
    "HostReserve.VC.Package.Echo.Parent.Listen": (
        "effect simulate actualTrace entryValid Entry.actual Entry.contract reviewed Review.contract fromBytes"
    ),
    ACCEPT + ".Finite.Wake": "reaches returns localTail pop finished ready posted",
    ACCEPT + ".Finite.Detach": (
        "detached closing prepared Pending.installed cutoff ready handoff forward poll pollStep "
        "limited fromBytes Checked.schedule Checked.zero"
    ),
    ACCEPT + ".Buffer": (
        "depthLimit rejected remaining branch incomplete reached denied acquired firing "
        "failure classified localRun fromBytes"
    ),
    ACCEPT + ".Parser": "advance returning effect answer within atLimit step last simulate certified "
    "nested resumes paired fromBytes",
    "Raw.Full.SharedHeap.Schedule.Lifetime": "emptyRefs measured discard last drainNone drainOne",
    STEP
    + ".Mutex.Lifetime": "firstSlots secondSlots lastSlots firstCounts secondCounts firstExit secondExit "
    "inspectedRefs declinedAt failedAt declined failed rollbackComplete",
    STEP + ".Mutex.Lifetime.Retire": "erased release first second checked",
    STEP + ".Child": "ready snapshotRoot enterRoot handoff Dispatch.begin",
    ACCEPT: "separate tracedAt traced RouteAt.result partition polling position readCopy same reached Arrived.links "
    "visited resumed Arrived.delegate Arrived.branches Arrived.prepared Arrived.caller Arrived.ordinary "
    "Arrived.scheduler parentClearAt vacantAfterArgs workerClear Arrived.memory Arrived.locate scheduled "
    "Scheduled.memory Scheduled.childCursor dispatchChild Scheduled.runChild",
    ACCEPT + ".WorkerTurn": "runs entryAt startupAt entry startup positive nonpositiveAt "
    "nonpositive cursorAt cursor runClose issuedAt issued continued action "
    "resident readback scheduled tailControl returns localTail reply answer cleared ready responds",
    ACCEPT + ".Decision": "At.move At.task scheduled Run.reachable Run.exact Stopped.before follows exit "
    "Earlier.parent Earlier.entry visit boundary Response.parent firstAction Response.enabled parentLimit "
    "maximal terminal Run.after otherFault Ending.move Ending.later Ending.progress Response.ending terminals "
    "Ending.decreases Run.continues Ending.bound Response.remaining afterFork bounded boundedSteps finite "
    "completes inspectSound existsPath complete boundedFromBytes Retains.advance Retains.later "
    "Retains.aligned Response.retains ownersFromBytes",
    ACCEPT + ".Positive": "target located control enters bytes checkedInput guardOk layout replay "
    "forwarded issued workerAction localRun ordersChecked ordersFromBytes",
    ACCEPT + ".Choices": "noAtomic preserve prefixRun regression forward Row.step firstSteps exhaustive "
    "reachable progress everyStep otherFault continuing serviceIn selectedIn increment "
    "Forced.agrees mutexForced counterForced deniedSetup grantedSetup prelude program",
    ACCEPT
    + ".Owners": "baseGood copies launchRefs replyRefs childRefs pauseRefs serviceRefs incomingCount "
    "selectedOwners saved parentOwners bothAligned workerDrops workerUpdate",
    ACCEPT
    + ".Post": "traced checked Path.close Path.detached splitAtLimit routed keepsRight returnRights "
    "disjoint parts fromSpawn matched site55 noCounter FromSpawn.dispatch resumeCommutes parentTurn bothOrders",
    ACCEPT
    + ".Fuel": "Path.append Path.charged Path.actual collected grouped setup visit prefixRun exactFuel Exact.boundary "
    "toPath continuation original allowance scheduledAllowance Allowance.whole",
}
CONTROLS = {
    "HostCellConstructorProbe": [
        "Echo setup: both orders reached the worker with both initial cells at action 11.",
        "Echo rights: both publications retained their cell on grant and lost it on denial.",
        "Echo constructors: 4 schedules, 2 relabelled sites, 24 changed inputs rejected.",
    ],
    "HostCellPostCountProbe": [
        "Echo recording controls: both orders, 108 residual runs, ordinary 23 ticks, saturated 22 ticks.",
    ],
    "HostCellAfterProbe": [
        "Echo count: both orders reached sender limit at site 16 and worker limit at site 38.",
        "Echo clock controls: 28 cutoff positions, 4 exact returns to sites 44 and 47, 8 absent counts rejected.",
    ],
    "HostCellCompleteProbe": [
        "Echo complete: 12 sender calls at ticks 48 and 61, 2 parser cutoffs in both orders.",
        "Echo complete: 4 returns at tick 62, 8 sender cutoffs and 4 caller cutoffs at 64.",
        "Echo nested: 8 broken writebacks and 4 empty driver budgets rejected.",
        "Echo complete: 12 invalid inputs and 14 short worker clocks rejected.",
    ],
    "HostCellFiniteLateProbe": [
        "Echo late poll loaded 1 before worker return, deposited a permit and cleared both cells.",
        "Both late orders preserved the parent and refused a repeat worker turn.",
    ],
    "HostCellFiniteParkProbe": [
        "Echo finite park passed 12 wake paths across 2 early polls, 2 orders and 3 clock values.",
        "Both orders resumed at tick 129 and refused a short budget, busy slot, changed call or wrong task.",
    ],
    "HostCellFiniteFinishProbe": [
        "Echo finite return: 167 transitions, 132 ticks, counter then mutex, result 0.",
        "Echo finite return checked 4 budgets and rejected 132 shortages, early poll and 4 edits.",
        "Echo replayed park and the second poll through return in 178 transitions, 138 ticks.",
        "Echo retry checked 4 budgets, 138 shortages, 5 cursors and 2 wrong continuations.",
    ],
    "HostCellFiniteRetireProbe": [
        "Echo finite retirement cleared cells 2 and 1 after the poll for 3 sets of wrapper names.",
        "Echo finite retirement rejected 12 edits and duplicate wrapper names.",
    ],
    "HostEchoListenProbe": [
        "Echo checked nonallocating paths for entries 8, 9 and 10 and rejected 6 threshold edits.",
        "Echo failed listen checked 24 returns with two EnvGet calls, Listen and exit code 1.",
        (
            "Echo failed listen rejected 27 short step budgets, 29 short fuel budgets, "
            "3 status changes and 3 entry edits."
        ),
        "Echo successful listen retained the ordinary mutex rejection at site 12, tick 29.",
    ],
    "HostCellFiniteWakeProbe": [
        "Echo finite service passed 5 fetch-add continuations through site 56 and tick 28.",
        "Echo finite wake delivered to task 1 in 11 cooperative parent states.",
        (
            "Echo finite wake refused 4 operands, 2 wrong recipients, 3 call edits "
            "and 1 missing intrinsic."
        ),
    ],
    "HostCellFiniteDetachProbe": [
        "Echo finite detach: grant 2 consumed at 114, listener status -1 at 123, poll at 125.",
        (
            "Echo finite detach: both worker entry orders loaded 0, tick 128 blocked at 72. "
            "Load 1 blocks at 71."
        ),
        (
            "Echo finite detach: rejected missing grant, 2 changed replies, wrong counter "
            "and 10 changed loop sites."
        ),
        "Echo finite scheduler: 4 poll positions read 0,0,1,1 and completed exactly one worker.",
    ],
    "HostCellFiniteSpawnProbe": [
        "Echo finite spawn: task 1, poll 92, accept 105, spawn 110, worker 14 -> 7 at tick 1.",
        "Echo finite spawn: tracked task 2 and rejected 5 busy slots and 17 changed sites.",
    ],
    "HostCellDeclineProbe": [
        "Echo declined fork recorded NetClose(1) = -1 at site 61 and incremented cell 2 at site 63.",
        "Echo declined fork rejoined loop 32 after 86 transitions, 70 ticks and 5 host events.",
        (
            "Echo declined fork checked U64 wrap and rejected 70 short budgets, 6 site edits, "
            "3 overlaps and 3 invalid cells."
        ),
    ],
    "HostCellFiniteProbe": [
        "Echo finite: cap 1 at site 12 after 91 transitions, 74 ticks. Original cap 0 at 28.",
        (
            "Echo finite: 6 cell steps, task_current at tick 86. Rejected 74 short clocks "
            "and 4 changed replies."
        ),
    ],
    "HostCellParserProbe": [
        "Echo parser: 12 returns at ticks 41,50,54,63 and 6 cutoffs at 64 in both orders.",
        "Echo parser: 36 short fuel or empty control runs rejected. No extra host reply consumed.",
    ],
    "HostCellBufferProbe": [
        "Echo buffer: 2 lock depth faults, 2 worker cutoffs at site 27, 4 parser cutoffs.",
        "Echo buffer: site 47 at tick 54, callback 13 at 55, 6 invalid inputs rejected.",
    ],
    "HostCellRunProbe": [
        "Echo workers: all 20 two-worker shuffles and the single-worker order completed.",
        "Echo second fork: grant and refusal at 4 first-worker positions, task 3 fresh.",
        "Echo second accept: 106 transitions, 84 ticks, 2 accepts, 5 host events, site 55.",
        "Echo second accept rejected 84 short budgets, 19 site edits and 2 occupied slots.",
    ],
    "HostCellPositiveProbe": [
        "Echo positive: 8 local reads in 2 orders, loan lengths 1,2,257,4096, parser at tick 27.",
        "Echo positive: 32 malformed handoffs rejected. Parser continuation supplied no result.",
    ],
    "HostCellWorkerProbe": [
        "Echo first tape reply: -1",
        "Echo worker: 2 orders, 20 reply and counter cases, 14 completions, 6 bad cells and 62 bad frames rejected.",
    ],
    "HostCellChoicesProbe": [
        "Echo choices: fork at 57, refusal and grant at 62, parent at 64 sites 58/59.",
        "Echo choices: legacy invalid, corrected limit, raw abort steps. Worker 14->7 at tick 1 delegated in both orders.",
        "Echo choices: checked counter 0+1=1 and u64 maximum+1=0.",
        "Echo choices: 70 absent selections rejected, early or empty parent and wrong worker refused.",
    ],
    "HostCellRetireProbe": [
        "Echo retirement checked 9 exits, 0 resident cells after cleanup, fresh keys 2 and 3.",
        "Rejected 26 task or registry edits, 3 live releases and the granted path.",
    ],
    "HostCellLifetimeProbe": [
        "echo: 9 denied wrapper runs, 0 residual references, 8 controls",
        "Rejected 378 surplus references, 6 wrong cursors and 2 wrong mutex IDs.",
    ],
    "HostCellAcceptProbe": [
        "Echo first accept: sites=25-49 transitions=26 tick=57 cap=0 wake=0 listener=1 accepted=1 socket=1 next=50 controls=12"
    ],
    "HostEchoChildProbe": [
        "Echo relayed both handles from slot 14 to 7 on 4 scalar inputs.",
        "Rejected 4 range violations, 7 invalid frames, 2 exhausted budgets and 2 handle copies.",
    ],
    "HostCellDispatchProbe": [
        "Echo dispatch: parent=10 ticks=28,38,57,62 denied=none granted=2 worker=14->7 tick=1 cells=1,2",
        "Echo parent paused at 64 in both orders on grant and alone on refusal.",
        (
            "Echo dispatch rejected 70 parent edits, 60 child edits, 71 grant edits, 66 refusal edits, "
            "48 malformed requests and 3 absent task selections."
        ),
    ],
    "HostCellOwnersProbe": [
        "Echo owners: 9 pools, 2 orders, separate=1+1/2+2, combined=2/4",
        "Detected 2 missing aliases, 92 extra aliases and 1 same-total substitution.",
    ],
    "HostCellAllowanceProbe": [
        "Echo parent allowance: grant=3+5 total=77,82 denial=2+3 total=76,79 ticks=64,66",
        "Echo parent refused 20 short allowances and 4 short tick limits.",
    ],
    "HostCellReturnProbe": [
        "Echo post-spawn: start=62 limit=64 grant=59 refusal=58 extended=66 detached=32 close=61 controls=13"
    ],
    "HostCellFuelProbe": [
        "Echo fuel: actions=31+12+10+16+5 cutoff=64@45:53 launch=74@55:62 oracles=2 short=18"
    ],
}


def sources(args, packet):
    known = echo_setup.sources(args, packet)
    for root in ROOTS:
        known.update(echo_boundaries.extend(known, root))
    return machine.closure(known, ROOTS)


def check_parents(args, expected):
    for parent in ("workers", "setup"):
        real.require(
            (getattr(args, parent) / "echo.json").read_bytes() == expected,
            f"changed Echo {parent} input",
        )


def check(args):
    args.inputs = args.questions / "inputs"
    tree = args.work.resolve()
    tree.mkdir()
    snapshot = composition.inputs(args)
    probes = composition.control_sources(CONTROLS)
    core = tree / "echo.json"
    core.write_bytes(snapshot[0][0])
    check_parents(args, snapshot[0][0])
    source = sources(args, snapshot)
    prior = {n: s for n, s in source.items() if n not in PENDING}
    machine.load_dependencies(
        tree,
        [args.setup.resolve(), args.records.resolve(), args.workers.resolve()],
        prior,
    )
    machine.replay(tree, {n: source[n] for n in PENDING}, args.jobs)
    names = [
        f"Makoto.S1.{ns}.{k}" for ns, keys in TARGETS.items() for k in keys.split()
    ]
    audit = machine.scalar.verified.theorem_audit(PENDING, names, ROOTS)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    composition.run_controls(tree, core, CONTROLS, probes)
    real.require(sources(args, snapshot) == source, "changed Echo proof sources")
    real.require(
        composition.inputs(args) == snapshot and core.read_bytes() == snapshot[0][0],
        "changed Echo inputs",
    )
    check_parents(args, snapshot[0][0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument(
        "--questions",
        type=Path,
        required=True,
        help="windows-release real_goals.py output",
    )
    parser.add_argument(
        "--claims", type=Path, required=True, help="released_claims.py statements"
    )
    parser.add_argument(
        "--contracts",
        type=Path,
        required=True,
        help="trusted windows_contracts.py output",
    )
    parser.add_argument(
        "--composition",
        dest="records",
        type=Path,
        required=True,
        help="trusted echo_composition.py output",
    )
    parser.add_argument(
        "--workers", type=Path, required=True, help="trusted echo_workers.py output"
    )
    parser.add_argument(
        "--setup", type=Path, required=True, help="trusted echo_setup.py output"
    )
    check(parser.parse_args())

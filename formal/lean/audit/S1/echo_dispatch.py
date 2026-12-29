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
    "HostCellAllowance",
    "HostCellLifetimeProbe",
    "HostCellRetireExit",
    "HostCellChoicesProgram",
    "HostCellWorkerProgram",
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
    "HostCellTurns",
    "HostCellChoices",
    "HostCellChoicesRows",
    "HostCellChoicesAll",
    "HostCellChoicesSafety",
    "HostCellChoicesBound",
    "HostCellChoicesSetup",
    "HostCellChoicesProgram",
    "HostCellAllowance",
    "HostCellAliases",
    "HostCellOwners",
]
STEP = "HostLive.StaticFlow.CellStep"
ACCEPT = STEP + ".Mutex.Accept"
TARGETS = {
    "Raw.Full.SharedHeap.Schedule.Lifetime": "emptyRefs measured discard last drainNone drainOne",
    STEP
    + ".Mutex.Lifetime": "firstSlots secondSlots lastSlots firstCounts secondCounts firstExit secondExit "
    "inspectedRefs declinedAt failedAt declined failed rollbackComplete",
    STEP + ".Mutex.Lifetime.Retire": "erased release first second checked",
    STEP + ".Child": "ready snapshotRoot enterRoot handoff Dispatch.begin",
    ACCEPT: "separate traced Route.result partition polling position readCopy same reached Arrived.links "
    "visited resumed Arrived.delegate Arrived.branches Arrived.prepared Arrived.caller Arrived.ordinary "
    "Arrived.scheduler parentClearAt vacantAfterArgs workerClear Arrived.memory Arrived.locate scheduled "
    "Scheduled.memory Scheduled.childCursor dispatchChild Scheduled.runChild",
    ACCEPT + ".WorkerTurn": "runs entry startup positive nonpositive cursor runClose issued action "
    "resident readback scheduled",
    ACCEPT + ".Choices": "noAtomic preserve prefixRun regression forward Row.step firstSteps exhaustive "
    "reachable progress everyStep otherFault continuing serviceIn selectedIn increment "
    "Forced.agrees mutexForced counterForced deniedSetup grantedSetup prelude program",
    ACCEPT
    + ".Owners": "baseGood copies launchRefs replyRefs childRefs pauseRefs serviceRefs incomingCount "
    "selectedOwners saved parentOwners bothAligned",
    ACCEPT
    + ".Post": "traced checked Path.close Path.detached splitAtLimit routed keepsRight returnRights "
    "disjoint parts fromSpawn matched site55 noCounter FromSpawn.dispatch resumeCommutes parentTurn bothOrders",
    ACCEPT
    + ".Fuel": "Path.append Path.charged Path.actual collected grouped setup visit prefixRun exactFuel Exact.boundary "
    "toPath continuation original allowance scheduledAllowance",
}
CONTROLS = {
    "HostCellWorkerProbe": [
        "Echo worker: 2 scheduler orders, 20 reply and counter cases, 6 bad cells and 6 bad frames rejected."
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

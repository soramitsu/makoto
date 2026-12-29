"""Replay Echo entry, scheduling, worker traces and statistics updates from the reviewed Windows release."""

import argparse
from pathlib import Path

import echo_boundaries
import echo_composition as composition
import echo_dispatch
import real_goals as real

machine = composition.machine
ROOTS = ["HostCellContinuousPlay", "HostCellJoinedSchedule", "HostCellShiftProgram"]
TARGETS = {
    "Nested.After.Minimum.Prefix": (
        "Slots.write Slots.checked Slots.loaded Slots.testByte readback Slots.save Slots.add "
        "Slots.saveNew Slots.measure Slots.less Slots.endTest Slots.accept Slots.decline "
        "At.step At.pay At.pop At.top At.cut compare accept decline At.advance At.choose "
        "probe visit decideHead finish short one clock ending noRoom clocked parser complete "
        "failed callback missing prefixMove steps result localRun"
    ),
    "Joined": (
        "relax shorten prepend residual terminal advance ordinary onLimit onExit scheduled switch "
        "compose reached fromBytes safety checked starts scheduledPath extract launch release program "
        "Fixed.append Fixed.path Path.first Fixed.last independentNext single exactSwitch seekMore "
        "assembled timed Fixed.remaining forcedPath finalPool Fixed.finish retires execution"
    ),
    "Race": (
        "shorter completes remaining bounded settles pair advance spentParent exchange late early "
        "returns closed finishAfter finishBefore transport chosen later enabled sameAction quiet "
        "positive relax forced fork grants follows denied fromBytes steps unique complete"
    ),
    "Nested.After.Minimum": (
        "decrease lower setup loop compare taken enters sendCost source parser sending senderTime "
        "Frame.initial Frame.beginLoop Frame.guardValue Frame.taken Frame.enters Frame.frameCost "
        "loaded frameTime returned cutoff afterStops recordStops fromBytes"
    ),
    "Nested.After.Shift": (
        "success prefixRun limit allowance lengths invokeStep control refused recorded remaining "
        "Input.frames openCall writeback next worker completed fromBytes full"
    ),
    "Continuous.Rounds": "append selected turn elapsed advances finish bound play fromBytes",
    "Continuous": (
        "active traced reached resumes charged unique selected executes applied fromBytes located returned"
    ),
}
CONTROLS = {
    "HostCellJoinedProbe": [
        f"Echo entry {i} switched after 32 transitions at tick 28." for i in range(4)
    ],
    "HostCellRaceProbe": [
        "Echo schedules: 2 allocation denials, both fork replies and 21 worker schedules.",
        "Echo schedules checked parser ticks 50, 63 and 64, two parser edits and 21 absent tasks.",
    ],
    "HostCellShiftProbe": [
        "Echo shift controls: callee ticks 8 and 18, 8 guard cutoffs, next sites 47 and 24.",
    ],
    "HostCellContinuousRoundsProbe": [
        "Echo rounds completed at ticks 27, 106 and 300 in both orders.",
        "Echo rounds checked split input, wraparound and 36 refused continuations.",
    ],
    "HostCellMinimumProbe": [
        "Echo minimum: parser 14, sender 14, both orders reached limits, 8 tapes and 5 controls.",
    ],
    "HostCellContinuousProbe": [
        "Echo recorded 8 worker paths at ticks 94, 111, 122 and 143 on one clock.",
        "Echo refused 3 insufficient reserves, 4 missing or invalid mutex states and 3 wrong trace lengths.",
    ],
}


def sources(args, packet):
    prior = echo_dispatch.sources(args, packet)
    for name, source in composition.sources(args, packet).items():
        real.require(prior.setdefault(name, source) == source, "conflicting parent source " + name)
    known = prior.copy()
    for root in ROOTS:
        known.update(echo_boundaries.extend(known, root))
    used = machine.closure(known, ROOTS)
    return (
        {k: v for k, v in used.items() if k in prior},
        {k: v for k, v in used.items() if k not in prior},
    )


def check(args):
    args.inputs = args.questions / "inputs"
    tree = args.work.resolve()
    tree.mkdir()
    snapshot = composition.inputs(args)
    parent = args.dispatch.resolve()
    core = tree / "echo.json"
    core.write_bytes(snapshot[0][0])
    real.require((parent / "echo.json").read_bytes() == snapshot[0][0], "different Echo dispatch input")
    prior, pending = sources(args, snapshot)
    probes = composition.control_sources(CONTROLS)
    records = args.records.resolve()
    real.require((records / "echo.json").read_bytes() == snapshot[0][0], "different Echo composition input")
    machine.load_dependencies(tree, [parent, records], prior)
    machine.replay(tree, pending, args.jobs)
    names = [
        f"Makoto.S1.{echo_dispatch.ACCEPT}.{ns}.{k}" for ns, keys in TARGETS.items() for k in keys.split()
    ]
    audit = machine.scalar.verified.theorem_audit(list(pending), names, ROOTS)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    composition.run_controls(tree, core, CONTROLS, probes)
    real.require(sources(args, snapshot) == (prior, pending), "changed Echo clock sources")
    real.require(
        composition.inputs(args) == snapshot and
        (parent / "echo.json").read_bytes() == (records / "echo.json").read_bytes() == core.read_bytes() == snapshot[0][0],
        "changed Echo clock inputs",
    )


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
    parser.add_argument("--dispatch", type=Path, required=True, help="checked echo_dispatch.py output")
    check(parser.parse_args())

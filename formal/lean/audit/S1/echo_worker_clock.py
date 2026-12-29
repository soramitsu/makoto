"""Replay Echo worker traces and the statistics update from the reviewed Windows release."""

import argparse
from pathlib import Path

import echo_boundaries
import echo_composition as composition
import echo_dispatch
import real_goals as real

machine = composition.machine
ROOTS = ["HostCellContinuousPlay", "HostCellMinimumProgram", "HostCellShiftProgram"]
TARGETS = {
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
    machine.load_dependencies(tree, [parent], prior)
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
        (parent / "echo.json").read_bytes() == core.read_bytes() == snapshot[0][0],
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

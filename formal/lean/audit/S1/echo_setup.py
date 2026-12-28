"""Check shared initialization on the reviewed Windows Echo release."""

import argparse
from pathlib import Path

import echo_boundaries
import echo_composition as composition
import echo_workers
import real_goals as real

machine = composition.machine
ROOTS = ["HostCellSetup", "HostCellAtomicProbe", "HostCellUnwrapPath"]
PENDING = [
    "HostCellStep",
    "HostCellPublish",
    "HostMutexMake",
    "HostMutexRun",
    "HostMutexPrefix",
    "HostMutexEntry",
    "HostMutexJoined",
    "HostMutexSequence",
    "HostCellUnwrap",
    "HostCellUnwrapFrame",
    "HostCellUnwrapPath",
    "HostCellAtomic",
    "HostCellCounter",
    "HostCellCounterCode",
    "HostCellAtomicProbe",
    "HostCellDraws",
    "HostCellProjection",
    "HostCellSetup",
]
PREFIX = "Makoto.S1.HostLive.StaticFlow.CellStep"
TARGETS = {
    "": "stepped publishOk publishedSeparate publishedSlots publishExact installedSlot deniedSlot unwrapOk unwrapDenied grantCursor "
    "deniedCursor atomicOk atomicExact registered creates registry atomicGoal counterParts counterActions "
    "counterSlots counterSteps counterCells counterReady counterSelections counterValid fromCode counterProjected",
    ".Draws": "distinct trans ordinary unchanged wrapper publishedFrame publication effect driven ordinaryIff pair",
    ".Mutex": "made Created.separate next schedule sought actual opened Window.pair Window.options joined "
    "Ready.mutex Ready.atomic Ready.finish Ready.fail Ready.early Ready.beforeChoice Ready.afterChoice "
    "Ready.run contents Window.initialFrame Window.rejection Window.acceptance Window.complete "
    "Window.rolledBack Ready.agrees Ready.links Ready.charges certified",
}
CONTROLS = {
    "HostMutexSequenceProbe": [
        "Echo preserved the site 12 refusal for 4 oracles and scheduled setup through site 24 or denial.",
        "Rejected 4 constructor declaration edits, 12 invalid or occupied operands and 2 exhausted budgets.",
    ],
    "HostCellAtomicProbe": ["echo: sites 18-19, 12 counter runs, 10 controls"],
    "HostCellUnwrapProbe": [
        "Echo shared unwrap: windows=2 branches=4 step_costs=2,3,3,3 controls=26"
    ],
}


def sources(args, packet):
    known = composition.sources(args, packet)
    for root in [*echo_workers.ROOTS, *ROOTS]:
        known.update(echo_boundaries.extend(known, root))
    return machine.closure(known, ROOTS)


def check(args):
    args.inputs = args.questions / "inputs"
    tree = args.work.resolve()
    tree.mkdir()
    snapshot = composition.inputs(args)
    core = tree / "echo.json"
    core.write_bytes(snapshot[0][0])
    real.require(
        (args.workers / "echo.json").read_bytes() == snapshot[0][0],
        "worker input changed",
    )
    source = sources(args, snapshot)
    prior = {n: s for n, s in source.items() if n not in PENDING}
    machine.load_dependencies(
        tree, [args.records.resolve(), args.workers.resolve()], prior
    )
    machine.replay(tree, {n: source[n] for n in PENDING}, args.jobs)
    names = [f"{PREFIX}{ns}.{k}" for ns, keys in TARGETS.items() for k in keys.split()]
    audit = machine.scalar.verified.theorem_audit(PENDING, names, ROOTS)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    for name, expected in CONTROLS.items():
        result = machine.execute(tree, ["--run", real.HERE / (name + ".lean"), core])
        real.require(result == expected, f"unexpected {name} result {result!r}")
        print(*result, sep="\n")
    real.require(
        composition.inputs(args) == snapshot and core.read_bytes() == snapshot[0][0],
        "changed Echo inputs",
    )
    real.require(
        (args.workers / "echo.json").read_bytes() == snapshot[0][0],
        "changed worker input",
    )
    real.require(sources(args, snapshot) == source, "changed Echo proof sources")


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
    check(parser.parse_args())

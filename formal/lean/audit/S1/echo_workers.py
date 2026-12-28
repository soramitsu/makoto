"""Replay the worker arguments and finite service executions on the same Echo release."""

import argparse
from pathlib import Path

import echo_boundaries
import echo_composition as composition
import real_goals as real

machine = composition.machine
ROOTS = ["HostEchoLaunch", "EchoManyTerminal"]
PENDING = [
    "HostSpawnEntry",
    "HostClosureTransfer",
    "HostEchoLaunch",
    "EchoManyRegistry",
    "EchoManyAccept",
    "EchoManyAccount",
    "EchoManyRound",
    "EchoManyTerminal",
]
TARGETS = {
    "HostSpawn.Decoded": "wordFits bare numeric suit Supplied.typed entry",
    "HostLive.Closure": "parameterTypes transfer",
    "HostLive.StaticFlow.EchoParent.Launch": "delivers sample",
    "HostLive.StaticFlow.Worker.Joint.Many": "seed Ready.rearm advance waiting admissible countStep acceptOne "
    "Account.noTickets first nextAccount one many Chain.latest shutdown "
    "completes certified witness",
}
CONTROLS = {
    "HostEchoLaunchProbe": "Echo launch: 2 workers, 3 boundaries, 6 erased entries, 6 ordinary refusals, 8 controls",
    "EchoManyProbe": "Echo finite accepts: sockets=17,17,29 tasks=2,3,4 received=9 sent=6 completed=3 exit=0 controls=6",
}


def sources(args, packet):
    known = composition.sources(args, packet)
    for root in ROOTS:
        known.update(echo_boundaries.extend(known, root))
    return machine.closure(known, ROOTS)


def check(args):
    args.inputs = args.questions / "inputs"
    tree = args.work.resolve()
    tree.mkdir()
    snapshot = composition.inputs(args)
    core = tree / "echo.json"
    core.write_bytes(snapshot[0][0])
    source = sources(args, snapshot)
    prior = {n: s for n, s in source.items() if n not in PENDING}
    machine.load_dependencies(tree, [args.records.resolve()], prior)
    machine.replay(tree, {n: source[n] for n in PENDING}, args.jobs)
    names = [
        f"Makoto.S1.{ns}.{k}" for ns, keys in TARGETS.items() for k in keys.split()
    ]
    audit = machine.scalar.verified.theorem_audit(PENDING, names, ROOTS)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    for name, expected in CONTROLS.items():
        result = machine.execute(tree, ["--run", real.HERE / (name + ".lean"), core])
        real.require(result == [expected], f"unexpected {name} result {result!r}")
        print(*result, sep="\n")
    real.require(
        composition.inputs(args) == snapshot and core.read_bytes() == snapshot[0][0],
        "changed Echo inputs",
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
    check(parser.parse_args())

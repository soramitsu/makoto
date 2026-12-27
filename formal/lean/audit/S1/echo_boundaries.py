"""Check the decoded Echo lock step and shutdown test on the certified program."""

import argparse
from pathlib import Path

import echo_program as echo
import real_goals as real

machine = echo.machine
ROOT = "EchoBoundaries"
TARGETS = {
    "HostLive.StaticFlow.StatsRun": ("update", "create", "verified", "checked"),
    "EchoCounter.Accepted": ("started", "advance", "saturates", "possible", "linked", "shutdown", "afterPoll"),
    "HostLive.EchoLockStep": ("verified", "Site.capture", "Site.continuation", "progress", "checked"),
    "HostLive.StaticFlow.EchoProgram": ("linked",),
}
PROBES = {
    "EchoStatsRunProbe": ["Echo Stats entry 1 constructor, 256 updates, 514 budget limits, 4 edits, 2 invalid inputs"],
    "EchoBoundariesProbe": ["Echo questions, lock callback, counter window and poll use one program."],
    "HostEchoShutdownProbe": [
        "Echo accepted counter seeded, 66 windows, 132 shutdown decisions and 1 wrap boundary checked.",
        "Rejected 5 source edits and 2 invalid runs.",
    ],
    "HostEchoLockProbe": ["Echo lock, 16 typed captures, publications and loop resumptions, 11 refusals"],
}


def extend(prior, root):
    pending = {}
    todo = [root]
    while todo:
        name = todo.pop()
        if name in prior or name in pending:
            continue
        source = (real.HERE / (name + ".lean")).read_text(encoding="utf-8")
        pending[name] = source
        todo.extend(machine.scalar.imports(source))
    return pending


def check(args):
    args.inputs = args.questions / "inputs"
    data, claims = echo.inputs(args)
    proof = args.proof.resolve()
    real.require((proof / "echo.json").read_bytes() == data[0], "Echo proof input mismatch")
    prior = echo.sources(echo.generated(proof, data, claims))
    tree = args.work.resolve()
    tree.mkdir()
    core = tree / "echo.json"
    core.write_bytes(data[0])
    machine.load_dependencies(tree, [proof], prior)
    pending = extend(prior, ROOT)
    machine.replay(tree, pending, args.jobs)
    targets = [f"Makoto.S1.{scope}.{name}" for scope, names in TARGETS.items() for name in names]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    for name, expected in PROBES.items():
        results = machine.execute(tree, ["--run", real.HERE / (name + ".lean"), core])
        real.require(results == expected, f"unexpected {name} controls {results!r}")
        print(*results, sep="\n")
    real.require((data, claims) == echo.inputs(args) and core.read_bytes() == data[0], "changed Echo release inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--reviewed", type=Path, required=True)
    for arg, script in (
        ("claims", "windows_claims"), ("questions", "real_goals"), ("proof", "echo_program"),
        ("ports", "host_ports"), ("static", "host_static"),
    ):
        parser.add_argument("--" + arg, type=Path, required=True, help=f"trusted {script}.py output")
    check(parser.parse_args())

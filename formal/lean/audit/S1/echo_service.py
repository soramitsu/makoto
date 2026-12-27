"""Link receive and closing instructions to the same Windows Echo program."""

import argparse
from pathlib import Path

import echo_boundaries
import echo_program as echo
import echo_worker
import real_goals as real

machine = echo.machine
ROOT = "EchoWorkerService"
TARGETS = {
    "HostLive.LocalReplay": ("control", "effect", "simulate", "checkedRun", "actual", "satisfies"),
    "HostLive.StaticFlow.StatsTest": ("atFrames", "verified", "satisfies", "total", "checked"),
    "Raw.Full.Goal.EchoReceive": ("checked", "execute", "exactCode", "Site.trace", "fromBytes"),
    "EchoClose": ("checked", "Bundle.prepared", "Bundle.closing", "Bundle.noParent", "Bundle.finished"),
    "HostLive.StaticFlow.Worker": ("dispatch", "service"),
}
PROBES = {
    "EchoStatsTestProbe": [
        "Echo 18 checked 8 claims at 11 resumed frames, 94 steps, 106 fuel, depth 2.",
        "Confirmed 2 executions and 5 limits, rejected 6 source edits and 5 trace edits.",
    ],
    "EchoReceiveProbe": [
        ("Echo receive, 15 machine traces, 6 positive and 9 nonpositive, "
         "bad replies, ticket conflicts, changed instructions, signature and bytes rejected"),
    ],
    "EchoCloseProbe": ["Echo worker close 54 traces, 2 arms, 14 rejected controls"],
    "EchoWorkerServiceProbe": ["One Echo worker for network, receive, callback and close, one completion table."],
}


def combined(args, data, claims):
    roots = [args.boundaries.resolve(), args.network.resolve()]
    for root in roots:
        real.require((root / "echo.json").read_bytes() == data[0], "changed Echo parent program")
    source = echo.sources(echo.generated(roots[0], data, claims))
    for name in (echo_boundaries.ROOT, echo_worker.ROOT):
        source.update(echo_boundaries.extend(source, name))
    return roots, source


def check(args):
    args.inputs = args.questions / "inputs"
    data, claims = echo.inputs(args)
    roots, prior = combined(args, data, claims)
    tree = args.work.resolve()
    tree.mkdir()
    core = tree / "echo.json"
    core.write_bytes(data[0])
    machine.load_dependencies(tree, roots, prior)
    pending = echo_boundaries.extend(prior, ROOT)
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
        ("claims", "windows_claims"), ("questions", "real_goals"),
        ("boundaries", "echo_boundaries"), ("network", "echo_worker"),
        ("ports", "host_ports"), ("static", "host_static"),
    ):
        parser.add_argument("--" + arg, type=Path, required=True, help=f"trusted {script}.py output")
    check(parser.parse_args())

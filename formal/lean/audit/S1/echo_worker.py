"""Check the Echo network projection on the reviewed program."""

import argparse
from pathlib import Path

import echo_program as echo
import real_goals as real
from echo_boundaries import extend

machine = echo.machine
ROOT = "EchoWorkerNetwork"
TARGETS = {
    "Raw.Full.Goal.EchoBuffer": (
        "Ready.cases", "Ready.frame", "Ready.shift", "frameRun", "shiftRun", "drain", "Drain.safe",
        "Safe.conserved", "Safe.room",
    ),
    "Raw.Full.Goal.EchoReceive": ("window", "Received.stopped", "Received.positive"),
    "HostLive.StaticFlow.EchoSend": ("fitsFresh", "bounded", "ready", "run", "total"),
    "HostLive.StaticFlow.Worker": (
        "writes", "drainReady", "verified", "receive", "batch", "Batch.account", "network",
        "Network.accounted", "Accounted.total", "checked",
    ),
}
PROBES = {
    "HostEchoSendTypedProbe": [
        "Echo send_all, 7 executions with 4096-byte slices, prefix lengths 0, 1, 2, 4095, 4096.",
        "Rejected 8 declaration edits and 3 invalid inputs.",
    ],
    "EchoWorkerNetworkProbe": [
        "Echo network, 2 frames and 1 pending byte, short write, 18 edited sites and 3 bad layouts rejected",
    ],
}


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

"""Check the Windows worker startup and recursive frame and send loop."""

import argparse
from pathlib import Path

import echo_boundaries
import echo_interleave
import echo_program as echo
import echo_service
import real_goals as real

machine = echo.machine
ROOT = "EchoInnerCheck"
TARGETS = {
    "HostLive.StaticFlow": ("ReturnSlots.slotsPreserved", "ReturnSlots.returned", "Worker.restored"),
    "HostLive.StaticFlow.Worker.Inner": (
        "Context.frameAt", "Context.countAt", "Count.short", "Context.nextAt", "follow", "linked", "Bundle.run",
    ),
    "Raw.Full.Goal.EchoStart": ("checked", "Worker.handoff", "Worker.visit", "Worker.begin"),
    "Raw.Full.Goal.EchoFrameCall": ("enter", "execute", "route", "senderReady", "fromBytes"),
    "Raw.Full.Goal.EchoWriteback": ("advance", "count", "execute", "fromBytes", "Site.trace", "Moved.boundaries"),
}
PROBES = {
    "EchoStartProbe": "Echo worker startup, 1 first receive, 9 later receives, 7 loop exits, 11 edits rejected",
    "EchoFrameCallProbe": (
        "Echo frame calls, 7 guard checks, 6 frame and 3 sender openings with selected returns, "
        "missing tickets, exhausted depth, 10 code edits, 2 signatures and changed bytes rejected"
    ),
    "EchoWritebackProbe": (
        "Echo writeback, 2 short writes, 2 completed shifts, changed code, "
        "signature, writable slots and bytes rejected"
    ),
    "EchoInnerProbe": (
        "Echo inner loop, 4 missing local tables, missing progress, sender preconditions and changed bytes rejected"
    ),
}


def check(args):
    args.inputs = args.questions / "inputs"
    data, claims = echo.inputs(args)
    service = args.schedule.resolve()
    real.require((service / "echo.json").read_bytes() == data[0], "changed Echo service")
    _, prior = echo_service.combined(args, data, claims)
    prior.update(echo_boundaries.extend(prior, echo_service.ROOT))
    prior.update(echo_boundaries.extend(prior, echo_interleave.ROOT))
    tree = args.work.resolve()
    tree.mkdir()
    core = tree / "echo.json"
    core.write_bytes(data[0])
    machine.load_dependencies(tree, [service], prior)
    pending = echo_boundaries.extend(prior, ROOT)
    machine.replay(tree, pending, args.jobs)
    targets = [f"Makoto.S1.{scope}.{name}" for scope, names in TARGETS.items() for name in names]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    for probe, expected in PROBES.items():
        results = machine.execute(tree, ["--run", real.HERE / (probe + ".lean"), core])
        real.require(results == [expected], f"unexpected {probe} results {results!r}")
        print(*results, sep="\n")
    real.require((data, claims) == echo.inputs(args) and core.read_bytes() == data[0], "changed Echo release inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--reviewed", type=Path, required=True)
    for arg, script in (
        ("schedule", "echo_interleave"), ("claims", "windows_claims"), ("questions", "real_goals"),
        ("boundaries", "echo_boundaries"), ("network", "echo_worker"),
        ("ports", "host_ports"), ("static", "host_static"),
    ):
        parser.add_argument("--" + arg, type=Path, required=True, help=f"trusted {script}.py output")
    check(parser.parse_args())

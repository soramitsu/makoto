"""Check the Windows worker records against the decoded lock and scheduler."""

import argparse
from pathlib import Path

import echo_boundaries
import echo_inner
import echo_interleave
import echo_parent
import echo_program as echo
import echo_service
import echo_turn
import real_goals as real

machine = echo.machine
ROOT = "EchoWorkerObserve"
TARGETS = (
    "extract", "ordered", "Merge.order", "Merge.ordered", "Plan.perform", "Plan.realize",
    "agreesIff", "Ordered.observed", "fromFork",
)


CHOICES = ["TaskSelectionProbe", "EchoParentChoice", "EchoWorkerChoice", "EchoPoolTerminal"]


def check(args):
    args.inputs = args.questions / "inputs"
    data, claims = echo.inputs(args)
    service = args.parent.resolve()
    real.require((service / "echo.json").read_bytes() == data[0], "changed Echo service")
    _, prior = echo_service.combined(args, data, claims)
    prior.update(echo_boundaries.extend(prior, echo_service.ROOT))
    prior.update(echo_boundaries.extend(prior, echo_interleave.ROOT))
    prior.update(echo_boundaries.extend(prior, echo_inner.ROOT))
    prior.update(echo_boundaries.extend(prior, echo_turn.ROOT))
    prior.update(echo_boundaries.extend(prior, echo_parent.ROOT))
    tree = args.work.resolve()
    tree.mkdir()
    core = tree / "echo.json"
    core.write_bytes(data[0])
    machine.load_dependencies(tree, [service], prior)
    pending = echo_boundaries.extend(prior, ROOT)
    for root in CHOICES:
        pending.update(echo_boundaries.extend(prior | pending, root))
    machine.replay(tree, pending, args.jobs)
    targets = ["Makoto.S1.HostLive.StaticFlow.Worker.Capture." + name for name in TARGETS]
    targets += ["Makoto.S1.Tasks.Selection." + name for name in (
        "selected_iff", "step_iff", "progress", "follow", "run", "reachable_iff", "advance",
    )]
    targets += ["Makoto.S1.HostLive.StaticFlow." + name for name in (
        "EchoParent.Fork.choose", "Worker.Joint.fromFork", "Worker.Joint.lastWorker", "Worker.Capture.Script.execute", "Worker.Capture.Script.realize",
    )]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, [ROOT, *CHOICES])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    results = machine.execute(tree, ["--run", real.HERE / "EchoWorkerObserveProbe.lean", core])
    real.require(results == [
        "Echo worker stores, 4 captures, 4100 received and sent, 24 identity and count changes rejected"
    ], f"unexpected record results {results!r}")
    print(*results, sep="\n")
    for probe, argv, expected in (
        ("EchoPoolTerminalProbe", [core],
         ("Echo terminal pool, 3 worker returns and detaches, 6 socket closes, 3 parent exits, "
         "early polls, changed atomics, repeated detach and 5 parent edits rejected")),
        ("TaskSelectionProbe", [],
         ("Scheduler choices, both forks, join and erase, atomic wrap and extraction, "
         "host and lock answers, invalid handles and terminal actions checked")),
        ("EchoPoolProbe", [core],
         ("Echo joint pool, 3 grants and closure entries, 3 callbacks including saturation, "
         "unchanged parent, atomic and prior task, 15 invalid selections rejected")),
        ("EchoSelectionProbe", [core],
         ("Echo scheduler choices, both fork outcomes, two worker orders, 9 received and 4 sent, "
         "14 invalid selections and callback edits rejected")),
    ):
        seen = machine.execute(tree, ["--run", real.HERE / (probe + ".lean"), *argv])
        real.require(seen == [expected], f"unexpected {probe} results {seen!r}")
        print(*seen, sep="\n")
    real.require((data, claims) == echo.inputs(args) and core.read_bytes() == data[0], "changed Echo release inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--reviewed", type=Path, required=True)
    for arg, script in (
        ("parent", "echo_parent"), ("claims", "windows_claims"), ("questions", "real_goals"),
        ("boundaries", "echo_boundaries"), ("network", "echo_worker"),
        ("ports", "host_ports"), ("static", "host_static"),
    ):
        parser.add_argument("--" + arg, type=Path, required=True, help=f"trusted {script}.py output")
    check(parser.parse_args())

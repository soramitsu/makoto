"""Check ordered interleavings of Echo worker records on the decoded mutex."""

import argparse
from pathlib import Path

import echo_boundaries
import echo_program as echo
import echo_service
import real_goals as real

machine = echo.machine
ROOT = "EchoWorkerMixed"
TARGETS = (
    "Network.funded", "Interleaves.funded", "Scheduled.funded", "applyReports", "Scheduled.replay",
    "independent", "exactTotals", "complete", "Other.unchanged", "Mixed.serialize", "Mixed.exactValue",
)


def check(args):
    args.inputs = args.questions / "inputs"
    data, claims = echo.inputs(args)
    service = args.service.resolve()
    real.require((service / "echo.json").read_bytes() == data[0], "changed Echo service")
    _, prior = echo_service.combined(args, data, claims)
    prior.update(echo_boundaries.extend(prior, echo_service.ROOT))
    tree = args.work.resolve()
    tree.mkdir()
    core = tree / "echo.json"
    core.write_bytes(data[0])
    machine.load_dependencies(tree, [service], prior)
    pending = echo_boundaries.extend(prior, ROOT)
    machine.replay(tree, pending, args.jobs)
    targets = ["Makoto.S1.HostLive.StaticFlow.Worker." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    results = machine.execute(tree, ["--run", real.HERE / "EchoWorkerPublishProbe.lean", core])
    real.require(results == [
        "Echo mutex replay, 6 ordered merges, 2 early acknowledgments and 3 budget failures."
    ], f"unexpected schedule results {results!r}")
    print(*results, sep="\n")
    real.require((data, claims) == echo.inputs(args) and core.read_bytes() == data[0], "changed Echo release inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--reviewed", type=Path, required=True)
    for arg, script in (
        ("service", "echo_service"), ("claims", "windows_claims"), ("questions", "real_goals"),
        ("boundaries", "echo_boundaries"), ("network", "echo_worker"),
        ("ports", "host_ports"), ("static", "host_static"),
    ):
        parser.add_argument("--" + arg, type=Path, required=True, help=f"trusted {script}.py output")
    check(parser.parse_args())

"""Check the Windows listener and worker against one Echo release."""

import argparse
from pathlib import Path

import echo_boundaries
import echo_inner
import echo_interleave
import echo_program as echo
import echo_service
import echo_turn
import real_goals as real

machine = echo.machine
ROOT = "EchoParentRoute"
TARGETS = {
    "HostLive.StaticFlow.EchoParent": (
        "round", "request", "first", "wakeup", "seed", "invoke", "configure", "listen", "fromBytes",
        "execute", "certified", "Fork.operands", "Fork.detach", "Fork.start", "Fork.scheduled",
        "acceptedPositive", "Request.fork", "Request.route", "Run.serve", "linked", "Fork.handle", "handled",
    ),
}
PROBES = {
    "EchoParentBridgeProbe": (
        "Echo accept to receive, 4 denials and 4 grants with error, EOF, short and full reads, "
        "12 cell and scalar edits, 4 repeated handoffs and zero accept rejected"
    ),
    "EchoParentProbe": (
        "Echo parent, 5 setups, listener error, both allocation failures, 3 accepts including retry, "
        "32 instruction edits, 3 intrinsics, missing loopback, depth and changed bytes rejected"
    ),
}


def check(args):
    args.inputs = args.questions / "inputs"
    data, claims = echo.inputs(args)
    service = args.turn.resolve()
    real.require((service / "echo.json").read_bytes() == data[0], "changed Echo service")
    _, prior = echo_service.combined(args, data, claims)
    prior.update(echo_boundaries.extend(prior, echo_service.ROOT))
    prior.update(echo_boundaries.extend(prior, echo_interleave.ROOT))
    prior.update(echo_boundaries.extend(prior, echo_inner.ROOT))
    prior.update(echo_boundaries.extend(prior, echo_turn.ROOT))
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
        ("turn", "echo_turn"), ("claims", "windows_claims"), ("questions", "real_goals"),
        ("boundaries", "echo_boundaries"), ("network", "echo_worker"),
        ("ports", "host_ports"), ("static", "host_static"),
    ):
        parser.add_argument("--" + arg, type=Path, required=True, help=f"trusted {script}.py output")
    check(parser.parse_args())

"""Check the Windows worker from initialization through its closing reply."""

import argparse
from pathlib import Path

import echo_boundaries
import echo_inner
import echo_interleave
import echo_program as echo
import echo_service
import real_goals as real

machine = echo.machine
ROOT = "EchoTurnRun"
TARGETS = {
    "HostLive.StaticFlow.Worker.Inner": ("preservePath", "Steps.preserves"),
    "HostLive.StaticFlow.Worker.Posting": ("counted", "Counts.capture", "Counts.publish"),
    "HostLive.StaticFlow.Worker.Turn": (
        "certified", "Site.ticket", "Site.initialized", "Site.cycle", "Cycle.branch", "Site.finish",
        "Site.follow", "Site.run",
    ),
    "Raw.Full.Goal.EchoHandoff": (
        "Bridge.round", "checked", "Bridge.launch", "Bridge.advance", "Bridge.roundClear",
        "Bridge.round33", "Bridge.nonpositive", "Bridge.exitControl",
    ),
    "HostLive.EchoExit": (
        "checked", "Link.route", "Link.finish", "Link.acquire", "Link.liveRoute", "Link.liveFinish",
    ),
    "EchoClose": (
        "Live.steps", "Bundle.netStep", "Bundle.answer", "checkedLive", "Bundle.wakeLive", "Bundle.noParentLive",
    ),
}
PROBES = {
    "EchoHandoffProbe": "Echo receive handoff, 4 frame calls, 2 receive breaks, 6 edits rejected",
    "EchoHandoffExitProbe": "Echo receive exits, 3 nonpositive, 2 guarded, 1 inner, 5 closes, 10 conflicts rejected",
    "EchoExitProbe": (
        "Echo exit, 10 callbacks, 2 restarts, 8 closes, root and nested, "
        "18 short budgets, changed branch, guard and bytes rejected"
    ),
    "EchoCloseLiveProbe": (
        "Echo live close, 8 root and nested returns with stale unused data, "
        "7 invalid live-slot controls rejected"
    ),
    "EchoTurnProbe": "Echo outer loop, both wrong types and both ghost range destinations rejected",
}


def check(args):
    args.inputs = args.questions / "inputs"
    data, claims = echo.inputs(args)
    service = args.inner.resolve()
    real.require((service / "echo.json").read_bytes() == data[0], "changed Echo service")
    _, prior = echo_service.combined(args, data, claims)
    prior.update(echo_boundaries.extend(prior, echo_service.ROOT))
    prior.update(echo_boundaries.extend(prior, echo_interleave.ROOT))
    prior.update(echo_boundaries.extend(prior, echo_inner.ROOT))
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
        ("inner", "echo_inner"), ("claims", "windows_claims"), ("questions", "real_goals"),
        ("boundaries", "echo_boundaries"), ("network", "echo_worker"),
        ("ports", "host_ports"), ("static", "host_static"),
    ):
        parser.add_argument("--" + arg, type=Path, required=True, help=f"trusted {script}.py output")
    check(parser.parse_args())

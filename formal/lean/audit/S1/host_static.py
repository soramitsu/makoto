"""Replay static progress for Windows host sites, function bodies and calls."""

import argparse
from pathlib import Path

import data_package
import data_subset
import real_goals as real

machine = data_subset.machine
MODULES = (
    "HostRandomReady",
    "HostRandomStart",
    "HostStaticWrite",
    "HostRandomModel",
    "HostScalarReady",
    "HostReadReady",
    "HostRangeReady",
    "HostRangeReplay",
    "HostTicketTypes",
    "HostTicketTypesCases",
    "HostTicketClear",
    "HostStaticSite",
    "HostStaticWP",
    "HostStaticLocal",
    "HostStaticSequence",
    "HostStackBorrow",
    "HostConsoleRule",
    "HostStaticFlow",
    "HostFlowAssign",
    "HostFlowControl",
    "HostFlowState",
    "HostReturnValue",
    "HostFlowReturn",
    "HostStackReturn",
    "HostStackCall",
    "HostStackTransfer",
    "HostStackConsole",
    "HostFlowBranch",
    "HostFlowSelection",
    "HostFlowEntry",
    "HostFlowDrive",
    "HostFlowStatement",
    "HostFlowAdvance",
    "HostFlowBytes",
)
ROOTS = ("HostRandomModel", "HostTicketTypesCases", "HostStaticWP", "HostStaticSequence", "HostFlowBytes")
TARGETS = (
    "HostLive.RandomReady.firstCall",
    "HostLive.RandomReady.firstTransition",
    "HostLive.ScalarReady.prepareOfCheck",
    "HostLive.ReadReady.prepareOfCheck",
    "HostLive.RangeReady.recorded",
    "HostLive.RangeReady.afterChecks",
    "HostLive.TicketTypes.initial",
    "HostLive.TicketTypes.atomic",
    "HostLive.TicketTypes.selected",
    "HostLive.TicketCases.indexRejected",
    "HostLive.TicketCases.lowRejected",
    "HostLive.TicketCases.highRejected",
    "HostLive.clearOfTypes",
    "HostLive.readClear",
    "HostLive.StaticWrite.stepModels",
    "HostLive.StaticSite.site",
    "HostLive.StaticSite.preserved",
    "HostLive.StaticSite.progress",
    "HostLive.StaticSite.localStep",
    "HostLive.StaticSite.instructionSafe",
    "HostLive.StaticSite.control",
    "HostLive.StaticSite.sequenceSafe",
    "Raw.Full.HostQuestions.checkedWP",
    "Raw.Full.HostQuestions.prefixWP",
    "HostLive.StaticFlow.functionParts",
    "HostLive.StaticFlow.splitBlock",
    "HostLive.StaticFlow.assignStep",
    "HostLive.StaticFlow.returnStep",
    "HostLive.StaticFlow.ifStep",
    "HostLive.StaticFlow.switchStep",
    "HostLive.StaticFlow.guardStep",
    "HostLive.StaticFlow.isolated",
    "HostLive.StaticFlow.borrowLend",
    "HostLive.StaticFlow.ofValues",
    "HostLive.StaticFlow.returnValue",
    "HostLive.StaticFlow.stackReturn",
    "HostLive.StaticFlow.consoleReady",
    "HostLive.StaticFlow.consoleEvent",
    "HostLive.StaticFlow.consoleStep",
    "HostLive.StaticFlow.callStep",
    "HostLive.StaticFlow.push",
    "HostLive.StaticFlow.pop",
    "HostLive.StaticFlow.member",
    "HostLive.StaticFlow.closedCalls",
    "HostLive.StaticFlow.selectedEntry",
    "HostLive.StaticFlow.fromSelection",
    "HostLive.StaticFlow.statement",
    "HostLive.StaticFlow.advance",
    "HostLive.StaticFlow.entered",
    "HostLive.StaticFlow.entry",
    "HostLive.StaticFlow.remains",
    "HostLive.StaticFlow.neverInvalid",
    "HostLive.StaticFlow.rankBound",
    "HostLive.StaticFlow.outcome",
    "HostLive.StaticFlow.advances",
    "HostLive.StaticFlow.protectedEntry",
    "HostLive.StaticFlow.fromBytes",
)
RELEASES = ("gate", "files", "echo", "tls", "crypto")
PROBES = {
    "HostRandomProbe": ("gate",),
    "HostScalarReadyProbe": ("files", "echo", "tls", "gate", "crypto"),
    "HostReadProbe": RELEASES,
    "HostRangeProbe": ("tls",),
    "HostStaticProbe": RELEASES,
    "HostFlowInvoke": ("crypto",),
    "HostFlowSend": ("echo",),
}


def replay(tree, cache):
    sources = {
        name: (real.HERE / (name + ".lean")).read_text(encoding="utf-8")
        for name in (*MODULES, "HostLiveInputs", "HostReadyInputs")
    }
    parents = machine.closure(
        {**data_package.sources(), **real.host_sources(), **sources},
        [*ROOTS, "HostReadyInputs"],
    )
    real.require(sources.keys() <= parents.keys(), "detached host proof")
    machine.load_dependencies(tree, [cache], {n: s for n, s in parents.items() if n not in sources})
    machine.replay(tree, sources, 2)
    targets = ["Makoto.S1." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(MODULES), targets, list(ROOTS))
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")


def check(args):
    args.inputs = args.questions / "inputs"
    data = {n: data_subset.inventory(n, args) for n in RELEASES}
    tree = args.work.resolve()
    tree.mkdir()
    replay(tree, (args.questions / "lean").resolve())
    paths = {}
    for name, (core, *_) in data.items():
        paths[name] = tree / (name + ".json")
        paths[name].write_bytes(core)
    for name, names in PROBES.items():
        probe = real.HERE / (name + ".lean")
        lines = machine.execute(tree, ["--run", probe, *(paths[n] for n in names)])
        real.require(len(lines) == len(names), f"incomplete {name} run")
        print(*lines, sep="\n")
    probe = real.HERE / "HostStaticFlowProbe.lean"
    lines = machine.execute(tree, ["--run", probe, *(paths[n] for n in RELEASES)])
    bodies = sum(len(record[2]) for record in data.values())
    real.require(
        len(lines) == bodies + len(RELEASES) + 1
        and sum(s.startswith("pass ") for s in lines) == 11
        and sum(s.startswith("refuse ") for s in lines) == bodies - 11,
        "changed function coverage",
    )
    print(*lines, sep="\n")
    probe = real.HERE / "HostStackProbe.lean"
    lines = machine.execute(tree, ["--run", probe, *(paths[n] for n in RELEASES)])
    real.require(
        len(lines) == bodies + len(RELEASES) + 8
        and sum(s.startswith("pass ") for s in lines) == 19
        and sum(s.startswith("refuse ") for s in lines) == bodies - 19
        and sum(s.startswith("direct ") for s in lines) == 8,
        "changed call coverage",
    )
    print(*lines, sep="\n")
    for name, packages, count in (
        ("HostStackInvoke", ("gate", "files"), 1),
        ("HostConsoleGate", ("gate",), 3),
    ):
        probe = real.HERE / (name + ".lean")
        lines = machine.execute(tree, ["--run", probe, *(paths[n] for n in packages)])
        real.require(len(lines) == count, f"incomplete {name} run")
        print(*lines, sep="\n")
    for name, record in data.items():
        real.require(
            paths[name].read_bytes() == record[0] and record == data_subset.inventory(name, args),
            f"{name}: changed release inputs",
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--questions", type=Path, required=True, help="trusted real_goals.py Windows host run")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    check(parser.parse_args())

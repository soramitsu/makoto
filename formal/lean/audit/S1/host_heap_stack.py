"""Replay mixed allocation progress across ordinary stack frames."""

import argparse
from pathlib import Path

import host_box
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOTS = ["HostHeapCallWhole", "HostHeapVecFresh", "HostFlowBytes", "HostHeapAcrossEntry",
         "HostHeapSeriesPackage", "HostHeapVecConditions", "HostHeapVecPackage", "HostHeapLarger"]
TARGETS = {
    "HostLive.StaticFlow": ("initialized", "preparedFrame", "entered", "declaredReturn", "returnStep", "fromSelection"),
    "HostReserve.StaticBox": (
        "progress", "roundTrip", "tailChecked", "checked", "nextOp", "driveCall",
        "lastStep", "finishTail", "total", "certified",
    ),
    "HostReserve.StaticBox.Series": (
        "costs", "continueAt", "run", "measured", "shallow", "total", "certified", "generate",
        "goals", "certifiedTable", "fromBytes",
    ),
    "HostReserve.StaticBox.Across": (
        "Trace.refused", "owners", "Trace.atIndex", "thenDo", "allocate", "invoke",
        "ordinary", "body", "checkedEdge", "scanned", "fromBytes",
    ),
    "Raw.Full.StepBudget": ("available", "same", "compare"),
    "HostReserve.VC.Bound": ("restrict", "below", "cover", "increase", "above", "sufficient"),
    "HostReserve.Stack": ("proceed", "nested"),
    "HostReserve.StaticVec.Line": (
        "edgeCases", "dropStep", "continueAt", "run", "generated", "cover", "goals", "table", "fromBytes",
    ),
    "HostReserve.StaticVec": (
        "progress", "storageKept", "driveReserve", "buildStep", "moveStep", "driveFresh",
        "projection", "vectorAt", "reserveEvery", "external",
        "generate", "returns", "verified", "precise", "original", "fromBytes",
    ),
}
PROBES = (
    ("HostHeap", "heapchecks", "HostHeapStaticProbe",
     "heap static 6->5 caller+callee 5 inputs 20 paths 12 mutations depth+stock 20 byte runs 60 limits"),
    ("HostHeapChain", "callchain", "HostHeapSeriesProbe",
     "Series, 80 paths, 160 complete runs, 240 short budgets and 9 edits refused"),
    ("HostHeapChain", "callchain", "HostHeapSeriesPackageProbe",
     "Chain package, 4 bodies, 288 budget checks, 12 edits and 2 byte changes rejected"),
    ("HostHeapAcross", "deepchain", "HostHeapAcrossProbe",
     "Deep calls, 160 paths, 320 runs, 1280 nested draw checks, 480 short budgets and 10 edits refused"),
    ("HostReserve", "mixedreserve", "HostHeapVecExternalProbe",
     "External vectors, 10 reserve returns, 2 nested projections, 7 invalid inputs rejected"),
    ("HostHeapVecPackage", "vchain", "HostHeapVecPackageProbe",
     "Vector package, 4 bodies, 8 returns, 16 resource cutoffs, 5 rejected mutations"),
    ("HostReserve", "mixedreserve", "HostHeapVecConditionsProbe",
     "Vector contract, 32 budget combinations, 2 incorrect posts and 4 entry controls rejected"),
    ("HostReserve", "mixedreserve", "HostHeapStaticVecProbe",
     "Static reserve, 10 exclusive calls and returns, 10 stock limits, 8 edits rejected"),
    ("HostReserve", "mixedreserve", "HostHeapVecFreshProbe",
     "Static vector creation, 2 constructor and move traces, 2 reserve answers, 4 edits rejected"),
)


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    sources = {}
    for root in ROOTS:
        sources.update(host_reserve.sources(root))
    prior = machine.closure(sources, [
        "HostReturnValue", "HostStackReturn", "HostStackCall", "HostFlowBranch", "HostStackConsole",
        "HostFlowAssign", "HostStackFixed", "HostFlowSelection", "HostFlowDrive", "DataBytes",
        "HostHeapContracts", "HostFlowState", "DataStaticRun", "HostReserveRun", "HostRandomReady",
    ])
    machine.load_dependencies(tree, [args.proof.resolve()], prior)
    pending = {key: text for key, text in sources.items() if key not in prior}
    machine.replay(tree, pending, args.jobs)
    targets = ["Makoto.S1." + scope + "." + name for scope, names in TARGETS.items() for name in names]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, ROOTS)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    host_box.prepare_core_stack()
    cores = {}
    for module, name, probe, expected in PROBES:
        if module not in cores:
            core = host_box.sample(tree, args.compiler.resolve(strict=True), module, name)
            cores[module] = (core, core.read_bytes())
        core, raw = cores[module]
        output = machine.execute(tree, ["--run", real.HERE / (probe + ".lean"), core])
        real.require(output == [expected] and core.read_bytes() == raw,
                     f"unexpected {module} stack result {output!r}")
        print(*output, sep="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new disposable proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--compiler", type=Path, required=True, help="makotoc executable")
    parser.add_argument("--proof", type=Path, required=True, help="trusted host_reserve.py files output")
    check(parser.parse_args())

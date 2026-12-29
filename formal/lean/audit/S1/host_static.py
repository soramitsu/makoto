"""Replay static progress for Windows host sites, function bodies and calls."""

import argparse
from concurrent.futures import ThreadPoolExecutor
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
    "HostStackFixed",
    "HostFlowStatement",
    "HostFlowAdvance",
    "HostFlowBytes",
    "HostDepthScan",
    "HostDepthAction",
    "HostDepthStep",
    "HostFlowCeiling",
    "HostConditions",
    "HostConditionStep",
    "HostConditionProof",
    "HostConditionFunction",
    "HostInvariant",
    "HostConditionPackage",
    "HostPrefix",
    "HostPrefixBounds",
    "HostPrefixCheck",
    "HostPrefixReturn",
    "HostPrefixRun",
    "HostPrefixBytes",
    "HostPrefixWindow",
    "HostPrefixSpec",
    "HostPrefixProof",
    "HostFlowDuties",
    "HostFlowContracts",
    "HostFlowWrapper",
    "HostFlowPrefix",
    "HostFlowGoals",
    "HostWindowRows",
    "HostFlowPositions",
    "HostFlowOrdinary",
    "HostFlowLocal",
    "HostFlowConsole",
    "HostFlowKept",
    "HostLocalRules",
    "HostFlowTiming",
    "HostArmAction",
    "HostArmSuffix",
    "HostPending",
    "HostPendingHead",
    "HostArmJoin",
    "HostFlowResume",
    "HostCaseTiming",
    "HostSwitchAction",
    "HostSwitchJoin",
    "HostGuardRows",
    "HostFlowSequence",
    "HostBorrow",
    "HostLoanInput",
    "HostLoanReply",
    "HostLoanJoin",
    "HostLeafLogic",
    "HostLeafRun",
    "HostDirectAction",
    "HostDirectStep",
    "HostLoopAction",
    "HostLoopJoin",
    "HostLoopRank",
    "HostLoopTiming",
    "HostLoopLive",
    "HostLoopContracts",
    "HostSendTerms",
    "HostSendProof",
    "HostSendRows",
    "HostSendLoop",
)
ROOTS = (
    "HostSendLoop",
    "HostBorrow",
    "HostLoanJoin",
    "HostDirectStep",
    "HostGuardRows",
    "HostRandomModel",
    "HostTicketTypesCases",
    "HostStaticWP",
    "HostStaticSequence",
    "HostFlowPrefix",
    "HostWindowRows",
    "HostFlowSequence",
)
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
    "HostLive.StaticSite.instructionFixed",
    "HostLive.StaticSite.assignFixed",
    "HostLive.StaticSite.writtenFixed",
    "HostLive.StaticFlow.restored",
    "HostLive.StaticFlow.consoleBytes",
    "HostLive.StaticFlow.readyConsoleAgreement",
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
    "HostLive.StaticFlow.larger",
    "HostLive.StaticFlow.depthAbort",
    "HostLive.StaticFlow.onlyStepLimit",
    "HostLive.StaticFlow.boundedEntry",
    "HostLive.StaticFlow.discharge",
    "HostLive.StaticFlow.condition",
    "HostLive.StaticFlow.selectionSound",
    "HostLive.StaticFlow.packageSound",
    "HostLive.StaticFlow.Wrapper.checks",
    "HostLive.StaticFlow.Wrapper.satisfiesFromBytes",
    "HostLive.StaticFlow.Wrapper.consequence",
    "HostLive.StaticFlow.Prefix.admissible",
    "HostLive.StaticFlow.Prefix.decoded",
    "HostLive.StaticFlow.Prefix.fromBytes",
    "HostLive.StaticFlow.Wrapper.initialRows",
    "HostLive.StaticFlow.Wrapper.nextRows",
    "HostLive.StaticFlow.Wrapper.finish",
    "HostLive.StaticFlow.Wrapper.finishAny",
    "HostLive.StaticFlow.Sequence.ordinary",
    "HostLive.StaticFlow.Sequence.plainGoal",
    "HostLive.StaticFlow.Sequence.ordinaryStep",
    "HostLive.StaticFlow.Sequence.consoleJoin", "HostLive.StaticFlow.Sequence.consoleStep",
    "HostLive.StaticFlow.Sequence.keptOnReturn",
    "HostLive.StaticFlow.Sequence.returnAction",
    "HostLive.StaticFlow.LocalRules.counted",
    "HostLive.StaticFlow.LocalRules.valid",
    "HostLive.StaticFlow.Sequence.localFacts",
    "HostLive.StaticFlow.Sequence.smaller",
    "HostLive.StaticFlow.Sequence.choose",
    "HostLive.StaticFlow.Sequence.branchAction",
    "HostLive.StaticFlow.Wrapper.armRows",
    "HostLive.StaticFlow.Wrapper.armSuffix",
    "HostLive.StaticFlow.LocalRules.constantValid",
    "HostLive.StaticFlow.Wrapper.Pending.leave",
    "HostLive.StaticFlow.Wrapper.initialPending",
    "HostLive.StaticFlow.Wrapper.Pending.headStep",
    "HostLive.StaticFlow.Wrapper.armJoin",
    "HostLive.StaticFlow.Sequence.needed",
    "HostLive.StaticFlow.Sequence.hostTail",
    "HostLive.StaticFlow.Sequence.popped",
    "HostLive.StaticFlow.Wrapper.switchJoin",
    "HostLive.StaticFlow.Sequence.switchAction",
    "HostLive.StaticFlow.Sequence.switchDispatch",
    "HostLive.StaticFlow.Sequence.checkedCase",
    "HostLive.StaticFlow.Sequence.caseTime",
    "HostLive.StaticFlow.GuardRows.interval",
    "HostLive.StaticFlow.GuardRows.valid",
    "HostLive.StaticFlow.GuardRows.checked",
    "HostLive.StaticFlow.Sequence.single",
    "HostLive.StaticFlow.Sequence.borrowed",
    "Raw.Full.HostQuestions.rangeInput",
    "Raw.Full.HostQuestions.loanReply",
    "HostLive.StaticFlow.Wrapper.rangeCall",
    "HostLive.StaticFlow.Sequence.leafStart",
    "HostLive.StaticFlow.Sequence.directAction",
    "HostLive.StaticFlow.Sequence.directStep",
    "HostLive.StaticFlow.Sequence.childStep",
    "HostLive.StaticFlow.Wrapper.loopPlan",
    "HostLive.StaticFlow.Wrapper.loopJoin",
    "HostLive.StaticFlow.Wrapper.loopRank",
    "HostLive.StaticFlow.Sequence.loopEnter",
    "HostLive.StaticFlow.Sequence.loopTop",
    "HostLive.StaticFlow.Sequence.loopGuard",
    "HostLive.StaticFlow.Sequence.loopBack",
    "HostLive.StaticFlow.Sequence.popWindow",
    "HostLive.StaticFlow.Repeat.backCost",
    "HostLive.StaticFlow.Repeat.checks",
    "HostLive.StaticFlow.Repeat.allGoalsCorrect",
    "HostLive.StaticFlow.SendRows.valid",
    "HostLive.StaticFlow.SendRows.checked",
    "HostLive.StaticFlow.SendRows.certified",
    "HostLive.StaticFlow.Sequence.checks",
    "HostLive.StaticFlow.Sequence.allGoalsCorrect",
    "HostLive.StaticFlow.Sequence.allObservations",
    "HostLive.StaticFlow.Sequence.certified",
    "HostLive.StaticFlow.Wrapper.walked",
    "HostLive.StaticFlow.Wrapper.matchesGenerator",
    "HostLive.StaticFlow.Wrapper.allGoalsCorrect",
    "HostLive.StaticFlow.Wrapper.allObservations",
    "HostLive.StaticFlow.WindowRows.valid",
    "HostLive.StaticFlow.WindowRows.certified",
    "HostLive.StaticFlow.WindowRows.checked",
)
RELEASES = ("gate", "files", "echo", "tls", "crypto")
PROBES = {
    "HostRandomProbe": ("gate",),
    "HostScalarReadyProbe": ("files", "echo", "tls", "gate", "crypto"),
    "HostReadProbe": RELEASES,
    "HostRangeProbe": ("tls",),
    "HostStaticProbe": RELEASES,
    "HostFlowInvoke": ("crypto",),
    "HostWrapperProbe": ("crypto",),
    "HostWindowProbe": ("crypto",),
    "HostSequenceProbe": ("crypto",),
    "HostLocalProbe": ("crypto",),
    "HostArmProbe": ("crypto",),
    "HostJoinProbe": ("crypto",),
    "HostSwitchProbe": ("crypto",),
    "HostGuardProbe": ("echo",),
    "HostLoanProbe": ("echo",),
    "HostSendProbe": ("echo",),
    "HostLoopRankProbe": ("echo",),
    "HostPrefixProbe": ("crypto",),
    "HostFlowSend": ("echo",),
    "HostLoanInvoke": ("echo", "tls"),
    "HostConsoleReadyProbe": RELEASES,
}
FLOWS = {
    "HostStaticFlowProbe": (11, 0),
    "HostStackProbe": (29, 20),
}
SUMMARIES = {
    "HostDepthSelectionProbe": (RELEASES, 30),
    "HostStackInvoke": (("gate", "files"), 1),
    "HostConsoleGate": (("gate",), 3),
    "HostConsoleProbe": (("files", "tls", "crypto"), 1),
}


def replay(tree, cache, jobs):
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
    machine.replay(tree, sources, jobs)
    targets = ["Makoto.S1." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(MODULES), targets, list(ROOTS))
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")


def check(args):
    args.inputs = args.questions / "inputs"
    data = {n: data_subset.inventory(n, args) for n in RELEASES}
    tree = args.work.resolve()
    tree.mkdir()
    replay(tree, (args.questions / "lean").resolve(), args.jobs)
    paths = {}
    for name, (core, *_) in data.items():
        paths[name] = tree / (name + ".json")
        paths[name].write_bytes(core)
    bodies = sum(len(record[2]) for record in data.values())

    def exercise(name):
        probe = real.HERE / (name + ".lean")
        if name in SUMMARIES:
            names, expected = SUMMARIES[name]
        elif name in FLOWS:
            accepted, calls = FLOWS[name]
            names = RELEASES
            expected = bodies + len(names) + (1 if name == "HostStaticFlowProbe" else calls)
        else:
            names = PROBES[name]
            expected = len(names)
        lines = machine.execute(tree, ["--run", probe, *(paths[n] for n in names)])
        real.require(len(lines) == expected, f"incomplete {name} run")
        if name in FLOWS:
            real.require(
                sum(s.startswith("pass ") for s in lines) == accepted
                and sum(s.startswith("refuse ") for s in lines) == bodies - accepted
                and sum(s.startswith("direct ") for s in lines) == calls,
                f"changed {name} coverage",
            )
        return lines

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for lines in pool.map(exercise, [*PROBES, *FLOWS, *SUMMARIES]):
            print(*lines, sep="\n")
    for name, record in data.items():
        real.require(
            paths[name].read_bytes() == record[0] and record == data_subset.inventory(name, args),
            f"{name}: changed release inputs",
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, help="parallel Lean workers")
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--questions", type=Path, required=True, help="trusted real_goals.py Windows host run")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    check(parser.parse_args())

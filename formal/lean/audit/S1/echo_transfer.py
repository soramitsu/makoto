"""Replay local handle moves and scheduler rights on the reviewed Echo Core."""

import argparse
from pathlib import Path

import data_package
import data_subset
import real_goals as real

machine = data_subset.machine
MODULES = [
    "HostWriteSet",
    "SharedValues",
    "Sync",
    "Instructions",
    "Stacks",
    "Generator",
    "Tasks",
    "SharedCells",
    "TaskRights",
    "EchoSharedEntry",
    "EchoSharedValues",
    "EchoSharedLoop",
    "EchoSharedPool",
    "TaskRegistry",
    "EchoSharedTask",
    "EchoSharedRun",
    "EchoSharedCore",
    "HeapRecords",
    "EchoLockCore",
    "EchoLockTasks",
    "EchoLock",
    "EchoAtomicCore",
    "AtomicWords",
    "EchoFixedBytes",
    "EchoFixedStep",
    "EchoFixedControl",
    "EchoFixedSlots",
    "EchoClosure",
    "HostClosure",
    "EchoSpawn",
    "HostSpawn",
    "HostDetach",
    "EchoSpawnStart",
    "EchoDetach",
    "Switch",
    "EchoAllocationSwitch",
    "EchoTransfer",
]
ROOTS = ("EchoTransfer",)
TARGETS = [
    "HostLive.FixedSlots.localSame",
    "HostLive.FixedSlots.hostSame",
    "HostLive.FixedSlots.setup",
    "HostLive.FixedSlots.advance",
    "HostLive.FixedSlots.accounted",
    "HostLive.FixedSlots.fromBytes",
    "HostLive.Closure.verified",
    "HostLive.Closure.linear",
    "HostLive.EchoClosure.forward",
    "HostLive.EchoClosure.start",
    "HostLive.EchoClosure.fromBytes",
    "HostSpawn.linear",
    "HostSpawn.preserved",
    "EchoSpawn.window",
    "EchoSpawn.resumed",
    "EchoSpawn.scheduled",
    "EchoSpawn.fromBytes",
    "EchoSpawn.located",
    "EchoSpawn.callerStep",
    "EchoSpawn.handoff",
    "HostDetach.specified",
    "HostDetach.once",
    "HostDetach.released",
    "EchoDetach.converted",
    "EchoDetach.declined",
    "EchoDetach.launched",
    "EchoDetach.routed",
    "EchoDetach.detached",
    "EchoDetach.scheduled",
    "EchoShared.Allocation.stageOk",
    "EchoShared.Allocation.agrees",
    "EchoShared.Allocation.fromBytes",
    "EchoTransfer.noCollision",
    "EchoTransfer.keep",
    "EchoTransfer.one",
    "EchoTransfer.visits",
    "EchoTransfer.service",
    "EchoTransfer.cleanup",
    "EchoTransfer.fromBytes",
    "EchoTransfer.initial",
    "EchoTransfer.setup",
]
PROBES = {
    "EchoFixedSlotsProbe": "Echo service 2 shared roots, 3 control traces, 2 drop orders, 25 rejections",
    "EchoClosureProbe": "Echo 14 -> 7, 2 copies and 2 moves, 23 relay rejections, 1 missing cleanup rejected",
    "EchoAllocationSwitchProbe": "Echo allocation 4 reply combinations, 10 code and 11 frame rejections",
    "EchoDetachProbe": "Echo detach 6 workers and 6 refusals, 60 frame, 6 rights and 18 Core rejections",
    "EchoTransferProbe": "Echo transfer 8 visits, 5 workers, 3 refusals, 2 drops and 8 invalid visits",
    "EchoSpawnProbe": [
        "Echo spawn resumes at site 55 with both switch decisions and enters service 7 from closure 14",
        "Echo spawn at 10/54, 6 launches and 6 refusals, 120 input and 20 Core mutations refused",
    ],
}


def replay(tree, cache, jobs):
    sources = {
        name: (real.HERE / (name + ".lean")).read_text(encoding="utf-8")
        for name in (*MODULES, "HostReadyInputs", "HostLiveInputs")
    }
    used = machine.closure(
        {**data_package.sources(), **real.host_sources(), **sources},
        [*ROOTS, "HostReadyInputs"],
    )
    real.require(sources.keys() <= used.keys(), "detached transfer proof")
    parents = {name: text for name, text in used.items() if name not in sources}
    machine.load_dependencies(tree, [cache], parents)
    machine.replay(tree, sources, jobs)
    targets = ["Makoto.S1." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(MODULES, targets, list(ROOTS))
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")


def check(args):
    args.inputs = args.questions / "inputs"
    record = data_subset.inventory("echo", args)
    tree = args.work.resolve()
    tree.mkdir()
    replay(tree, (args.questions / "lean").resolve(), args.jobs)
    path = tree / "echo.json"
    path.write_bytes(record[0])
    for name, expected in PROBES.items():
        result = machine.execute(tree, ["--run", real.HERE / (name + ".lean"), path])
        real.require(
            result == (expected if isinstance(expected, list) else [expected]),
            f"{name} changed: {result!r}",
        )
        print(*result, sep="\n")
    real.require(
        path.read_bytes() == record[0]
        and record == data_subset.inventory("echo", args),
        "changed Echo release inputs",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, help="parallel Lean workers")
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument(
        "--questions", type=Path, required=True, help="Windows host comparison"
    )
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    check(parser.parse_args())

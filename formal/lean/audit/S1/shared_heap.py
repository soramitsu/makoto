"""Replay the ownership and reply proofs for Shared allocation and cloning."""

import argparse
from pathlib import Path

import host_box
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOTS = ["SharedHeapPrepared", "SharedHeapProjection", "SharedHeapSpawn", "SharedHeapForward"]
TARGETS = (
    "selected", "Good.grow", "allocated", "refusal", "short", "exposed", "cloned", "dropped",
    "moved", "Kept.trans", "keptAlloc", "effectKept", "chooseKept", "sequenceKept", "contract",
    "observedClone", "Example.walkKept", "Example.outcomes", "Example.certified", "Example.prepared",
    "activeCount", "Balance.trans", "Balance.frame", "Balance.reorder", "allocateBalance",
    "cloneBalance", "bindBalance", "moveBalance", "releaseBalance", "dropPending",
    "Frames.pushed", "Frames.resumed", "Schedule.preserve", "Schedule.retiredLast",
    "Schedule.interleaved", "Schedule.advance", "Schedule.spawned", "Schedule.declined",
    "Schedule.capture", "Schedule.finished", "Schedule.joined", "Schedule.bundleFork",
    "Schedule.liftFire", "Schedule.liftStep", "Schedule.liftTrace", "Schedule.replay_iff",
    "Schedule.Checked.correct", "Schedule.Checked.bounded", "Schedule.Forward.accepted",
    "Schedule.Forward.allOrders", "Schedule.Forward.prefixAligned",
    "Schedule.forkOne", "Schedule.stackStep",
)
EXPECTED = "shared heap 5 10 paths reverse drops empty-stock refusal 15 controls trailing byte"


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    sources = {}
    for root in ROOTS:
        sources.update(host_reserve.sources(root))
    prior = machine.closure(sources, [
        "DataBoxOracleOwners", "DataCallConserve", "DataBytes", "Soundness", "Values",
    ])
    machine.load_dependencies(tree, [args.proof.resolve()], prior)
    pending = {name: source for name, source in sources.items() if name not in prior}
    machine.replay(tree, pending, args.jobs)
    targets = ["Makoto.S1.Raw.Full.SharedHeap." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, ROOTS)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    core = host_box.sample(tree, args.compiler.resolve(strict=True), "SharedHeap", "sharedheap")
    raw = core.read_bytes()
    output = machine.execute(tree, ["--run", real.HERE / "SharedHeapProbe.lean", core])
    real.require(output == [EXPECTED] and core.read_bytes() == raw,
                 f"unexpected Shared heap result {output!r}")
    print(*output, sep="\n")
    tasks = machine.execute(tree, ["--run", real.HERE / "SharedHeapTaskProbe.lean"])
    real.require(tasks == [
        "shared tasks 24 release orders 96 double releases refused rollback finish join and 2 count controls"
    ], f"unexpected reference-count results {tasks!r}")
    print(*tasks, sep="\n")
    forward = machine.execute(tree, ["--run", real.HERE / "SharedHeapForwardProbe.lean"])
    real.require(forward == [
        "Shared forwarding, 135 paths, 1188 steps before exit, 360 transfers and joins"
    ], f"unexpected nested worker results {forward!r}")
    print(*forward, sep="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new disposable proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--compiler", type=Path, required=True, help="makotoc executable")
    parser.add_argument("--proof", type=Path, required=True, help="trusted host_heap_stack.py output")
    check(parser.parse_args())

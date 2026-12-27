"""Replay mixed allocation progress across ordinary stack frames."""

import argparse
from pathlib import Path

import host_box
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOTS = ["HostHeapCallWhole", "HostHeapStaticVecDrive", "HostFlowBytes"]
TARGETS = {
    "HostLive.StaticFlow": ("initialized", "preparedFrame", "entered", "declaredReturn", "returnStep", "fromSelection"),
    "HostReserve.StaticBox": (
        "progress", "roundTrip", "tailChecked", "checked", "nextOp", "driveCall",
        "lastStep", "finishTail", "total", "certified",
    ),
    "HostReserve.Stack": ("proceed", "nested"),
    "HostReserve.StaticVec": ("progress", "storageKept", "driveReserve"),
}
PROBES = (
    ("HostHeap", "heapchecks", "HostHeapStaticProbe",
     "heap static 6->5 caller+callee 5 inputs 20 paths 12 mutations depth+stock 20 byte runs 60 limits"),
    ("HostReserve", "mixedreserve", "HostHeapStaticVecProbe",
     "Static reserve, 10 exclusive calls and returns, 10 stock limits, 8 edits rejected"),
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
        "HostFlowState", "DataStaticRun", "HostReserveRun", "HostRandomReady",
    ])
    machine.load_dependencies(tree, [args.proof.resolve()], prior)
    pending = {key: text for key, text in sources.items() if key not in prior}
    machine.replay(tree, pending, args.jobs)
    targets = ["Makoto.S1." + scope + "." + name for scope, names in TARGETS.items() for name in names]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, ROOTS)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    for module, name, probe, expected in PROBES:
        core = host_box.sample(tree, args.compiler.resolve(strict=True), module, name)
        raw = core.read_bytes()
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

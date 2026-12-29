"""Replay the checked SharedTryNew and SharedClone alias scopes."""

import argparse
from pathlib import Path

import host_box
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOT = "HostHeapAliasContract"
TARGETS = (
    "view", "progress", "validStep", "precede", "ordinary", "pop", "leave",
    "selected", "prepared", "fresh", "arm", "draw", "branch", "resume",
    "switchRun", "execution", "opening", "verified", "coverage", "fromBytes",
    "peel", "peelNext", "recorded", "observedArm", "checkedTrace", "receipts",
)
EXPECTED = "Shared aliases, 3 routes, 2 drop orders, 900 budgets and 35 edits rejected"


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    sources = host_reserve.sources(ROOT)
    prior = machine.closure(sources, ["HostHeapSharedContract"])
    machine.load_dependencies(tree, [args.proof.resolve()], prior)
    pending = {key: text for key, text in sources.items() if key not in prior}
    machine.replay(tree, pending, args.jobs)
    targets = ["Makoto.S1.HostReserve.Shared.Alias." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    host_box.prepare_core_stack()
    core = host_box.sample(tree, args.compiler.resolve(strict=True), "HostHeapAlias", "aliascall")
    raw = core.read_bytes()
    output = machine.execute(tree, ["--run", real.HERE / "HostHeapAliasProbe.lean", core])
    real.require(output == [EXPECTED] and core.read_bytes() == raw,
                 f"unexpected shared alias result {output!r}")
    print(*output, sep="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new disposable proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--compiler", type=Path, required=True, help="makotoc executable")
    parser.add_argument("--proof", type=Path, required=True, help="trusted host_heap_shared.py output")
    check(parser.parse_args())

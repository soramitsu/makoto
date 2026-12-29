"""Replay the checked SharedTryNew package extension and the ordinary-engine boundary."""

import argparse
from pathlib import Path

import host_box
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOT = "HostHeapSharedContract"
TARGETS = (
    "selection", "prepared", "fresh", "books", "make", "release", "ends", "shaped", "ownership",
    "step0", "step1", "step2", "correct", "execution", "opening", "verified", "coverage", "fromBytes",
    "ordinary", "invalid", "boundary", "reply",
)
EXPECTED = ("Shared wrappers, 4 payload types, 600 budgets, 12 ordinary refusals, "
            "2 ordinary returns and 33 edits rejected")


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    sources = host_reserve.sources(ROOT)
    prior = machine.closure(sources, ["HostHeapAcrossPackage"])
    machine.load_dependencies(tree, [args.proof.resolve()], prior)
    pending = {key: text for key, text in sources.items() if key not in prior}
    machine.replay(tree, pending, args.jobs)
    targets = ["Makoto.S1.HostReserve.Shared." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    host_box.prepare_core_stack()
    core = host_box.sample(tree, args.compiler.resolve(strict=True), "HostHeapShared", "sharecall")
    raw = core.read_bytes()
    output = machine.execute(tree, ["--run", real.HERE / "HostHeapSharedProbe.lean", core])
    real.require(output == [EXPECTED] and core.read_bytes() == raw,
                 f"unexpected shared wrapper result {output!r}")
    print(*output, sep="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new disposable proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--compiler", type=Path, required=True, help="makotoc executable")
    parser.add_argument("--proof", type=Path, required=True, help="trusted host_heap_bounds.py output")
    check(parser.parse_args())

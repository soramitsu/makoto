"""Replay the checked Shared transfers into direct callees."""

import argparse
from pathlib import Path

import host_box
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOT = "HostHeapHandoffEntry"
TARGETS = (
    "account", "valid", "pushed", "restored", "intrinsic", "suspended",
    "validStep", "precede", "advance", "ordinary", "carried", "recipient", "direct",
    "child", "invoke", "pop", "leave", "arm", "selected", "prepared", "draw", "branch",
    "resume", "switchRun", "execution", "opening", "verified", "fromBytes", "success",
)
EXPECTED = "Shared handoffs, 3 callers, 5 direct sites, 600 budgets and 57 edits rejected"


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    sources = host_reserve.sources(ROOT)
    prior = machine.closure(sources, ["HostHeapAliasContract"])
    machine.load_dependencies(tree, [args.proof.resolve()], prior)
    pending = {key: text for key, text in sources.items() if key not in prior}
    machine.replay(tree, pending, args.jobs)
    targets = ["Makoto.S1.HostReserve.Shared.Handoff." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    host_box.prepare_core_stack()
    core = host_box.sample(tree, args.compiler.resolve(strict=True), "HostHeapHandoff", "handoff")
    raw = core.read_bytes()
    output = machine.execute(tree, ["--run", real.HERE / "HostHeapHandoffProbe.lean", core])
    real.require(output == [EXPECTED] and core.read_bytes() == raw,
                 f"unexpected shared handoff result {output!r}")
    print(*output, sep="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new disposable proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--compiler", type=Path, required=True, help="makotoc executable")
    parser.add_argument("--proof", type=Path, required=True, help="trusted host_heap_alias.py output")
    check(parser.parse_args())

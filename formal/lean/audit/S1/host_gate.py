"""Check all Windows Gate bodies, including the retry loop at arbitrary depth."""

import argparse
from pathlib import Path

import data_subset
import real_goals as real
from host_reserve import machine, sources

MODULES = (
    "HostGateCover", "HostGateRows", "HostGateHelpers", "HostGateExamples",
    "HostCapacityControl", "HostCapacityEffect", "HostCapacityDrive", "HostCapacityEntry",
    "HostGateRun", "HostGateReserve", "HostGateWhole",
)
TARGETS = (
    "GateCover.verified", "GateCover.ofTotal", "GateCover.ofSafety", "GateCover.certified",
    "GateCover.Uniform.whole", "GateCover.allGoals", "GateCover.reserve",
    "GateExamples.checked", "GateExamples.Row.meaning", "GateHelpers.checked",
    "GateRows.firstValid", "GateRows.lastValid", "GateRows.replayed", "GateRows.verified",
    "Capacity.sameStep", "Capacity.effect", "Capacity.progressed", "Capacity.transport",
    "Capacity.liftSafety", "GateRun.both", "GateRun.certified",
)
PROBES = {
    "HostGateHelpersProbe": (
        "Gate helpers, 2 generated rows, 1 assertion return, 256 byte comparisons, "
        "514 short budgets and 7 mutations rejected"
    ),
    "HostGateExamplesProbe": (
        "Gate 4 signatures and 4 example questions, rejected 53 table and 16 declaration edits\n"
        "Gate draw 2 rows and entry 0 rows, rejected 27 binder drops, 52 hypothesis drops and 12 other edits"
    ),
    "HostGateCapacityProbe": (
        "Gate capacity, 24 returns after error and zero, 24 short budgets, "
        "24 waiting limits and 12 depth limits with empty and populated stdin"
    ),
}


def check(args):
    args.inputs = args.questions / "inputs"
    record = data_subset.inventory("gate", args)
    tree = args.work.resolve()
    tree.mkdir()
    core = tree / "gate.json"
    core.write_bytes(record[0])
    source = sources("HostGateWhole") | sources("HostReadyInputs")
    real.require(set(MODULES) <= source.keys(), "detached Gate proof")
    prior = {key: text for key, text in source.items() if key not in MODULES}
    machine.load_dependencies(tree, [args.finite.resolve(), args.calls.resolve()], prior)
    machine.replay(tree, {key: source[key] for key in MODULES}, args.jobs)
    targets = ["Makoto.S1.HostLive.StaticFlow." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(MODULES), targets, ["HostGateWhole"])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    for name, expected in PROBES.items():
        output = machine.execute(tree, ["--run", real.HERE / (name + ".lean"), core])
        real.require(output == expected.splitlines(), f"unexpected {name} results {output!r}")
        print(*output, sep="\n")
    real.require(record == data_subset.inventory("gate", args) and core.read_bytes() == record[0],
                 "changed Gate release")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--calls", type=Path, required=True, help="trusted host_tls_calls.py directory")
    parser.add_argument("--finite", type=Path, required=True, help="trusted Files host_reserve.py directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--questions", type=Path, required=True, help="trusted real_goals.py Windows host run")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    check(parser.parse_args())

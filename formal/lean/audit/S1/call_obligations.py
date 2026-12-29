"""Audit call contexts and the cycle check on reviewed Windows Core packages."""

import argparse
from pathlib import Path

import data_subset as subset

machine = subset.machine
real = subset.real
MODULES = (
    "HeapRecords",
    "HeapEval",
    "HeapProof",
    "DataCallAsk",
    "DataCallBytes",
    "DataCallSeparation",
    "DataCallClauses",
    "DataCallContexts",
    "ValidatorBridgeDFS",
    "ValidatorBridge",
    "ValidatorBridgeLevel",
    "ValidatorBridgePackage",
    "ValidatorBridgeCases",
    "ValidatorBridgeStack",
    "ValidatorBridgeStackPackage",
)
ROOTS = ["DataCallContexts", "ValidatorBridgeCases", "ValidatorBridgeStackPackage"]
CONCLUSIONS = {
    "Raw.Full.Calls.Separation": "reads iffHolds exactRows sameLayout allowed sound owes obliged fromBytes",
    "ValidatorBridge": (
        "stamped lower cycle_iff order_iff edge_iff includesIn check_iff result totalBytes "
        "complete layered_iff accepted verify_iff correct self mutualCalls independent finished "
        "underBranches underHead underBody spawned locked outside"
    ),
    "ValidatorBridge.Stack": (
        "terminates diagnostic_iff success_iff run_iff finished backEdge package_iff package"
    ),
}
PROBES = {
    "ValidatorBridgeProbe": [
        "Windows function graphs: 15 packages, 202 functions, 162 edges, 161 reverse edges rejected"
    ],
    "DataCallSeparationProbe": [
        "Separation: 730 loan orders, 2 shared overlaps, 5 malformed calls rejected.",
        "Heap clauses: 4 permitted, 5 refused, 2 operations without published records.",
    ],
}


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    new = subset.sources(MODULES)
    probes = subset.sources(PROBES)
    known = {**subset.data_package.sources(), **subset.sources(subset.MODULES)}
    all_sources = {**known, **new, **probes}
    closure = machine.closure(all_sources, [*ROOTS, *probes])
    parents = {n: s for n, s in closure.items() if n in known}
    machine.load_dependencies(tree, [args.checked.resolve()], parents)
    machine.replay(tree, new, args.jobs)
    targets = [
        f"Makoto.S1.{prefix}.{name}"
        for prefix, names in CONCLUSIONS.items()
        for name in names.split()
    ]
    audit = machine.scalar.verified.theorem_audit(list(new), targets, ROOTS)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")

    inputs = {name: subset.inventory(name, args) for name in real.SUITES["windows-release"]}
    paths = []
    for name, (core, *_) in inputs.items():
        path = tree / (name + ".json")
        path.write_bytes(core)
        paths.append(path)
    for name, source in probes.items():
        probe = tree / (name + ".lean")
        probe.write_text(source, encoding="utf-8")
        files = paths if name == "ValidatorBridgeProbe" else []
        observed = machine.execute(tree, ["--run", probe, *files])
        real.require(observed == PROBES[name], f"{name}: unexpected controls {observed!r}")
        print(*observed, sep="\n")
    for (name, record), path in zip(inputs.items(), paths, strict=True):
        real.require(
            path.read_bytes() == record[0] and record == subset.inventory(name, args),
            f"{name}: changed input",
        )
    for name, source in closure.items():
        real.require(
            (tree / machine.loans.proof.file(name)).read_text(encoding="utf-8") == source,
            "changed replay source " + name,
        )
    real.require(subset.sources([*new, *probes]) == {**new, **probes}, "changed audit sources")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--checked", type=Path, required=True, help="output of data_subset.py")
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    check(parser.parse_args())

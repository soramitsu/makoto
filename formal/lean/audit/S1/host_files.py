"""Replay the Files entry and its ordinary comparison on the released program."""

import argparse
from pathlib import Path

import data_subset
import host_static
import real_goals as real

machine = host_static.machine
MODULES = (
    "HostBorrowFlow", "HostLeafBound", "HostTimedChild", "HostTimeAllowance", "HostTimedEdges",
    "HostIntegerEntry", "HostValueJoin", "HostScalarEdge", "HostValueTiming", "HostValueAction",
    "HostTimedValue", "HostValueChecks", "HostFilesRules", "HostFilesRows", "HostFilesRun",
)
TARGETS = (
    "IntegerEntry.integerResult", "Sequence.withEdge", "Wrapper.standardCall", "Wrapper.valueCall",
    "Sequence.valued", "Sequence.valueAction", "Sequence.valueBound", "Sequence.timedValueStep",
    "Sequence.valueChecks", "FilesRows.justified", "FilesRows.checked", "FilesRows.runs", "FilesRows.certified",
)
PROBES = {
    "HostFilesProbe": (
        "Files 6 and 5, 8 + 1 checked rows, 9 false claims, 26 missing premises, "
        "shifted read and changed equality rejected"
    ),
    "HostFilesInvoke": (
        "Files 256 byte arguments, 6 bypasses, 262 exact returns, 524 short budgets, "
        "256 depth limits, 2090 invalid replies rejected"
    ),
}


def check(args):
    args.inputs = args.questions / "inputs"
    record = data_subset.inventory("files", args)
    static = args.static.resolve()
    core = static / "files.json"
    real.require(core.read_bytes() == record[0], "Files Core mismatch")
    source = {
        name: (real.HERE / (name + ".lean")).read_text(encoding="utf-8")
        for name in (*host_static.MODULES, "HostLiveInputs", "HostReadyInputs", *MODULES)
    }
    parents = machine.closure(
        {**host_static.data_package.sources(), **real.host_sources(), **source},
        ["HostFilesRun", "HostReadyInputs"],
    )
    real.require(set(MODULES) <= parents.keys(), "detached Files proof")
    tree = args.work.resolve()
    tree.mkdir()
    machine.load_dependencies(tree, [static], {n: s for n, s in parents.items() if n not in MODULES})
    machine.replay(tree, {name: source[name] for name in MODULES}, args.jobs)
    targets = ["Makoto.S1.HostLive.StaticFlow." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(MODULES), targets, ["HostFilesRun"])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    for name, expected in PROBES.items():
        results = machine.execute(tree, ["--run", real.HERE / (name + ".lean"), core])
        real.require(results == [expected], f"changed {name} results")
        print(*results)
    real.require(record == data_subset.inventory("files", args) and core.read_bytes() == record[0],
                 "changed Files release")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--questions", type=Path, required=True, help="trusted real_goals.py Windows host run")
    parser.add_argument("--static", type=Path, required=True, help="trusted host_static.py proof directory")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    check(parser.parse_args())

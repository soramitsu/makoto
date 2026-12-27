"""Replay call proofs against the same Core and checked host dependencies."""

import argparse
from pathlib import Path

import data_subset
import host_static
import real_goals as real

machine = host_static.machine
COMMON = (
    "HostBorrowFlow", "HostLeafBound", "HostTimedChild", "HostTimeAllowance", "HostTimedEdges",
    "HostIntegerEntry", "HostValueJoin",
)


def replay(args, package, modules, root, goals, probes, *, checked=()):
    args.inputs = args.questions / "inputs"
    record = data_subset.inventory(package, args)
    static = args.static.resolve()
    core = static / (package + ".json")
    real.require(core.read_bytes() == record[0], "host Core mismatch")
    source = {
        name: (real.HERE / (name + ".lean")).read_text(encoding="utf-8")
        for name in (*host_static.MODULES, "HostLiveInputs", "HostReadyInputs", *checked, *modules)
    }
    parents = machine.closure(
        {**host_static.data_package.sources(), **real.host_sources(), **source},
        [root, "HostReadyInputs"],
    )
    real.require(set(modules) <= parents.keys(), "detached host proof")
    tree = args.work.resolve()
    tree.mkdir()
    roots = [args.parent.resolve()] if checked else [static]
    machine.load_dependencies(tree, roots, {n: s for n, s in parents.items() if n not in modules})
    machine.replay(tree, {name: source[name] for name in modules}, args.jobs)
    targets = ["Makoto.S1.HostLive.StaticFlow." + name for name in goals]
    audit = machine.scalar.verified.theorem_audit(list(modules), targets, [root])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    for name, expected in probes.items():
        results = machine.execute(tree, ["--run", real.HERE / (name + ".lean"), core])
        real.require(results == expected.splitlines(), f"changed {name} results")
        print(*results, sep="\n")
    real.require(record == data_subset.inventory(package, args) and core.read_bytes() == record[0],
                 "changed host release")


def arguments(description, *, parent=None):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--questions", type=Path, required=True, help="trusted real_goals.py Windows host run")
    parser.add_argument("--static", type=Path, required=True, help="trusted host_static.py proof directory")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    if parent:
        parser.add_argument("--parent", type=Path, required=True, help=f"trusted {parent} proof directory")
    return parser.parse_args()

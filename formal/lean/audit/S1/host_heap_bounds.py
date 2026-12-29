"""Check allocation budgets across nested calls and an integer postcondition."""

import argparse
from pathlib import Path

import host_box
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOTS = ["HostHeapDepthPackage", "HostHeapKeepPackage", "HostHeapAcrossPackage"]
TARGETS = {
    "HostReserve.VC.Depth": (
        "call", "answer", "serve", "reach", "perform", "branch", "control", "site", "effect", "selectAt",
        "carry", "transfer", "entry", "rectangle", "diagonal", "necessary", "sufficient", "equivalent", "fromBytes",
    ),
    "HostReserve.StaticBox.Keep": ("unmodified", "progress", "run", "source", "generated", "goals", "fromBytes"),
    "HostReserve.StaticBox.Across": ("generate", "goals", "certified"),
}
PROBES = (
    ("HostHeapPost", "contractbox", "HostHeapKeepProbe",
     "Allocation contract, 10 integer returns, 20 cutoffs, 8 clause and 4 body mutations rejected"),
    ("HostHeapAcross", "deepchain", "HostHeapAcrossPackageProbe",
     "Deep package, 5 bodies, 450 budget checks, 20 edits, scan cutoff and 2 byte changes rejected"),
)


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    sources = {}
    for root in ROOTS:
        sources.update(host_reserve.sources(root))
    prior = machine.closure(sources, [
        "HostHeapVecPackage", "HostHeapLarger", "HostConditionFunction", "GateDrivePlain", "HostHeapAcrossEntry",
    ])
    machine.load_dependencies(tree, [args.proof.resolve()], prior)
    pending = {key: text for key, text in sources.items() if key not in prior}
    machine.replay(tree, pending, args.jobs)
    targets = ["Makoto.S1." + scope + "." + name for scope, names in TARGETS.items() for name in names]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, ROOTS)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    host_box.prepare_core_stack()
    cores = {}
    for module, name, probe, expected in PROBES:
        if module not in cores:
            core = host_box.sample(tree, args.compiler.resolve(strict=True), module, name)
            cores[module] = (core, core.read_bytes())
        core, raw = cores[module]
        output = machine.execute(tree, ["--run", real.HERE / (probe + ".lean"), core])
        real.require(output == [expected] and core.read_bytes() == raw,
                     f"unexpected {module} stack result {output!r}")
        print(*output, sep="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new disposable proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--compiler", type=Path, required=True, help="makotoc executable")
    parser.add_argument("--proof", type=Path, required=True, help="trusted host_heap_stack.py output")
    check(parser.parse_args())

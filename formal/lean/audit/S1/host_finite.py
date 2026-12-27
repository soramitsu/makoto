"""Lift finite package verification into the mixed host interpreter."""
import argparse
import json
from pathlib import Path
from zipfile import ZipFile

import data_call
import data_cert as cert
import data_package
import gate_entry
import real_goals as real

MODULES = "HostOrdinary HostFinite HostFiniteFiles HostHeapBridge HostHeapFinite HostFiniteInstances HostHeapDeclarations HostHeapLifting HostHeapContracts".split()


def replay(tree, conditions, checked, heap):
    def read(names):
        return {name: (real.HERE / (name + ".lean")).read_text(encoding="utf-8") for name in names}

    machine = cert.machine
    sources = data_package.sources() | gate_entry.sources()
    modules = read(MODULES)
    roots = [dep for src in modules.values() for dep in machine.scalar.imports(src) if dep not in modules]
    roots.extend(["GateBytesResult", "HeapRecords"])
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name not in sources:
            sources.update(read([name]))
            todo.extend(machine.scalar.imports(sources[name]))
    prior = machine.closure(sources, roots)
    machine.load_dependencies(tree, [conditions.resolve(), checked.resolve(), heap.resolve()], prior)
    machine.replay(tree, modules, 2)
    print(*machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="Windows comparison inputs")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    parser.add_argument("--escape", type=Path, required=True, help="Windows reader escape.json")
    parser.add_argument("--conditions", type=Path, required=True, help="trusted host_conditions.py proof directory")
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    parser.add_argument("--heap", type=Path, required=True, help="trusted host_box.py proof directory")
    args = parser.parse_args()
    paths = {}
    builds = set()
    for name in real.SUITES["windows-release"]:
        path = (args.inputs / (name + ".json")).resolve()
        obs = real.read(path.with_suffix(".ukehi"))
        doc = json.loads(real.released_bytes(name, args), object_pairs_hook=real.unique)
        real.release(name, obs, doc)
        core = path.read_bytes()
        real.require(obs["core"] == cert.identity.tagged("core", core), "different Core " + name)
        builds.add((doc["codegen"]["target"], doc["toolchain"]["build"]))
        paths[name] = path
    real.require(len(builds) == 1, "mixed Windows targets or toolchains")
    sources = data_package.sources()
    with ZipFile(args.reviewed / "octet.zip") as archive:
        data_package.compare(sources, archive)
    data_package.compare_reader(sources, args.escape.read_bytes())
    print("Matched Windows octet and escape inputs.")
    work = args.work.resolve()
    work.mkdir()
    rows = work / "transfer"
    with ZipFile(args.reviewed / "transfer.zip") as archive:
        data_package.transfer_inputs(rows, paths["transfer"].read_bytes(), archive)
    tree = work / "proof"
    tree.mkdir()
    replay(tree, args.conditions, args.checked, args.heap)
    output = cert.machine.execute(tree, ["--run", real.HERE / "HostFiniteProbe.lean", rows, *paths.values()])
    real.require(output == ["transfer 10 20 8 10", "declarations 15 74 36 30 20"],
                 f"unexpected mixed verifier result {output!r}")
    print(*output, sep="\n")


if __name__ == "__main__":
    main()

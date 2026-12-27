"""Check the mixed interpreter's package obligations for the released Windows Gate Core."""
import argparse
import json
from pathlib import Path

import data_call
import data_cert as cert
import data_package
import gate_entry
import real_goals as real

MODULES = "HostDepthScan HostDepthAction HostDepthStep HostDepthCall HostDepthControl HostDepthProof HostDepthScalar HostDepthPackage HostDepthGate".split()


def read_modules(names):
    return {n: (real.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in names}


def replay(tree, bundle, finite):
    sources = data_package.sources()
    sources.update(gate_entry.sources())
    modules = read_modules(MODULES)
    sources.update(modules)
    todo = [d for src in modules.values() for d in cert.machine.scalar.imports(src)]
    while todo:
        name = todo.pop()
        if name not in sources:
            sources.update(read_modules([name]))
            todo.extend(cert.machine.scalar.imports(sources[name]))
    used = cert.machine.closure(sources, ["HostDepthGate"])
    real.require(modules.keys() <= used.keys(), "detached depth module")
    prior = {n: v for n, v in used.items() if n not in modules}
    cert.machine.load_dependencies(tree, [bundle.resolve(), finite.resolve()], prior)
    cert.machine.replay(tree, modules, 2)
    print(*cert.machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="Windows comparison inputs")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--bundle", type=Path, required=True, help="trusted gate_bundle.py proof directory")
    parser.add_argument("--finite", type=Path, required=True, help="trusted host_finite.py proof directory")
    args = parser.parse_args()
    path = (args.inputs / "gate.json").resolve()
    obs = real.read(path.with_suffix(".ukehi"))
    doc = json.loads(real.released_bytes("gate", args), object_pairs_hook=real.unique)
    real.release("gate", obs, doc)
    real.require(obs["core"] == cert.identity.tagged("core", path.read_bytes()), "different Gate Core")
    work = args.work.resolve()
    work.mkdir()
    tree = work / "proof"
    tree.mkdir()
    replay(tree, args.bundle, args.finite)
    result = cert.machine.execute(tree, ["--run", real.HERE / "HostDepthProbe.lean", path])
    real.require(result == ["gate: 4 bodies, 2 examples, depths 2 and 3, 15 negative controls OK"],
                 f"unexpected depth result {result!r}")
    print(*result, sep="\n")


if __name__ == "__main__":
    main()

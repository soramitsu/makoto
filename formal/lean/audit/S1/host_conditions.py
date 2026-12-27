"""Replay the mixed host verification conditions on reviewed Windows releases."""
import argparse
import json
from pathlib import Path

import data_call
import data_cert as cert
import gate_entry
import real_goals as real

MODULES = """HostConditions HostConditionStep HostConditionProof HostInvariant
HostConditionFunction HostConditionCases HostConditionPackage""".split()


def replay(tree, entry, host):
    sources = gate_entry.sources()
    modules = {name: (real.HERE / (name + ".lean")).read_text(encoding="utf-8") for name in MODULES}
    roots = {dep for src in modules.values() for dep in cert.machine.scalar.imports(src)
             if dep not in modules}
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name not in sources:
            sources[name] = (real.HERE / (name + ".lean")).read_text(encoding="utf-8")
            todo.extend(cert.machine.scalar.imports(sources[name]))
    prior = cert.machine.closure(sources, roots)
    cert.machine.load_dependencies(tree, [entry.resolve(), host.resolve()], prior)
    cert.machine.replay(tree, modules, 2)
    print(*cert.machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")


PROBES = {
    "gate": ("GateEntryProbe", "gate: 510 paired entry and draw executions, 6 waiting prefixes, "
             "18 budget boundaries, 5 resource refusals and 12 entry controls OK"),
    "crypto": ("HostPrefixProbe", "crypto: 18 sign_prefix returns and 10 declaration and 10 contract refusals OK"),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="Windows comparison inputs")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    parser.add_argument("--entry", type=Path, required=True, help="trusted gate_entry.py proof directory")
    parser.add_argument("--host", type=Path, required=True, help="trusted windows_host.py proof directory")
    args = parser.parse_args()
    builds = set()
    for name in PROBES:
        path = (args.inputs / (name + ".json")).resolve()
        obs = real.read(path.with_suffix(".ukehi"))
        doc = json.loads(real.released_bytes(name, args), object_pairs_hook=real.unique)
        real.release(name, obs, doc)
        real.require(obs["core"] == cert.identity.tagged("core", path.read_bytes()), "different Core " + name)
        builds.add((doc["codegen"]["target"], doc["toolchain"]["build"]))
    real.require(len(builds) == 1, "mixed Windows targets or toolchains")
    work = args.work.resolve()
    work.mkdir()
    tree = work / "proof"
    tree.mkdir()
    replay(tree, args.entry, args.host)
    for name, (probe, expected) in PROBES.items():
        path = (args.inputs / (name + ".json")).resolve()
        result = cert.machine.execute(tree, ["--run", real.HERE / (probe + ".lean"), path])
        real.require(result == [expected], f"unexpected {name} result {result!r}")
        print(*result, sep="\n")


if __name__ == "__main__":
    main()

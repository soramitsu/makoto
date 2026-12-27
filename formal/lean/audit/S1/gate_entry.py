"""Check Gate's main function and the nested draw in reviewed Windows Core."""
import argparse
import json
from pathlib import Path

import data_call
import data_cert as cert
import data_package
import host_parent
import real_goals as real

MODULES = """GateEntryShape GateEntryState GateEntryOps GateEntrySteps
GateEntryRun GateEntryTop GateEntrySafe GateEntryInner GateEntryReply GateEntryLoop
GateEntryEvery GateEntryLimit GateEntryResult
GateFixedPath GateFixedLoop GateFixedRun GateFixedResult GateFixedCases""".split()


def sources():
    sources = data_package.sources()
    modules = {name: (real.HERE / (name + ".lean")).read_text(encoding="utf-8") for name in MODULES}
    sources.update(modules)
    todo = ["GateFixedCases"]
    used = set()
    while todo:
        name = todo.pop()
        if name in used:
            continue
        used.add(name)
        if name not in sources:
            sources[name] = (real.HERE / (name + ".lean")).read_text(encoding="utf-8")
        todo.extend(cert.machine.scalar.imports(sources[name]))
    real.require(modules.keys() <= used, "detached entry module")
    real.require(set(host_parent.MODULES) <= used, "missing call composition")
    return {name: sources[name] for name in used}


def replay(tree, parent, host, checked):
    used = sources()
    modules = {name: used.pop(name) for name in MODULES}
    cert.machine.load_dependencies(tree, [parent.resolve(), host.resolve(), checked.resolve()], used)
    cert.machine.replay(tree, modules, 2)
    print(*cert.machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="Windows comparison inputs")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--parent", type=Path, required=True, help="trusted host_parent.py proof directory")
    parser.add_argument("--host", type=Path, required=True, help="trusted windows_host.py proof directory")
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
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
    replay(tree, args.parent, args.host, args.checked)
    result = cert.machine.execute(tree, ["--run", real.HERE / "GateEntryProbe.lean", path])
    real.require(result == [
        "gate: 510 paired entry and draw executions, 6 waiting prefixes, 18 budget boundaries, "
        "5 resource refusals and 12 entry controls OK"],
        f"unexpected Gate entry result {result!r}")
    print(*result, sep="\n")


if __name__ == "__main__":
    main()

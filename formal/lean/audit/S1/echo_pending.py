"""Check every running prefix and exit of the Windows Echo completion projection."""
import argparse
import json
from pathlib import Path

import data_call
import data_cert as cert
import data_package
import gate
import real_goals as real

MODULES = "EchoPending EchoPendingStep EchoPendingHistory EchoPendingMachine EchoPendingParent EchoPendingCount EchoPendingDecode EchoPendingExit".split()


def read_modules(names):
    return {n: (real.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in names}


def replay(tree, atomic):
    sources = data_package.sources()
    sources.update(gate.sources(["Stacks"]))
    modules = read_modules(MODULES)
    sources.update(modules)
    todo = [d for src in modules.values() for d in cert.machine.scalar.imports(src)]
    while todo:
        name = todo.pop()
        if name not in sources:
            sources.update(read_modules([name]))
            todo.extend(cert.machine.scalar.imports(sources[name]))
    used = cert.machine.closure(sources, ["EchoPendingExit"])
    real.require(modules.keys() <= used.keys(), "detached pending module")
    prior = {n: v for n, v in used.items() if n not in modules}
    cert.machine.load_dependencies(tree, [atomic.resolve()], prior)
    cert.machine.replay(tree, modules, 2)
    print(*cert.machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="Windows comparison inputs")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--atomic", type=Path, required=True, help="trusted echo_atomic.py proof directory")
    args = parser.parse_args()
    path = (args.inputs / "echo.json").resolve()
    obs = real.read(path.with_suffix(".ukehi"))
    doc = json.loads(real.released_bytes("echo", args), object_pairs_hook=real.unique)
    real.release("echo", obs, doc)
    real.require(obs["core"] == cert.identity.tagged("core", path.read_bytes()), "different Echo Core")
    work = args.work.resolve()
    work.mkdir()
    tree = work / "proof"
    tree.mkdir()
    replay(tree, args.atomic)
    result = cert.machine.execute(tree, ["--run", real.HERE / "EchoPendingProbe.lean", path])
    real.require(result == [
        "19 schedules, 6 stale negative samples",
        "5 saturation and limit checks",
        "21 instruction and declaration edits refused",
    ], f"unexpected service result {result!r}")
    print(*result, sep="\n")


if __name__ == "__main__":
    main()

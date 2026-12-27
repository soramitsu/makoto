"""Check the shared handle paths in the released Windows Echo service."""
import argparse
import json
from pathlib import Path

import data_call
import data_cert as cert
import data_package
import gate
import real_goals as real

MODULES = "TaskRights TaskRegistry SharedCells EchoSharedCore EchoSharedRun EchoSharedTask EchoSharedPool EchoSharedLoop".split()


def read_modules(names):
    return {n: (real.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in names}


def replay(tree, lock, checked):
    sources = data_package.sources()
    sources.update(gate.sources(["Stacks"]))
    sources.update(read_modules(["HeapRecords", "EchoLock", "EchoLockTasks", "EchoLockCore"]))
    modules = read_modules(MODULES)
    used = cert.machine.closure(sources | modules, ["EchoSharedLoop"])
    real.require(modules.keys() <= used.keys(), "detached sharing module")
    prior = {n: v for n, v in used.items() if n not in modules}
    cert.machine.load_dependencies(tree, [lock.resolve(), checked.resolve()], prior)
    cert.machine.replay(tree, modules, 2)
    print(*cert.machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="Windows comparison inputs")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--lock", type=Path, required=True, help="trusted echo_lock.py proof directory")
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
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
    replay(tree, args.lock, args.checked)
    result = cert.machine.execute(tree, ["--run", real.HERE / "EchoSharedProbe.lean", path])
    real.require(result == [
        "echo: 43 intervening sites and 9 footprint controls OK",
        "echo: 12 shared allocation paths, 3 repeated launches and 30 controls OK"],
                 f"unexpected sharing result {result!r}")
    print(*result, sep="\n")


if __name__ == "__main__":
    main()

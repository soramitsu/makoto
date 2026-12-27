"""Replay ordinary and host call composition with a suspended parent."""
import argparse
from pathlib import Path

import data_call
import data_package
import gate

MODULES = "CallNesting CallParent CallParentStep HostParent HostParentReturn HostParentRun".split()


def replay(tree, checked, host):
    package = data_package.sources()
    machine = data_package.cert.machine
    modules = {n: (gate.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in MODULES}
    imported = [d for src in modules.values() for d in machine.scalar.imports(src) if d not in modules]
    sources = {}
    todo = list(imported)
    while todo:
        name = todo.pop()
        if name in package or name in sources:
            continue
        sources[name] = (gate.HERE / (name + ".lean")).read_text(encoding="utf-8")
        todo.extend(machine.scalar.imports(sources[name]))
    prior = machine.closure(package | sources, imported)
    machine.load_dependencies(tree, [host.resolve(), checked.resolve()], prior)
    print(f"Matched {len(prior)} dependency sources.", flush=True)
    machine.replay(tree, modules, 2)
    print(*machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    parser.add_argument("--host", type=Path, required=True, help="trusted windows_host.py proof directory")
    parser.add_argument("--work", type=Path, required=True, help="new disposable directory")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir()
    tree = work / "proof"
    tree.mkdir()
    replay(tree, args.checked, args.host)


if __name__ == "__main__":
    main()

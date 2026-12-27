"""Check direct execution of spawned Core against the projected worker result set."""
import argparse
import json
from pathlib import Path
import subprocess

import data_call
import data_cert as cert
import data_package
import gate
import gate_entry
from host_tasks import read_modules
import production
import real_goals as real
import task_rights

MODULES = """
TaskChains TaskDiscipline TaskStacks TaskProgram TaskExtract TaskOutcomes TaskWorkerBound
HostTaskFork HostTaskLaunch HostTaskOutcomes HostTaskAgreement
""".split()


def replay(tree, tasks, atomic):
    sources = data_package.sources() | gate_entry.sources() | gate.sources(["Stacks"])
    modules = read_modules(MODULES)
    sources.update(modules)
    todo = [d for src in modules.values() for d in cert.machine.scalar.imports(src)]
    while todo:
        name = todo.pop()
        if name not in sources:
            sources.update(read_modules([name]))
            todo.extend(cert.machine.scalar.imports(sources[name]))
    used = cert.machine.closure(sources, ["HostTaskAgreement"])
    real.require(modules.keys() <= used.keys(), "detached fork module")
    prior = {n: v for n, v in used.items() if n not in modules}
    cert.machine.load_dependencies(tree, [tasks.resolve(), atomic.resolve()], prior)
    cert.machine.replay(tree, modules, 2)
    print(*cert.machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")


def fixtures(work):
    exe = production.observer(work, real.HERE / "production.rs", True,
                              extra_crates=("makoto_core", "serde_json"))
    source = (real.HERE / "task/main.mkt").read_bytes()
    cases = [("Worker", source, task_rights.DIGEST)]
    for name, old, new, digest, _ in task_rights.EDITS:
        real.require(source.count(old) == 1, "stale task edit")
        cases.append((name, source.replace(old, new), "sha256:" + digest))
    paths = []
    for name, text, digest in cases:
        folder = work / name
        folder.mkdir()
        (folder / "main.mkt").write_bytes(text)
        (folder / "main.spec.mkt").write_bytes(b"")
        subprocess.run([exe, folder, folder, "--aggregate"], check=True)
        path = folder / "core.json"
        info = json.loads((folder / "inventory.json").read_bytes(), object_pairs_hook=real.unique)
        real.require(info["rules"] == 2 and production.tagged("core", path.read_bytes()) == info["core"] == digest,
                     f"{name}: task Core identity")
        paths.append(path)
    return paths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("work", "tasks", "atomic"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir()
    paths = fixtures(work)
    tree = work / "proof"
    tree.mkdir()
    replay(tree, args.tasks, args.atomic)
    result = cert.machine.execute(tree, ["--run", real.HERE / "HostTaskForkProbe.lean", *paths])
    real.require(result == ["worker: 4 Core inputs, 6 passing budgets, 18 negative controls"],
                 f"unexpected fork result {result!r}")
    print(*result, sep="\n")


if __name__ == "__main__":
    main()

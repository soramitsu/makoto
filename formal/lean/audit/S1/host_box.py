"""Replay the mixed host, call and fallible box and vector engine on a compiled fixture."""
import argparse
from pathlib import Path
import shutil
import subprocess

from data_box_nested import prepare_core_stack
import data_call
import data_package

HERE = Path(__file__).resolve().parent
MODULES = ("HostBoxEngine", "HostBoxRun", "HostBoxEntry", "HostBoxTrial",
           "HostReserve", "HostReserveStep", "HostReserveEngine", "HostReserveRun",
           "HostHeapChoice", "HostHeapLocal", "HostHeapStep", "HostHeapProof", "HostHeapEntry",
           "HostHeapQuiet", "HostHeapCheck", "HostHeapStock", "HostHeapBound",
           "HostHeapCutoff", "HostHeapOnce")
FIXTURES = {
    "HostBox": ("boxmixed", "8 mixed runs and 9 rejection controls passed"),
    "HostReserve": ("mixedreserve", "40 nested and 10 exclusive vector runs, byte entry and 8 refusals passed"),
}
MANIFEST = """[package]
name = "{name}"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
alloc = true
time = true
"""


def sample(work, compiler, module, name):
    folder = work / name
    (folder / "src").mkdir(parents=True)
    source = (HERE / (module + ".mkt")).read_bytes()
    destination = folder / "src/main.mkt"
    destination.write_bytes(source)
    (folder / "Kamotsu.toml").write_text(MANIFEST.format(name=name), encoding="utf-8", newline="\n")
    raw = subprocess.run([compiler, "emit-core", folder], cwd=work, check=True,
                         stdout=subprocess.PIPE).stdout
    if destination.read_bytes() != source:
        raise ValueError("sample changed during compilation")
    path = work / (name + ".json")
    path.write_bytes(raw.removesuffix(b"\r\n").removesuffix(b"\n"))
    return path


def reuse(tree, checked, host):
    """Match the imported proof sources before linking any trusted objects."""
    machine = data_package.cert.machine
    package = data_package.sources()
    live = {}
    todo = ["HostEngine"]
    while todo:
        name = todo.pop()
        if name in live or name in package:
            continue
        source = (data_package.HERE / (name + ".lean")).read_text(encoding="utf-8")
        live[name] = source
        todo.extend(machine.scalar.imports(source))
    prior = machine.closure(package | live, ["HostEngine", "DataBoxOracleOwners"])
    machine.load_dependencies(tree, [checked], {k: prior[k] for k in prior if k not in live})
    machine.load_dependencies(tree, [host], live)
    print(f"Matched {len(prior)} trusted dependency sources.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    parser.add_argument("--host", type=Path, required=True, help="trusted windows_host.py proof directory")
    parser.add_argument("--compiler", type=Path, required=True, help="makotoc executable")
    parser.add_argument("--work", type=Path, required=True, help="new disposable directory")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir()
    compiler = args.compiler.resolve(strict=True)
    machine = data_package.cert.machine
    tree = work / "proof"
    tree.mkdir()
    reuse(tree, args.checked.resolve(), args.host.resolve())
    modules = {name: (HERE / (name + ".lean")).read_text(encoding="utf-8") for name in MODULES}
    machine.replay(tree, modules, 1)
    print(*machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")
    prepare_core_stack()
    cores = {}
    for module, (name, expected) in FIXTURES.items():
        core = sample(work, compiler, module, name)
        cores[module] = core
        observer = module + "Cases.lean"
        shutil.copyfile(HERE / observer, tree / observer)
        observed = machine.execute(tree, ["--run", observer, str(core)])
        if observed != [expected]:
            raise ValueError(f"unexpected {observer} result {observed!r}")
        print(*observed, sep="\n")
    nested = sample(work, compiler, "HostHeap", "heapchecks")
    observer = "HostHeapCases.lean"
    shutil.copyfile(HERE / observer, tree / observer)
    observed = machine.execute(tree, ["--run", observer, str(nested), str(cores["HostReserve"])])
    if observed != [
        "5 nested and 5 vector checks, 27 false postconditions, 4 budget pairs and 10 refusals passed",
        "10 single checks, 60 safety and 30 return replays, 37 false policies, "
        "2 budget pairs and 2 host refusals passed",
    ]:
        raise ValueError(f"unexpected {observer} result {observed!r}")
    print(*observed, sep="\n")


if __name__ == "__main__":
    main()

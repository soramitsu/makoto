"""Check nested box allocations against a fresh compiler fixture and trusted S1 dependencies."""
import argparse
from pathlib import Path
import shutil
import subprocess

import data_call
import data_package

HERE = Path(__file__).resolve().parent
MODULES = ("DataBoxNested", "DataBoxNestedStep", "DataBoxNestedEntry")
OBSERVER = "DataBoxNestedCases.lean"
EXPECTED = ["21 nested runs and 14 rejection controls passed"]
MANIFEST = """[package]
name = "boxnested"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
alloc = true
"""


def sample(work, compiler):
    folder = work / "sample"
    (folder / "src").mkdir(parents=True)
    source = (HERE / "DataBoxNested.mkt").read_bytes()
    destination = folder / "src/main.mkt"
    destination.write_bytes(source)
    (folder / "Kamotsu.toml").write_text(MANIFEST, encoding="utf-8", newline="\n")
    raw = subprocess.run([compiler, "emit-core", folder], cwd=work, check=True,
                         stdout=subprocess.PIPE).stdout
    if destination.read_bytes() != source:
        raise ValueError("sample changed during compilation")
    path = work / "box.json"
    path.write_bytes(raw.removesuffix(b"\r\n").removesuffix(b"\n"))
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    parser.add_argument("--compiler", type=Path, required=True, help="makotoc executable")
    parser.add_argument("--work", type=Path, required=True, help="new disposable directory")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir()
    core = sample(work, args.compiler.resolve(strict=True))
    machine = data_package.cert.machine
    tree = work / "proof"
    tree.mkdir()
    modules = {name: (HERE / (name + ".lean")).read_text(encoding="utf-8") for name in MODULES}
    prior = machine.closure(data_package.sources(), ["DataBoxOracleOwners"])
    machine.load_dependencies(tree, [args.checked.resolve()], prior)
    machine.replay(tree, modules, 1)
    print(*machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")
    shutil.copyfile(HERE / OBSERVER, tree / OBSERVER)
    # Raw.little recurses on the full canonical byte list. The main thread
    # of the Lean interpreter can also be subject to the process stack limit.
    try:
        import resource
    except ImportError:
        pass
    else:
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        wanted = 128 * 1024 * 1024
        if soft != resource.RLIM_INFINITY and soft < wanted:
            limit = wanted if hard == resource.RLIM_INFINITY else min(wanted, hard)
            resource.setrlimit(resource.RLIMIT_STACK, (limit, hard))
    observed = machine.execute(tree, ["--run", OBSERVER, str(core)])
    if observed != EXPECTED:
        raise ValueError(f"unexpected nested observer result {observed!r}")
    print(*observed, sep="\n")


if __name__ == "__main__":
    main()

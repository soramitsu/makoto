"""Build the U32 loan examples with the frozen S0 tools in isolation."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import loan_counter as pinned

HERE = pinned.HERE
CASES = dict(swap=6, mixed=8, ahead=4, branch=3, loop=13, recursion=4, combined=11,
             early=6, jump=7, deep=10, entry=3)


def example(key):
    if key == "entry":
        return "OpenLoansMain.mkt"
    return ("mutable/" if key in ("swap", "mixed", "ahead") else "control/") + key + ".mkt"


def files(root):
    data = {}
    for path in sorted(root.rglob("*")):
        pinned.require(not path.is_symlink(), "linked file")
        if path.is_file():
            data[path.relative_to(root).as_posix()] = pinned.digest(path.read_bytes())
    return data


def inventory(root):
    pinned.require(set(p.name for p in root.iterdir()) == set(CASES), "unexpected releases")
    reports = {}
    for case, count in CASES.items():
        folder = root / case
        pin = pinned.digest(json.dumps(files(folder), sort_keys=True).encode())
        reports[case] = pinned.validate(folder, archive=pin, fixture=example(case), total=count)
    return reports


def produce(out, compiler, observer):
    out.mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        tool = pinned.freeze(compiler, base / "kamotsu", pinned.COMPILER)
        inspect = pinned.freeze(observer, base / "observe", pinned.OBSERVER)
        env = dict(os.environ, PATH=str(base / "empty"), ELAN_HOME=str(base / "absent"),
                   KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
        for case in CASES:
            print("Checking", case, flush=True)
            work = base / case
            folder = out / case
            work.mkdir()
            source = (HERE / example(case)).read_bytes()
            (work / "main.mkt").write_bytes(source)
            (work / "main.spec.mkt").write_bytes(b"")
            subprocess.run([inspect, work, work, "--aggregate"], env=env, check=True)
            pkg = pinned.native.release(work, tool, source, env)
            result = pkg / "target/release"
            folder.mkdir()
            for src, names in ((work, ("main.mkt", "main.spec.mkt", "core.json", "definitions.txt",
                                       "inventory.json", "hosts.json")),
                               (pkg, ("Kamotsu.lock", "Kamotsu.toml")),
                               (result, ("arith", "arith.ofuda"))):
                for f in names:
                    shutil.copyfile(src / f, folder / f)
            shutil.copytree(result / "arith.evidence", folder / "arith.evidence")
        pinned.require(pinned.digest(tool.read_bytes()) == pinned.COMPILER and
                       pinned.digest(inspect.read_bytes()) == pinned.OBSERVER, "changed observer or compiler")
    return inventory(out)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("out", "kamotsu", "observer"):
        cli.add_argument("--" + arg, type=Path, required=True)
    args = cli.parse_args()
    print(json.dumps(produce(args.out, args.kamotsu, args.observer), sort_keys=True))

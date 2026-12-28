"""Stage the OpenLoans, OpenBoxes and Combined samples with the frozen S0 tools."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import corevc_mixed as mixed
import loan_counter as pinned
import production

HERE = pinned.HERE
NATIVE = HERE / "open_cases"
LINEAR = HERE / "render/fixtures/Linear.json"
PLANS = json.loads((NATIVE / "plans.json").read_bytes())
CASES = PLANS["loans"]["cases"]
BOXES = PLANS["boxes"]["cases"]
COMBINED = PLANS["combined"]["cases"]


def driver_digest():
    files = [HERE / "open_loans_release.py", HERE / "loan_counter.py", LINEAR,
             NATIVE / "Kamotsu.toml", NATIVE / "build.sh", NATIVE / "plans.json",
             NATIVE / "controls.json", *NATIVE.glob("*.lean.in"), *(NATIVE / "src").rglob("*.mkt")]
    hashes = {f.relative_to(HERE).as_posix(): pinned.digest(f.read_bytes()) for f in files}
    return pinned.digest(json.dumps(hashes, sort_keys=True).encode())


def sealed_scripts(kind, *, controls=False):
    # Old reports identify their producers by their original source bytes.
    # Check the replacement closure before comparing those historical fields.
    archive = json.loads((NATIVE / "archive.json").read_bytes())
    pinned.require(driver_digest() == archive["driver"], "changed open release driver")
    return {name: digest for name, digest in archive[kind].items() if name.endswith("_controls") == controls}


def observe(mode, kind, *inputs):
    raw = pinned.observe(mode, kind, NATIVE / "plans.json", *inputs, package="open_cases")
    return json.loads(raw)


def plan(kind):
    rows = observe("plan", kind)
    pinned.require([(name, n) for name, n, _ in rows] == list(PLANS[kind]["cases"].items()),
                   "unexpected release plan")
    return rows


def modules(kind, folder, prelude):
    spec = PLANS[kind]
    binding = mixed.identity.binding_proofs((folder / "arith.ofuda").read_bytes(),
        json.loads((folder / "inventory.json").read_bytes()), prelude, spec["boundary"], "formatted_ok")
    return observe("sample", kind, folder, mixed.program(folder).encode(), mixed.release(folder).encode(),
                   mixed.manifest(folder).encode(), binding.encode(), NATIVE / (spec["module"] + ".lean.in"),
                   NATIVE / "Case.lean.in")


def files(root):
    data = {}
    for path in sorted(root.rglob("*")):
        pinned.require(not path.is_symlink(), "linked file")
        if path.is_file():
            data[path.relative_to(root).as_posix()] = pinned.digest(path.read_bytes())
    return data


def inventory(root, kind="loans"):
    rows = plan(kind)
    pinned.require(set(p.name for p in root.iterdir()) == {row[0] for row in rows}, "unexpected releases")
    reports = {}
    for case, count, fixture in rows:
        folder = root / case
        pin = pinned.digest(json.dumps(files(folder), sort_keys=True).encode())
        reports[case] = pinned.validate(folder, archive=pin, fixture=fixture, total=count)
    return reports


def produce(out, compiler, observer, kind="loans"):
    out.mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        tool = pinned.freeze(compiler, base / "kamotsu", pinned.COMPILER)
        inspect = pinned.freeze(observer, base / "observe", pinned.OBSERVER)
        env = dict(os.environ, PATH=str(base / "empty"), ELAN_HOME=str(base / "absent"),
                   KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
        for case, _, fixture in plan(kind):
            print("Checking", case, flush=True)
            work = base / case
            folder = out / case
            work.mkdir()
            source = (HERE / fixture).read_bytes()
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
    return inventory(out, kind)


def negative(compiler, archive, kind):
    pinned.require(kind in ("boxes", "combined"), "missing release controls")
    reports = inventory(archive, kind)
    fixture = LINEAR if kind == "boxes" else NATIVE / "controls.json"
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        tool = pinned.freeze(compiler, base / "kamotsu", pinned.COMPILER)
        env = dict(os.environ, PATH=str(base / "empty"), ELAN_HOME=str(base / "absent"),
                   KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
        for key in reports:
            case = key.title() if kind == "boxes" else key
            work = base / case
            folder = archive / key
            root = work / "target/release"
            root.mkdir(parents=True)
            (work / "src").mkdir()
            for name in ("main.mkt", "main.spec.mkt"):
                shutil.copyfile(folder / name, work / "src" / name)
            for name in ("Kamotsu.toml", "Kamotsu.lock"):
                shutil.copyfile(folder / name, work / name)
            for name in ("arith", "arith.ofuda"):
                shutil.copyfile(folder / name, root / name)
            shutil.copytree(folder / "arith.evidence", root / "arith.evidence")
            edits, invalid = observe("controls", kind, key, folder / "main.mkt", fixture, folder / "inventory.json")
            changes = [(text.encode(), goal) for text, goal in edits]
            rejected = pinned.control_cases(work, tool, changes, work, env)
            for changed, code in invalid:
                production.check_source(tool, changed.encode(), code)
                rejected.append(code)
            print(case, *rejected, flush=True)
        pinned.require(pinned.digest(tool.read_bytes()) == pinned.COMPILER, "changed verifier")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--family", choices=PLANS, default="loans")
    cli.add_argument("--kamotsu", type=Path, required=True)
    cli.add_argument("--observer", type=Path)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--releases", type=Path)
    args = cli.parse_args()
    if args.releases:
        if args.observer or args.family == "loans":
            cli.error("--releases requires boxes or combined and no --observer")
        negative(args.kamotsu, args.releases, args.family)
    else:
        if not args.observer:
            cli.error("--out requires --observer")
        result = produce(args.out, args.kamotsu, args.observer, args.family)
        print(json.dumps(result, sort_keys=True) if args.family == "loans" else result)

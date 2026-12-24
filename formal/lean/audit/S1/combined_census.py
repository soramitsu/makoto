"""Measure additional S1 packages at the same entry point, including unsupported Core."""
import argparse
import json
from pathlib import Path

import combined

check, digest, machine = combined.check, combined.digest, combined.machine
PIN = "7a79d904f6ac09e255a6ba0b8349cb0cea9f3e38e9fb26ab934f6cc9e25c3158"
CONTROL_PIN = "9f01c7b22d720343a9d8f8e1aab21fab43be58d1449bf74a2abdf6da9bce60ce"
FIXTURES = dict(Count=8, Guarded=8, Nested=12)
DISPATCH = {
    "canonical/release": 29, "combined": 24, "nested": 27, "forward/Forward": 3,
    "lengths/samples/Flat": 3, "lengths/samples/Single": 1,
    "lengths/samples/Pair": 3, "lengths/samples/Deep": 3,
}
VM = "CombinedCensusVM.lean"


def inputs(bundle, dispatch):
    rows = {}
    expected = {}
    for root, cases, supported in [(bundle / "mixed/fixtures", FIXTURES, True), (dispatch, DISPATCH, False)]:
        found = {p.parent.relative_to(root).as_posix() for p in root.rglob("core.json")
                 if (p.parent / "arith.ofuda").is_file() and (p.parent / "arith.evidence").is_dir()}
        check(found == set(cases), "unexpected package inventory")
        for name, count in cases.items():
            key = ("fixtures/" if supported else "dispatch/") + name
            folder = root / name
            evidence = sorted((folder / "arith.evidence").iterdir())
            check(len(evidence) == count, "unexpected evidence count")
            files = [folder / "core.json", folder / "arith.ofuda", *evidence]
            rows[key] = {f.relative_to(folder).as_posix(): digest(f.read_bytes()) for f in files}
            result = "true true" if supported else "false false"
            expected[key] = [f"true {result} {count}"]
    scripts = [VM, "combined_controls.py"]
    return dict(vm=expected, packages=rows, scripts={k: digest((machine.HERE / k).read_bytes()) for k in scripts},
                prelude=digest((bundle / "mixed/Count/Prelude.lean").read_bytes()))


def replay(checked, bundle, dispatch, data):
    code = (machine.HERE / VM).read_text()
    prelude = bundle / "mixed/Count/Prelude.lean"
    for key, expected in data["vm"].items():
        kind, name = key.split("/", 1)
        root = (bundle / "mixed/fixtures" if kind == "fixtures" else dispatch) / name
        names = sorted(p.name for p in (root / "arith.evidence").iterdir())
        observed = machine.execute(checked, ["--run", str(machine.HERE / VM), str(root), str(prelude), *names])
        check(observed == expected, f"unexpected verdict for {key}, got {observed}")
        print(key, *observed, flush=True)
    check(code == (machine.HERE / VM).read_text(), "changed VM")
    check(data == inputs(bundle, dispatch), "changed release bytes")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bundle", type=Path, required=True)
    cli.add_argument("--dispatch", type=Path, required=True)
    cli.add_argument("--checked", type=Path, help="object tree from a successful combined.py replay")
    how = cli.add_mutually_exclusive_group(required=True)
    how.add_argument("--archive", type=Path)
    how.add_argument("--out", type=Path)
    args = cli.parse_args()
    bundle, dispatch = args.bundle.resolve(), args.dispatch.resolve()
    data = inputs(bundle, dispatch)
    if args.archive:
        check(not args.checked, "archive comparison takes no objects")
        saved = (args.archive / "census.json").read_bytes()
        check(digest((args.archive / "controls.log").read_bytes()) == CONTROL_PIN, "wrong controls log")
        check(digest(saved) == PIN and json.loads(saved) == data, "wrong census or evidence")
        print("Matched 3 additional scalar releases and 8 exclusions. No Lean execution.")
        return
    check(args.checked is not None, "supply --checked")
    tree = args.checked.resolve()
    report = (tree / "report.json").read_bytes()
    check(digest(report) == combined.PIN, "wrong main report")
    captured = json.loads(report)["inputs"]
    for key, sha in (captured["imports"] | captured["proof"]).items():
        path = tree / machine.loans.proof.file(key)
        check(digest(path.read_bytes()) == sha, "changed parent " + key)
    replay(tree, bundle, dispatch, data)
    raw = combined.scalar.canonical(data)
    check(digest(raw) == PIN, "census changed")
    args.out.write_bytes(raw)
    print(digest(raw))


if __name__ == "__main__":
    main()

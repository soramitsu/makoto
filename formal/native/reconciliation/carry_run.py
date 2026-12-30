#!/usr/bin/env python3
"""Replay a NiuePay release with a frozen tool pair and the native goal checker."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

if __package__:
    from . import verify
else:
    import verify

# verify adds the trusted checkout's reconciliation benchmark directory.
import carry
import count_first
import delta
import grouped
import mixes
import pay
import room

CHECKER = "reconciliation/goal_transitions"
CATALOG = Path(__file__).resolve().parent / "goal_transitions/releases.json"
RELEASES = json.loads(CATALOG.read_bytes())
TOTAL = RELEASES["carry"]["total"]
PREPARE = {"carry": carry.prepare, "payment": pay.prepare, "room": room.prepare,
           "grouped": grouped.prepare, "count": count_first.prepare, "delta": delta.prepare}
FIXTURES = {"payment": mixes.pay_fixture, "room": mixes.room_fixture,
            "grouped": mixes.grouped_fixture, "count": mixes.count_fixture, "delta": delta.fixture}
require = verify.require


def compare_goals(before, after, family="carry"):
    return json.loads(verify.run_checker(CHECKER, ["compare", family, CATALOG],
                                         [verify.canonical(before), verify.canonical(after)]))


def _project(family, package, base, expected, previous):
    PREPARE[family](base, expected)
    return json.loads(verify.run_checker(
        CHECKER, ["project", family, CATALOG, package, expected, previous / "package"], ()))


def project(family, package, base, expected, previous):
    if family == "room":
        _project("payment", previous / "package", base, expected.with_name("expected-payment"), base)
    return _project(family, package, base, expected, previous)


def check_source(package, base, expected):
    return project("carry", package, base, expected, base)


def variant(family, archive, tools, work, *, base=None, payment=None):
    """Freeze tools, snapshots and the predecessor before native projection."""
    work = work.absolute()
    parent = RELEASES[family]["previous"]
    label = RELEASES[parent]["name"]
    if family == "room":
        current, prior = archive, payment
    else:
        current, prior, base = archive / (family + "-run"), archive / (parent + "-run"), archive / "run"
    previous = work / ("previous" if family == "delta" else label)
    body = None

    def prepare(package, original, expected):
        nonlocal body
        shutil.copytree(prior, previous, symlinks=True)
        verify.inputs(previous, work / "tools", expected_obligations=RELEASES[parent]["total"])
        mixes.check_inputs(previous, FIXTURES[parent](previous))
        fixture = FIXTURES[family](package.parent)
        mixes.check_inputs(package.parent, fixture)
        body = fixture.body
        return project(family, package, original, expected, previous)

    report = check(current, base, tools, work, expected_obligations=RELEASES[family]["total"],
                   project_source=prepare)
    verify.expect("rebuilt linked body", report["rebuild"]["function_sha256"], body)
    report[("capacity" if parent == "room" else parent) + "_manifest_sha256"] = mixes.digest(previous / "manifest.json")
    return report


def check(root: Path, base: Path, tools: Path, work: Path, *,
          expected_obligations=TOTAL, project_source=check_source):
    """Use a fresh work directory and one local tool pair for the entire replay."""
    work = work.absolute()
    work.mkdir(exist_ok=True)
    require(not any(work.iterdir()), "replay needs an empty work directory")
    frozen = work / "tools"
    frozen.mkdir()
    for name in ("kamotsu", "makotoc"):
        shutil.copy2(tools / name, frozen / name)
    root = shutil.copytree(root, work / "archive", symlinks=True)
    base = shutil.copytree(base, work / "base", symlinks=True)
    verify.inputs(base, frozen)
    info = verify.inputs(root, frozen, expected_obligations=expected_obligations)
    projection = project_source(root / "package", base, work / "expected")
    report = {"manifest_sha256": verify.digest((root / "manifest.json").read_bytes()),
              "baseline_manifest_sha256": verify.digest((base / "manifest.json").read_bytes()),
              "timing": verify.check_timing(root, info),
              "source": verify.replay(root, frozen, work, projection),
              "rebuild": verify.rebuild(root, info, work)}
    require(verify.inputs(root, frozen, expected_obligations=expected_obligations) == info,
            "archived inputs changed during replay")
    return report


def controls(root: Path, base: Path, payment=False):
    """Bypass the run manifest and test each projection on a disposable copy."""
    project_source = check_source
    if payment:
        if __package__:
            from . import pay_verify
        else:
            import pay_verify
        project_source = pay_verify.check_source
    label = "payment" if payment else "carry"
    rejected = []
    with tempfile.TemporaryDirectory(prefix="carry-controls-") as tmp:
        work = Path(tmp)
        package = shutil.copytree(root / "package", work / "package", symlinks=True)
        baseline = shutil.copytree(base, work / "base", symlinks=True)
        verify.inventory(package)
        verify.inventory(baseline)

        def project():
            with tempfile.TemporaryDirectory(dir=work) as staging:
                return project_source(package, baseline, Path(staging) / "expected")

        pristine = project()
        verify.project_controls(label, package, project, rejected)
        require(project() == pristine, f"{label} projection changed across controls")
    return {"core": pristine["core"], "ofuda_sha256": pristine["ofuda_sha256"],
            "rejected": rejected, "count": len(rejected)}


def delta_source(root):
    """Run the original benchmark generators for each native manifest check."""
    args = ["delta-archives", verify.HERE, root]
    if binary := os.environ.get("MAKOTO_DELTA_ROWS"):
        totals = json.loads(subprocess.check_output([binary, *args]))
    else:
        totals = json.loads(verify.run_checker(verify.SCALAR, args, ()))
    fixtures = {"run": mixes.rebuilt_fixture, "count-run": mixes.count_fixture, "delta-run": delta.fixture}
    for name, fixture in fixtures.items():
        base = root / name
        verify.inputs(base, root / "tools", expected_obligations=totals[name])
        mixes.check_inputs(base, fixture(base))
    with tempfile.TemporaryDirectory(prefix="delta-source-") as tmp:
        return project("delta", root / "delta-run/package", root / "run",
                       Path(tmp) / "expected", root / "count-run")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True, help="archived run or variant bundle")
    parser.add_argument("--variant", choices=("room", "grouped", "count", "delta"))
    parser.add_argument("--payment", type=Path, help="payment run for capacity comparison")
    parser.add_argument("--base", type=Path, help="original 844-goal run")
    parser.add_argument("--tools", type=Path, help="trusted kamotsu and makotoc directory")
    parser.add_argument("--output", type=Path, help="new JSON report file")
    parser.add_argument("--controls", action="store_true", help="only exercise source and Ofuda mutations")
    parser.add_argument("--pay", action="store_true", help="run controls for the payment contract")
    parser.add_argument("--delta-source", action="store_true", help="validate all Delta source fixtures")
    args = parser.parse_args()
    if args.delta_source:
        if any((args.tools, args.variant, args.payment, args.base, args.controls, args.pay, args.output)):
            parser.error("--delta-source takes only --archive")
        delta_source(args.archive)
        return
    family = args.variant
    if family:
        if not args.tools or not args.output or args.pay or args.controls:
            parser.error("variant replay requires --tools and --output without controls")
        if family == "room":
            if not args.base or not args.payment:
                parser.error("room replay requires --base and --payment")
        elif args.base or args.payment:
            parser.error("this variant reads its predecessors from --archive")
    elif not args.base or args.payment:
        parser.error("carry replay requires --base and does not take --payment")
    if args.controls and args.tools:
        parser.error("--controls does not take --tools")
    if not args.controls and (args.pay or not args.tools):
        parser.error("replay requires --tools and --pay requires --controls")
    if args.output and args.output.exists():
        parser.error("--output must be a new file")
    if args.controls:
        report = controls(args.archive, args.base, args.pay)
    else:
        with tempfile.TemporaryDirectory(prefix="carry-replay-") as tmp:
            if family:
                report = variant(family, args.archive, args.tools, Path(tmp), base=args.base, payment=args.payment)
            else:
                report = check(args.archive, args.base, args.tools, Path(tmp))
    text = json.dumps(report, indent=2, sort_keys=True)
    if args.output:
        with args.output.open("x", encoding="utf-8") as f:
            f.write(text + "\n")
    if family:
        proof = report["source"]
        body = report["rebuild"]["function_sha256"]
        if family in ("room", "grouped"):
            print("Verified", proof["summary"], "and", proof["locked_files"], "locked files. Linked batch SHA-256", body)
        else:
            print("Verified", proof["summary"], proof["locked_files"], "locked files")
            print("Linked batch SHA-256", body)
    else:
        print(text)


if __name__ == "__main__":
    main()

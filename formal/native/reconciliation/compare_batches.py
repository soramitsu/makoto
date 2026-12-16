#!/usr/bin/env python3
"""Check the common observations of two Darwin ARM64 releases.

Run verify.py and carry_verify.py on the same archives for their source
certificates and locked rebuilds. This comparison checks source and manifest
pins again, then builds every proof from fresh Lean source.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import arm, carry_run, carry_verify, driver, verify, wrapper
else:
    import arm
    import carry_run
    import carry_verify
    import driver
    import verify
    import wrapper

import mixes


def join(base, new, out):
    raw = mixes.check_inputs(new, mixes.carry_fixture(new))
    names, carry = carry_verify.generate(raw, new / "package", base, out, False)
    shared = verify.inventory(out)
    original, first = verify.generate(base / "measure", out, False)
    files = verify.inventory(out)
    arm.require(all(files[k] == v for k, v in shared.items()), "common modules differ")
    check_driver(new, carry, out)
    for report in (first, carry):
        report.pop("source")
    extra = ["Bridge", "ColumnMemory"]
    for name in extra:
        shutil.copyfile(Path(__file__).with_name(name + ".lean"), out / (name + ".lean"))
    return sorted(set(names + original + extra)), {
        "original": first, "carry": carry, "source": verify.inventory(out)}


def check_driver(new, report, out):
    # Check the *new* adapter and driver separately. They must generate the
    # identical guard and ranges used by the original Wrapper/Timed modules.
    image = new / "measure"
    adapter = wrapper.lift(image)
    guard = adapter.pop("expression")
    template = Path(__file__).with_name("Wrapper.lean.in").read_text(encoding="utf-8")
    harness, closure = driver.lift(image)
    arm.require(closure["wrapper"] == adapter["start"], "disconnected adapter")
    arm.require((out / "Wrapper.lean").read_text() == template.replace("@GUARD@", guard)
                and (out / "Timed.lean").read_text() == harness, "driver expressions differ")
    report.update(wrapper=adapter, driver=closure)


def build(names, out, lean_bin, *, prove=verify.prove):
    # Only schedule modules after their direct imports have passed BOTH checks.
    arm.require(names and len(names) == len(set(names)), "empty or duplicate module list")
    pending = {}
    for name in names:
        text = (out / (name + ".lean")).read_text()
        # The generated sources use a single module on each import line.
        deps = set()
        for line in text.splitlines():
            fields = line.partition("--")[0].split()
            if fields[:1] == ["import"]:
                arm.require(len(fields) == 2, "unexpected import in " + name)
                deps.add(fields[1])
        pending[name] = deps - {"Std"}
    for name, deps in pending.items():
        arm.require(deps <= pending.keys(), "missing Lean import in " + name)
    results = {}
    jobs = {}
    workers = 3
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while pending or jobs:
            # A long instruction reduction should not stall unrelated proofs.
            ready = [name for name, deps in pending.items() if deps <= results.keys()]
            for name in ready[:workers - len(jobs)]:
                jobs[pool.submit(prove, [name], {}, out, lean_bin)] = name
                del pending[name]
            arm.require(jobs, "cyclic Lean imports")
            finished, _ = wait(jobs, return_when=FIRST_COMPLETED)
            for job in finished:
                results[jobs.pop(job)] = job.result()
    arm.require(len({r["lean"] for r in results.values()}) == 1, "different Lean versions")
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("base", "archive", "tools", "output", "lean-bin"):
        p.add_argument("--" + arg, type=Path, required=True)
    args = p.parse_args()
    out = args.output.absolute()
    out.mkdir()
    with tempfile.TemporaryDirectory(prefix="compare-batches-") as temp:
        work = Path(temp)
        base = shutil.copytree(args.base, work / "base", symlinks=True)
        new = shutil.copytree(args.archive, work / "carry", symlinks=True)
        verify.inputs(base, args.tools)
        verify.inputs(new, args.tools, expected_obligations=carry_run.TOTAL)
        carry_run.check_source(new / "package", base, work / "expected")
        names, report = join(base, new, out)
        for label, root in (("original", base), ("carry", new)):
            report[label]["manifest_sha256"] = verify.digest((root / "manifest.json").read_bytes())
    report["modules"] = build(names, out, args.lean_bin.absolute())
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Checked", len(names), "modules", out / "report.json")


if __name__ == "__main__":
    main()

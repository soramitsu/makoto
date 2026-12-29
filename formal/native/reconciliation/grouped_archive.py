#!/usr/bin/env python3
"""Cross-check the retained grouped package, proofs and trials as data only.

Run trusted checkout code. For new native or machine proofs use carry_run.py --variant grouped
or grouped_verify.py with independent local toolchains and fresh outputs.
"""
import argparse
from dataclasses import replace
import json
from pathlib import Path
import re
import shutil
import tempfile

if __package__:
    from . import carry_run, grouped_verify as audit, room_archive as prior
else:
    import carry_run
    import grouped_verify as audit
    import room_archive as prior

import grouped
import grouped_runs
import mixes
import room_chain
import room_linux
import p4_native_tests

verify, expect, require = audit.verify, audit.expect, audit.require
load, digest = prior.load, prior.digest
MANIFEST = "7b06daeb0a514e2629ceabb7eaa5117c3639ba633db519017ccc9c09e4b38c62"
COMPARISON = "25bb375079cd8073150a5b5136f670fa7f2ed04d8cd5dca455e0c5109ad003d6"
RETAINED = {
    "first": "61ca52662e172832c0234da9542c31e8db711eb07fdc6b0c68b0f937b28e93e4",
    "repeat": "27288cf67c1d28b0523d34bb9ba070d1b392821d88133c2490549067d9e14738",
    "chain": "e6a958948780d25afbf18e5690a4d1c3ee173d4389663444392531b2ed977313",
}


def sources(root):
    for name, total, fixture in [
        ("run", 844, mixes.rebuilt_fixture), ("carry", prior.carry_run.TOTAL, mixes.carry_fixture),
        ("pay-run", prior.pay_verify.TOTAL, mixes.pay_fixture),
        ("room-run", carry_run.RELEASES["room"]["total"], mixes.room_fixture),
        ("grouped-run", carry_run.RELEASES["grouped"]["total"], mixes.grouped_fixture),
    ]:
        run = root / name
        expect(name + " manifest", digest(run / "manifest.json"),
               MANIFEST if name == "grouped-run" else prior.MANIFESTS[name])
        verify.inputs(run, root / "tools", expected_obligations=total)
        mixes.check_inputs(run, fixture(run))
    base, capacity = root / "run", root / "room-run"
    with tempfile.TemporaryDirectory(prefix="grouped-source-") as d:
        work = Path(d)
        grouped.prepare(base, work / "package", root / "mutants.py")
        files = verify.inventory(work / "package")
        require(len(files) == 8 and files == verify.inventory(root / "package"),
                "different prepared grouped package")
        prior.carry_run.check_source(root / "carry/package", base, work / "expected-carry")
        previous = carry_run.project("room", capacity / "package", base, work / "expected-room",
                                              root / "pay-run")
        current = carry_run.project("grouped", root / "grouped-run/package", base,
                                                 work / "expected-grouped", capacity)
        return previous, current


def replay(root, projection, times):
    run = root / "grouped-run"
    fixture = mixes.grouped_fixture(run)
    record = load(root / "replay.json")
    expect("manifest bindings", [record[key + "manifest_sha256"]
                                 for key in ("baseline_", "capacity_", "")],
           [prior.MANIFESTS["run"], prior.MANIFESTS["room-run"], MANIFEST])
    expect("primary measurements", record["timing"], times)
    expect("source and rebuild", record["source"],
           {**projection, "c_sha256": fixture.source, "locked_files": carry_run.RELEASES["grouped"]["total"] + 3})
    image = mixes.arm.Image(run / "measure")
    address, raw = image.symbol(mixes.arm.SYMBOL)
    expected = {"object_sha256": fixture.obj, "function_sha256": verify.digest(raw),
                "image_sha256": fixture.image, "entry": hex(address),
                "wrapper_call": verify.arm.adapter(run / "measure")["call"],
                "sections": len(image.sections), "text_bytes": image.text.size}
    rebuild = record["rebuild"]
    expect("linked rebuild", {k: rebuild[k] for k in expected}, expected)
    require(rebuild["whole_file_identical"] == (rebuild["rebuild_sha256"] == fixture.image),
            "inconsistent relink status")


def proofs(root, previous, current):
    run, folder = root / "grouped-run", root / "grouped-proof"
    report = load(folder / "report.json")
    expect("capacity source", report["projection"], previous)
    expect("grouped source", report["grouped_projection"], current)
    prior.check_modules(folder, report, extra=audit.MODULES,
                        listings=["grouped-changed.txt", "grouped-llvm.txt"])
    prior_modules = {k: v for k, v in report["modules"].items() if k not in audit.MODULES}
    prior.check_sources(root, {**report, "modules": prior_modules}, proof_dir="grouped-proof")
    for name in audit.MODULES:
        expect(name + " dependencies", report["modules"][name]["theorems"], audit.checked(name, folder))
        if name not in audit.GENERATED:
            expect(name + " source", digest(folder / (name + ".lean")),
                   digest(audit.HERE / (name + ".lean")))
    raw = mixes.arm.linked(run / "measure")
    proof = report["grouped"]
    expect("grouped manifest", proof["manifest_sha256"], MANIFEST)
    core, record = audit.grouped_core.generate(run / "package", root / "room-run/package")
    loop, paths = verify.arm.generated("grouped", raw, "GroupedIteration.lean.in")
    for name, text in [("GroupedCore.lean", core), ("GroupedIteration.lean", loop)]:
        expect("generated " + name, report["source"][name], verify.digest(text.encode()))
    expect("projected Core", proof["core"], record)
    expect("loop paths", proof["iteration"], paths)
    entry = proof["entry"]
    expect("selector", [entry["instructions"], entry["image_sha256"], entry["body_sha256"],
                        entry["module_sha256"], entry["address"]],
           [280, digest(run / "measure"), verify.digest(raw), report["source"]["GroupedEntry.lean"],
            proof["wrapper"]["target"]])
    prior.check_entry(folder, entry, raw, variant="Grouped")
    for name in ("run", "carry", "pay-run", "room-run", "grouped-run"):
        expect(name + " adapter", proof["adapter"], audit.check_adapter(root / name / "measure", folder))
    driver = {}
    verify.check_driver(run, driver, folder)
    for k, v in driver.items():
        expect("grouped " + k, proof[k], v)
    expect("same ranges", proof["driver"]["calls"], report["capacity"]["driver"]["calls"])
    return len(report["modules"])


def controls(root):
    script = (root / "package/rejection/mutants.py").read_text()
    names = re.findall(r"""^\s*(?:\{'name': '|name=")([\w-]+)""", script, re.MULTILINE)
    require(len(names) == len(set(names)) == 43, "mutation inventory changed")
    log = (root / "checks/mutations.log").read_text().splitlines()
    expect("source controls", [line.split("\t")[:3] for line in log],
           [["baseline", "ACCEPTED", "exit=0"]] + [[name, "REJECTED", "exit=1"] for name in names])
    expect("source summary", (root / "mutations/summary.tsv").read_text().splitlines()[1:], log)
    for name in ["baseline", *names]:
        require((root / "mutations" / (name + ".log")).stat().st_size > 0, "missing log " + name)
    mix_log = (root / "checks/mixes-controls.log").read_text().splitlines()
    expected = (root / "grouped-run/measurement.log").read_text().splitlines()[:10]
    expect("stronger control validation", mix_log[-11:], expected + [
        "9437184 matched validation decisions against the original Rust function"])
    require("independent Python sums match all 112 states" in mix_log and
            "rejected broken_oracle on retail preflight, exit 101" in mix_log,
            "missing prefix controls")
    checks = input_controls(root)
    expect("independent controls", load(root / "checks/controls.json"), checks)
    return checks


def measurements(root):
    base, folder = root / "room-run", root / "retained"
    fixture = replace(mixes.room_fixture(base), reference=mixes.HEADROOM)
    body = mixes.check_inputs(base, fixture)
    for label, pin in RETAINED.items():
        path = folder / label
        expect("retained trial " + label, digest(path / "manifest.json"), pin)
        if label == "chain":
            expect("retained chain", room_chain.check(base, path), load(folder / "chain.json"))
        else:
            stats, samples = mixes.replay(path, body, fixture)
            expect("retained samples", samples, 120)
            require("overflow" in mixes.slower_profiles(stats, samples), "changed baseline")
    result = grouped_runs.check(root / "grouped-run", root)
    expect("all measurements", load(root / "comparison.json"), result)
    expect("retained trial digests", digest(root / "comparison.json"), COMPARISON)
    expect("paired tables", (root / "comparison.md").read_text(), grouped_runs.markdown(result))
    expect("elapsed gate", [result["faster"], result["missed"]],
           [False, [f"difference/{run}/{mix}" for run in ("first", "repeat")
                    for mix in ("maintenance95", "carry")]])
    expect("trial identities", [result["samples"], result["primary_manifest"],
                                result["unique_streams"], result["primary"]["checks"]],
           [120, MANIFEST, 13, 17867493])
    return result


def input_controls(bundle):
    run = bundle / "grouped-run"
    previous, base = bundle / "room-run", bundle / "run"
    verify.inputs(run, bundle / "tools", expected_obligations=carry_run.RELEASES["grouped"]["total"])
    raw = mixes.check_inputs(run, mixes.grouped_fixture(run))
    report = verify.arm.adapter(run / "measure", controls=True)
    rejected = []
    _, _, wrapper = verify.arm.adapter_link(run / "measure")
    audit.bind_words(wrapper, audit.HERE)
    for _, label, reason, data in verify.edits("adapter", wrapper):
        with verify.rejects(rejected, label, reason):
            audit.bind_words(data, audit.HERE)

    with tempfile.TemporaryDirectory(prefix="grouped-controls-") as tmp:
        work = Path(tmp)
        current = shutil.copytree(run, work / "current", symlinks=True)
        verify.inventory(current)
        package = current / "package"

        def project():
            with tempfile.TemporaryDirectory(dir=work) as stage:
                return carry_run.project("grouped", package, base, Path(stage) / "expected", previous)

        project()
        receipt = verify.project_controls("grouped", package, project, rejected)
        witness = next(iter(sorted(receipt.with_suffix(".evidence").iterdir())))
        key = witness.relative_to(current).as_posix()
        alternate = mixes.matching_reference(current, grouped_runs.REFERENCES["difference"])
        for name, label, reason, data in verify.edits(
                "grouped", (current / "measure").read_bytes(), raw, witness.read_bytes(),
                alternate, (previous / "kernel.o").read_bytes(), trailing=[key]):
            with verify.rehashed(current, name, data), verify.rejects(rejected, label, reason):
                if name == key:
                    verify.inputs(current, bundle / "tools", expected_obligations=carry_run.RELEASES["grouped"]["total"])
                else:
                    mixes.check_inputs(current, mixes.grouped_fixture(current))
    require(len(rejected) == len(set(rejected)), "duplicate control")
    return {**report, "count": len(rejected), "rejected": rejected}


def check(root):
    print(prior.check_inventory(root), "files agree with the inventory")
    previous, current = sources(root)
    print("Five native releases and the eight-file candidate package agree")
    result = measurements(root)
    replay(root, current, result["primary"])
    print("Matched 1,633 goals, the locked rebuild and three sets of 4,674 boundary cases")
    tests = controls(root)
    print("43 source edits and", tests["count"], "independent input changes rejected")
    print(proofs(root, previous, current), "Lean modules and both LLVM listings per selector checked")
    linux = room_linux.check(root, grouped=True)
    expect("Linux observations", load(root / "checks/linux.json"), linux)
    print("Both Linux builds and all", linux["same_lines"], "result lines agree")
    expect("P4 drivers and timing controls", p4_native_tests.check(root), load(root / "checks/p4-tests.json"))
    print("Both Linux x86-64 timing programs reproduce all seven linked functions")
    print("Recomputed 5,040 distribution pairs and 720 chained pairs")
    print("Missed elapsed gates", ", ".join(result["missed"]) or "none")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--controls", action="store_true", help="run input controls only")
    args = p.parse_args()
    if args.controls:
        print(json.dumps(input_controls(args.archive), indent=2, sort_keys=True))
    else:
        check(args.archive)

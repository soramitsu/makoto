#!/usr/bin/env python3
"""Check retained count-first data from trusted source without running archive code.

For a fresh native replay and locked rebuild run carry_run.py --variant count separately.
"""
import argparse
import json
from collections import Counter
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import carry_run, count_verify
    from . import grouped_archive as prior, room_archive as room
else:
    import carry_run
    import count_verify
    import grouped_archive as prior
    import room_archive as room

import count_first
import count_pair
import count_runs
import mixes
import room_linux
import room_linux_tests
import seed_checks

verify, expect, require = prior.verify, prior.expect, prior.require
load, digest = prior.load, prior.digest
MANIFEST = "e7f6a5ba3f610795f842d41e04800fcb233eb31e89c9fb751bda79a98ef2f327"
# The temporary relink image was compared during native replay. Only its
# recorded digest survives. The original linked image is in count-run.
RELINK = "963d75ea6d2c130aaac774134fbd0cfc77b8d73f68238a250e9d24d99b4f8a67"


def sources(root):
    pins = {**room.MANIFESTS, "grouped-run": prior.MANIFEST, "count-run": MANIFEST}
    for name, total, fixture in [
        ("run", 844, mixes.rebuilt_fixture), ("carry", room.carry_run.TOTAL, mixes.carry_fixture),
        ("pay-run", room.pay_verify.TOTAL, mixes.pay_fixture),
        ("room-run", carry_run.RELEASES["room"]["total"], mixes.room_fixture),
        ("grouped-run", carry_run.RELEASES["grouped"]["total"], mixes.grouped_fixture),
        ("count-run", carry_run.RELEASES["count"]["total"], mixes.count_fixture),
    ]:
        run = root / name
        expect(name + " manifest", digest(run / "manifest.json"), pins[name])
        verify.inputs(run, root / "tools", expected_obligations=total)
        mixes.check_inputs(run, fixture(run))
    base, capacity, grouped = root / "run", root / "room-run", root / "grouped-run"
    with TemporaryDirectory(prefix="count-source-") as d:
        work = Path(d)
        count_first.prepare(base, work / "package", root / "mutants.py")
        files = verify.inventory(work / "package")
        require(len(files) == 8 and files == verify.inventory(root / "package"),
                "different prepared count-first package")
        verify.source.check(base / "package")
        room.carry_run.check_source(root / "carry/package", base, work / "carry")
        previous = carry_run.project("room", capacity / "package", base, work / "room",
                                              root / "pay-run")
        grouped_projection = carry_run.project("grouped", grouped / "package", base,
                                                        work / "grouped", capacity)
        current = carry_run.project("count", root / "count-run/package", base, work / "count", grouped)
        return previous, grouped_projection, current


def replay(root, current):
    run = root / "count-run"
    fixture = mixes.count_fixture(run)
    record = load(root / "replay.json")
    expect("manifest bindings", [record[k + "manifest_sha256"] for k in ("baseline_", "grouped_", "")],
           [room.MANIFESTS["run"], prior.MANIFEST, MANIFEST])
    locked = len(verify.inventory(run / "package/target/release")) + 1
    expect("locked files including lock", locked, carry_run.RELEASES["count"]["total"] + 3)
    expect("source replay", record["source"],
           {**current, "c_sha256": fixture.source, "locked_files": locked})
    image = mixes.arm.Image(run / "measure")
    address, raw = image.symbol(mixes.arm.SYMBOL)
    expect("linked rebuild", record["rebuild"], {
        "object_sha256": fixture.obj, "function_sha256": verify.digest(raw),
        "image_sha256": fixture.image, "entry": hex(address),
        "wrapper_call": verify.arm.adapter(run / "measure")["call"],
        "sections": len(image.sections), "text_bytes": image.text.size,
        "rebuild_sha256": RELINK, "whole_file_identical": fixture.image == RELINK,
    })
    repeated = load(root / "checks/replay.json")
    second = "fad87385d413b3591d822602ec32ad4898da96e5f552e94f06921b8f554981b6"
    expect("second native verification", repeated,
           {**record, "rebuild": {**record["rebuild"], "rebuild_sha256": second}})
    return record


def controls(root):
    return check_controls(root, 43, carry_run.RELEASES["count"]["core"], carry_run.RELEASES["count"]["total"],
                          "2094bd598ec716f8cc3d5d07959387de4b03435a1d778960cb1287edd9211dba")


def check_controls(root, count, baseline_core, total, expected_digest):
    # The regenerated driver contains literal dictionaries and dict(...) entries.
    # Read only their ordered names and owners. Never import the archived script.
    script = (root / "package/rejection/mutants.py").read_text()
    names = re.findall(r"""^\s*(?:\{'name': '|name=")([\w-]+)""", script, re.MULTILINE)
    owners = re.findall(r"""(?:'function': '|function=")(reconciliation::\w+)""", script)
    require(len(names) == len(set(names)) == len(owners) == count, "mutation inventory changed")
    folder = root / "mutations"
    require({p.name for p in folder.iterdir()} ==
            {"baseline.log", "summary.tsv", *(name + ".log" for name in names)},
            "unexpected mutation files")
    initial = (folder / "baseline.log").read_text()
    require("# exit status: 0\n" in initial and f"Core {baseline_core})" in initial and
            f"proof replay accepted all {total} obligations (makoto-linear/4)" in initial
            and "error[" not in initial, "unverified mutation baseline")
    rows = ["baseline\tACCEPTED\texit=0\t0 open\t-\t-\t-"]
    cores = {baseline_core}
    for name, owner in zip(names, owners):
        text = (folder / (name + ".log")).read_text()
        require(text.startswith(f"# mutant: {name}\n") and
                f"# function changed: {owner}\n# exit status: 1\n" in text,
                "unexpected control header " + name)
        [core] = re.findall(r"Core (sha256:[0-9a-f]{64})\)", text)
        require(core not in cores, "repeated mutation Core " + name)
        cores.add(core)
        opened = re.findall(r"^error\[K0201\]: open obligation `([^`]+)` \(([^)]+)\)", text, re.M)
        require(opened and all(key.startswith(owner + "#") for key, _ in opened),
                "no matching rejection in edited function " + name)
        n = len(opened)
        codes = re.findall(r"^error\[([A-Z]\d+)\]", text, re.M)
        expect(name + " errors", codes, ["K0201"] * n + ["K0208"])
        kinds = Counter(kind for _, kind in opened)
        counts = ", ".join(f"{k} x{v}" for k, v in sorted(kinds.items()))
        ids = ", ".join(f"{key} ({kind})" for key, kind in opened)
        rows.append(f"{name}\tREJECTED\texit=1\t{n} open\t{n} of {owner} [{counts}]\t"
                    f"K0201x{n} K0208x1\t{ids}")
    expect("diagnostic summary", (folder / "summary.tsv").read_text().splitlines()[1:], rows)
    expect("source controls", (root / "checks/mutations.log").read_text().splitlines(), rows)
    expect("diagnostic identities", verify.digest(verify.source.canonical(verify.inventory(folder))),
           expected_digest)
    return len(names)


def proofs(root, previous, grouped_projection, current):
    """Regenerate the count proof sources and inputs from retained code and listings."""
    prior_count = prior.proofs(root, previous, grouped_projection)
    folder, prev = root / "count-proof", root / "grouped-proof"
    old = load(prev / "report.json")
    report = load(folder / "report.json")
    with TemporaryDirectory(prefix="count-lean-") as tmp:
        expected = count_verify.generate(root, prev, Path(tmp), saved=folder / "count-llvm.txt")
    expected.update(projection=current, prior_sha256=digest(prev / "report.json"))
    expect("count audit", {k: v for k, v in report.items() if k != "modules"}, expected)
    modules = report["modules"]
    names = set(count_verify.PRINTS)
    files = {"report.json", "count-llvm.txt"} | {
        name + ext for name in names for ext in (".lean", ".olean", ".log")}
    require(modules.keys() == names and set(verify.inventory(folder)) == files,
            "different count module inventory")
    for name, value in report["source"].items():
        expect("count source " + name, digest(folder / name), value)
    for name, value in modules.items():
        expect(name + " proof", value, {"lean": old["modules"]["GroupedEntry"]["lean"],
                                       "theorems": count_verify.checked(name, folder)})
    all_modules = [*old["modules"].values(), *modules.values()]
    return prior_count + len(modules), sum(len(info["theorems"]) for info in all_modules)


def measurements(root):
    run = root / "count-run"
    reports = []
    # The initial 120-pair comparison is the same archive in both tables.
    # Each campaign must contribute two new slice files and two new chains.
    clocks = {digest(run / "trials.csv")}
    for folder, pin in [
        (root, "3dab64edce1102f5cb0ec6cddb2e9c1245243654b39a8722a99dd229ddeebee2"),
        (root / "recheck", "4ebe31ed9ffcf00895dd4909ea24fe38552e1c1077767a842de154f5da4e0e52"),
    ]:
        report = count_runs.check(run, folder)
        expect("retained comparisons", digest(folder / "comparison.json"), pin)
        expect("recomputed comparisons", load(folder / "comparison.json"), report)
        expect("tables", (folder / "comparison.md").read_text(), count_runs.markdown(report))
        base = folder / "comparisons/difference"
        for group in (base, base / "chain"):
            for label in ("first", "repeat"):
                clocks.add(digest(group / label / "trials.csv"))
        reports.append(report)
    expect("independent trial streams", len(clocks), 9)
    expect("direct comparison", digest(root / "paired/report.json"),
           "edbd4dfaca9efb2b4c929aa675a767fd4b206698963bb3b2dda1a91049e967b8")
    direct = count_pair.replay(root)
    clocks.update(row["trials"] for row in direct["runs"].values())
    expect("distinct timing files", len(clocks), 11)
    return reports


def input_controls(root):
    primary, grouped = root / "count-run", root / "grouped-run"
    fixture = mixes.count_fixture(primary)
    body = mixes.check_inputs(primary, fixture)
    verify.inputs(primary, root / "tools", expected_obligations=carry_run.RELEASES["count"]["total"])
    changes = []
    listing = (root / "count-proof/count-llvm.txt").read_text()
    base, raw = mixes.arm.Image(primary / "measure").symbol(mixes.arm.SYMBOL)
    require(raw == body, "body mismatch")

    def parse(text, data):
        return count_verify.count_listing(text, base, data)

    original = parse(listing, body)
    for part, label, reason, data in verify.edits("listing", body, listing.encode()):
        with verify.rejects(changes, label, reason):
            if part == "word":
                parse(listing, data)
            else:
                expect("mnemonic", parse(data.decode(), body), original)

    with TemporaryDirectory(prefix="count-tests-") as tmp:
        work = Path(tmp)
        package = shutil.copytree(primary / "package", work / "package", symlinks=True)
        verify.inventory(package)

        def project():
            with TemporaryDirectory(dir=work) as out:
                return carry_run.project("count", package, root / "run", Path(out) / "src", grouped)

        project()
        verify.project_controls("count", package, project, changes)

        paired = shutil.copytree(root / "paired", work / "paired", symlinks=True)
        verify.inventory(paired)
        count_pair.replay(root, paired)
        first, other = (paired / k for k in count_pair.ORDERS)
        with verify.rehashed(other, "trials.csv", (first / "trials.csv").read_bytes(), ordered=True), \
                verify.rejects(changes, "duplicate timings", "repeated trial stream"):
            count_pair.replay(root, paired)
        with verify.edited(first / "grouped.o", (first / "kernel.o").read_bytes()), \
                verify.rejects(changes, "wrong object", "different compiled objects"):
            count_pair.replay(root, paired)
        seeds = shutil.copytree(root / "seeds", work / "seeds", symlinks=True)
        verify.inventory(seeds)
        seed_checks.replay(primary, fixture, seeds)
        data = verify.mutation("holdout", (seeds / "snapshots.csv").read_bytes())
        with verify.rehashed(seeds, "snapshots.csv", data, ordered=True), \
                verify.rejects(changes, "holdout", "changed holdout snapshots"):
            seed_checks.replay(primary, fixture, seeds)
        for name in count_verify.PRINTS:
            path = work / (name + ".log")
            text = (root / "count-proof" / path.name).read_text()
            path.write_text(text)
            count_verify.checked(name, work)
            path.write_bytes(verify.mutation("axiom", text.encode()))
            with verify.rejects(changes, name + " dependencies", "unexpected dependencies"):
                count_verify.checked(name, work)
    require(len(changes) == len(set(changes)), "duplicate control labels")
    return {"rejected": len(changes), "word_changes": len(original),
            "other": changes[len(original):]}


def check(root):
    if (root / "SHA256SUMS").exists():
        print(room.check_inventory(root), "files agree with the inventory")
    previous, grouped_projection, current = sources(root)
    print("Six native releases and the eight-file count-first package agree")
    native = replay(root, current)
    print("Matched 1,633 native goals, both locked rebuilds and the linked batch")
    print(controls(root), "source edits rejected in the changed function")
    modules, targets = proofs(root, previous, grouped_projection, current)
    print(modules, "Lean modules with", targets, "dependency checks and 299 batch words")
    changes = input_controls(root)
    expect("input controls", load(root / "checks/inputs.json"), changes)
    print(changes["rejected"], "input changes rejected")
    run = root / "count-run"
    held = seed_checks.replay(run, mixes.count_fixture(run), root / "seeds")
    expect("additional ledger manifest", held["manifest_sha256"],
           "19f2734d39b9b897f19b8da864ec5713de721d8e34f07a21da8f8b6537b32b2d")
    expect("independent sums report", load(root / "checks/independent-check.json"),
           {**held, "independent": True})
    expect("trace rejections", (root / "checks/trace-tests.log").read_text().splitlines(),
           verify.run_checker("reconciliation/count_projection", ["transcript"], []).decode().splitlines())
    expect("validation decisions log", digest(root / "checks/references.log"),
           "c644806b43bf4ee4394b63fc7733534995bd6518381e9630753fde67042743df")
    print(held["rows"], "additional rows and", held["snapshots"], "record snapshots")
    expect("Linux checks", load(root / "checks/linux.json"), room_linux.check(root, count=True))
    expect("Linux controls", load(root / "checks/linux-controls.json"), room_linux_tests.check(root))
    print("Both Linux guests agree on all 35 result lines and the offline reader rejects 14 changes")
    reports = measurements(root)
    print("Recomputed 3,960 Rust comparisons and 1,680 comparisons with the grouped release")
    for label, report in zip(("original trials", "recheck"), reports):
        expect("native primary timings", native["timing"], report["primary"])
        print("Missed elapsed gates against Rust in", label, ", ".join(report["missed"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--controls", action="store_true", help="run input controls only")
    args = parser.parse_args()
    if args.controls:
        print(json.dumps(input_controls(args.archive), indent=2))
    else:
        check(args.archive)

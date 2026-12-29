#!/usr/bin/env python3
"""Cross-check the archived 1,635-goal capacity release offline.

Run this script from trusted source. All archive files, including Python,
Lean, executables and toolchain binaries, are data. Use carry_run.py --variant room for
certificate replay and room_verify.py for fresh Lean and LLVM checks.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory
from unittest.mock import patch

if __package__:
    from . import (carry_run, carry_verify, pay_verify, room_core,
                   source, verify)
else:
    import carry_run
    import carry_verify
    import pay_verify
    import room_core
    import source
    import verify

# verify adds the benchmark directory from this checkout to sys.path.
import compare
import mixes
import room
import room_chain
import room_controls
import room_linux

HERE = Path(__file__).resolve().parent
require = verify.require
expect = source.expect
digest = mixes.digest
MANIFESTS = {
    "run": "68298d71ee374b2caab39110fe529c951b9d70de00628c3858196216f8d623de",
    "carry": "d0dce01fec8ae7ec15c1666c53ee8900dbfd0edf93c17f23fa99485351ee9fab",
    "pay-run": "23d4eed9331fca9b410dd53a3ce3a224d403495ed090a603b134f73d995c5783",
    "room-run": "440e5b231b186d6b3bb06f1ea5e8c7bc34a20f2952ed1f764747f5fd3edebb6e",
    "edge": "d30c26fc038867598081daeacdec5b09c1cb2b8abd8e4006f26c424b718bfd8e",
    "chain": "498a2b5f0d6964726cd288c20593fb5dac8c95954b1afa9c142dfb31090e6ecd",
}
COMPARISON = "5feed29d7b7570bdf0921d01237238df60bc0d55fa090dcd7bbc62eacfc186bf"
MISSED = ["matched/overflow", "matched-repeat/overflow", "headroom/overflow",
          "headroom-repeat/maintenance95", "headroom-repeat/overflow"]


def load(path):
    return json.loads(path.read_bytes())


def check_inventory(root):
    # Enumerate local files first. Never resolve paths taken from SHA256SUMS.
    files = verify.inventory(root)
    require(files.pop("SHA256SUMS", None), "missing SHA256SUMS")
    lines = (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    entries = {name: value for value, name in (line.split("  ", 1) for line in lines)}
    require(len(lines) == len(entries) and entries == files, "archive inventory or digest mismatch")
    return len(files)


def check_inputs(root):
    for name, total, fixture in [
        ("run", 844, mixes.rebuilt_fixture), ("carry", carry_run.TOTAL, mixes.carry_fixture),
        ("pay-run", pay_verify.TOTAL, mixes.pay_fixture),
        ("room-run", carry_run.RELEASES["room"]["total"], mixes.room_fixture),
    ]:
        run = root / name
        expect(name + " manifest", digest(run / "manifest.json"), MANIFESTS[name])
        verify.inputs(run, root / "tools", expected_obligations=total)
        mixes.check_inputs(run, fixture(run))
    base = root / "run"
    with TemporaryDirectory(prefix="room-source-") as tmp:
        work = Path(tmp)
        room.prepare(base, work / "package", root / "mutants.py")
        files = verify.inventory(work / "package")
        require(len(files) == 8 and files == verify.inventory(root / "package"),
                "different prepared capacity package")
        carry_run.check_source(root / "carry/package", base, work / "expected-carry")
        return carry_run.project("room", root / "room-run/package", base, work / "expected", root / "pay-run")


def check_measurements(root):
    results = compare.compare(
        root / "room-run", root / "orig-first", root / "orig-repeat",
        root / "matched-first", root / "matched-repeat", room=True,
        headroom=root / "headroom-first", headroom_repeat=root / "headroom-repeat")
    path = root / "comparison.json"
    expect("recomputed measurements", load(path), results)
    expect("archived trial identities", digest(path), COMPARISON)
    expect("elapsed gates", [results["faster"], results["missed"]], [False, MISSED])
    expect("primary", [results["primary_manifest"], results["primary"]["samples"],
                       results["primary"]["checks"]], [MANIFESTS["room-run"], 120, 17867493])
    pairs = sum(t["samples"] * len(t["ratios"]) for t in results["measurements"].values())
    expect("distribution pairs", pairs, 6 * 7 * 120)
    expect("chained manifest", digest(root / "chain/manifest.json"), MANIFESTS["chain"])
    chain = room_chain.check(root / "room-run", root / "chain")
    expect("chained reference", chain["reference"], mixes.HEADROOM)
    expect("chained measurements", load(root / "checks/chain.json"), chain)
    expect("chained gates", [chain["faster"], chain["cpu"]], [True, "Apple M1 Ultra"])
    expect("chained controls", load(root / "checks/chain-controls.json"),
           {"count": 5, "rejected": ["selfcheck.rs", "main.rs", "kernel.o",
                                     "reversed gate", "duplicated run"]})
    return results["primary"]


def check_edge(root):
    primary, edge = root / "room-run", root / "edge"
    fixture = mixes.room_fixture(primary)
    manifest = edge / "manifest.json"
    expect("edge manifest", digest(manifest), MANIFESTS["edge"])
    files = verify.inventory(edge)
    del files["manifest.json"]
    expect("edge inputs", load(manifest), {
        "baseline": fixture.image, "linked_sha256": fixture.body,
        "reference": fixture.reference, "headroom": mixes.HEADROOM,
        "compiler": load(primary / "manifest.json")["versions"]["rustc"],
        "command": mixes.compile_commands(True)[1], "files": files,
    })
    expect("edge files", files, {
        "kernel.o": fixture.obj, "measure": digest(edge / "measure"),
        "main.rs": verify.digest(room_controls.driver(primary).encode()),
        "selfcheck.rs": verify.digest(mixes.matching_reference(primary, mixes.HEADROOM)),
        "oracles.rs": mixes.SOURCES["oracles.rs"], "timing.rs": mixes.SOURCES["timing.rs"],
        "results.log": verify.digest(room_controls.EXPECTED.encode()),
    })
    expect("edge linked batch", verify.digest(mixes.arm.linked(edge / "measure")), fixture.body)


def check_replay(root, projection, primary_times):
    run = root / "room-run"
    fixture = mixes.room_fixture(run)
    replay = load(root / "replay.json")
    expect("replay manifests", [replay[k + "manifest_sha256"] for k in ("baseline_", "payment_", "")],
           [MANIFESTS[k] for k in ("run", "pay-run", "room-run")])
    expect("primary measurements", replay["timing"], primary_times)
    expect("replay projection", replay["source"],
           {**projection, "c_sha256": fixture.source, "locked_files": carry_run.RELEASES["room"]["total"] + 3})
    image = mixes.arm.Image(run / "measure")
    address, raw = image.symbol(mixes.arm.SYMBOL)
    rebuild = replay["rebuild"]
    expected = {"object_sha256": fixture.obj, "function_sha256": verify.digest(raw),
                "image_sha256": fixture.image, "entry": hex(address),
                "wrapper_call": verify.arm.adapter(run / "measure")["call"],
                "sections": len(image.sections), "text_bytes": image.text.size}
    expect("rebuild links", {k: rebuild[k] for k in expected}, expected)
    require(rebuild["whole_file_identical"] is False and rebuild["rebuild_sha256"] != fixture.image,
            "expected a relinked image")
    repeated = load(root / "checks/replay3.json")
    require(repeated["rebuild"]["rebuild_sha256"] != fixture.image, "expected a second relink")
    for result in (replay, repeated):
        del result["rebuild"]["rebuild_sha256"]
    expect("independent replay and locked rebuild", repeated, replay)


def check_modules(folder, report, *, extra=(), listings=()):
    modules = report["modules"]
    lean = {path.name: digest(path) for path in folder.glob("*.lean")}
    require(len(modules) == 39 + len(extra) and set(extra) <= modules.keys() and {name + ".lean" for name in modules} == lean.keys(),
            "incomplete Lean module inventory")
    expect("module files", report["source"], {
        **lean, **{k: digest(folder / k) for k in ("room-llvm.txt", "room-changed.txt", *listings)}})
    require(len({info["lean"] for info in modules.values()}) == 1, "different Lean versions")
    for name, info in modules.items():
        lines = (folder / (name + ".log")).read_text(encoding="utf-8").splitlines()
        require(not any("sorry" in line or "error:" in line for line in lines)
                and all(t in lines for t in info["theorems"]), "inconsistent proof log " + name)
    expect("selector dependencies", modules["RoomEntry"]["theorems"],
           verify.arm.entry_axioms("room", folder / "RoomEntry.log"))
    for name, theorem in [("RoomCore", "Batch.roomCoreBatch"), ("RoomBridge", "A64.roomAgreement"),
                          ("RoomExecution", "A64.Room.execution"), ("RoomMemory", "A64.Room.million"),
                          ("RoomWriteback", "A64.Room.Writeback.liveReturn"),
                          ("RoomTrace", "A64.Room.Trace.rowTrace"),
                          ("RoomTrace", "A64.Room.Trace.entryTrace"),
                          ("RoomReturns", "A64.Room.everyCall"),
                          ("RoomStores", "A64.Room.physicalCall"),
                          ("RoomStores", "A64.Room.physicalMillion"),
                          ("RoomComplete", "Batch.validBatch"),
                          ("RoomLedger", "A64.Room.validMillion")]:
        require(any(t.startswith(f"'NiuePay.{theorem}' ") for t in modules[name]["theorems"]),
                "missing theorem " + theorem)


def check_entry(folder, entry, raw, *, variant="Room"):
    """Check both retained LLVM listings without executing any archived file."""
    family = variant.lower()
    args = ["entry-rows", family, str(int(entry["address"], 16))]
    files = [folder / (family + suffix) for suffix in ("-llvm.txt", "-changed.txt")]
    template = HERE / (variant + "Entry.lean.in")
    payload = verify.run_checker("reconciliation/llvm_batch", args, [raw],
                                 trailing=[*files, template])
    header, module = payload.split(b"\n", 1)
    facts = json.loads(header)
    keys = ["branches", "destinations", "llvm_changes"]
    if variant == "Grouped":
        keys.extend(["higher", "first_reads"])
    expect("selector evidence", [entry[k] for k in keys], [facts[k] for k in keys])
    expect("generated selector", digest(folder / (variant + "Entry.lean")), verify.digest(module))


def check_sources(root, report, *, proof_dir="room-proof"):
    folder, run = root / proof_dir, root / "room-run"
    modules = report["modules"]
    with TemporaryDirectory(prefix="room-modules-") as tmp:
        names, previous = pay_verify.generate(root / "run", root / "carry", root / "pay-run", Path(tmp))
        for key in ("original", "carry", "payment"):
            expect(key + " machine", report[key], previous[key])
        for path, value in previous["source"].items():
            expect("generated " + path, report["source"][path], value)
    common = {"Headroom", "RoomBridge", "RoomEntryControls", "RoomExecution",
              "RoomMemory", "RoomWriteback", "RoomReturns", "RoomTrace", "RoomStores",
              "RoomComplete", "RoomLedger"}
    generated = set(names) | {"RoomEntry", "RoomCore", "RoomIteration"}
    require((generated | common) == modules.keys(), "unexpected batch module inventory")
    for name in modules.keys() - generated:
        path = name + ".lean"
        expect("trusted " + name, report["source"][path], digest(HERE / path))
    proof = report["capacity"]
    expect("capacity manifest", proof["manifest_sha256"], MANIFESTS["room-run"])
    raw = mixes.arm.linked(run / "measure")
    core, record = room_core.generate(run / "package", root / "pay-run/package", True)
    loop, paths = verify.arm.generated("room", raw, "RoomIteration.lean.in")
    for name, text in [("RoomCore.lean", core), ("RoomIteration.lean", loop)]:
        expect("generated " + name, report["source"][name], verify.digest(text.encode()))
    expect("projected Core", proof["core"], record)
    expect("row paths", proof["iteration"], paths)
    entry = proof["entry"]
    expect("selector image", [entry["instructions"], entry["image_sha256"], entry["body_sha256"],
                              entry["module_sha256"]],
           [290, digest(run / "measure"), verify.digest(raw),
            report["source"]["RoomEntry.lean"]])
    check_entry(folder, entry, raw)
    driver = {}
    verify.check_driver(run, driver, folder)
    for key, value in driver.items():
        expect("capacity " + key, proof[key], value)
    calls = proof["driver"]["calls"]
    require(len(calls) == 16 and all(report[key]["driver"]["calls"] == calls
                                    for key in ("original", "carry", "payment")),
            "different measured ranges")
    expect("batch address", entry["address"], proof["wrapper"]["target"])


def check_controls(root):
    # Read only the names from the regenerated driver. Never import or run it.
    driver = (root / "package/rejection/mutants.py").read_text(encoding="utf-8")
    names = re.findall(r"""^\s*(?:\{'name': '|name=")([\w-]+)""", driver, re.MULTILINE)
    log = (root / "checks/source-mutations.log").read_text(encoding="utf-8").splitlines()
    require(len(names) == len(set(names)) == 38, "wrong mutation inventory")
    expect("source mutations", [line.split("\t")[:3] for line in log],
           [["baseline", "ACCEPTED", "exit=0"]] + [[name, "REJECTED", "exit=1"] for name in names])
    controls = load(root / "checks/controls.json")
    expect("projection controls", [controls["count"], len(set(controls["rejected"])), controls["core"],
                                   controls["ofuda_sha256"], controls["linked_sha256"],
                                   controls["headroom_sha256"]],
           [21, 21, carry_run.RELEASES["room"]["core"], carry_run.RELEASES["room"]["receipt"], mixes.room_fixture(root / "room-run").body, mixes.HEADROOM])
    inputs = load(root / "checks/input-controls.json")
    expect("input controls", [inputs["archives"], inputs["count"], len(set(inputs["rejected"])),
                              inputs["uuid_changes_accepted"]], [4, 7, 7, 2])
    folder = root / "memory-controls"
    # Saved logs have no independent exit-code files. Reconstruct the same
    # edits and require every error to be local to its changed module.
    expected = json.loads(verify.run_checker("reconciliation/column_controls",
                                            ["archive", HERE, root / "room-proof", folder], []))
    expect("memory controls", load(folder / "report.json"), expected)
    return sum(row["rejected"] for row in expected)


def input_controls(root, base, payment, tools):
    """Validate the releases before bypassing their outer hashes in scratch copies."""
    for run, total, fixture in [(base, 844, mixes.rebuilt_fixture),
                                (payment, pay_verify.TOTAL, mixes.pay_fixture),
                                (root, carry_run.RELEASES["room"]["total"], mixes.room_fixture)]:
        verify.inputs(run, tools, expected_obligations=total)
        body = mixes.check_inputs(run, fixture(run))
    rejected = []
    with TemporaryDirectory(prefix="room-controls-") as tmp:
        work = Path(tmp)
        current = shutil.copytree(root, work / "run", symlinks=True)
        verify.inventory(current)
        package = current / "package"

        def project():
            with TemporaryDirectory(dir=work) as stage:
                return carry_run.project("room", package, base, Path(stage) / "expected", payment)

        pristine = project()
        delta = pristine["comparison"]
        expect("goal transitions", [len(delta[k]) for k in ("changed", "added", "removed")],
               [1052, 583, 110])
        receipt = verify.project_controls("room", package, project, rejected)
        previous = (payment / receipt.relative_to(current)).read_bytes()
        changed = json.loads(verify.mutation("payment", previous))
        with verify.rejects(rejected, "payment receipt order", "payment receipt"):
            carry_run.compare_goals(changed, load(receipt), "room")

        matched = mixes.matching_reference(current, mixes.MATCHED)
        mixes.matching_reference(current, mixes.HEADROOM)
        for name, label, reason, data in verify.edits(
                "room", (current / "measure").read_bytes(), body,
                (current / "kernel.c").read_bytes(), (current / "kernel.o").read_bytes(), matched):
            with verify.rehashed(current, name, data):
                with verify.rejects(rejected, label, reason):
                    mixes.check_inputs(current, mixes.room_fixture(current))
                if name == "selfcheck.rs":
                    with verify.rejects(rejected, "original Rust reference", "different Rust reference"):
                        mixes.matching_reference(current, mixes.HEADROOM)

        templates = ("matched.rs", "room.rs")
        for name in templates:
            shutil.copyfile(mixes.HERE / name, work / name)
        with patch.object(mixes, "HERE", work):
            reference = mixes.matching_reference(current, mixes.HEADROOM)
            for name, label, reason, data in verify.edits(
                    "references", *((work / name).read_bytes() for name in templates)):
                require(name in templates, "unknown Rust template")
                with verify.edited(work / name, data), verify.rejects(rejected, label, reason):
                    mixes.matching_reference(current, mixes.HEADROOM)
        require(verify.digest(reference) == mixes.HEADROOM, "unexpected headroom reference")
        require(mixes.check_inputs(current, mixes.room_fixture(current)) == body,
                "different linked code after controls")
        expect("restored projection", project(), pristine)
    return {"core": pristine["core"], "ofuda_sha256": pristine["ofuda_sha256"],
            "linked_sha256": verify.digest(body), "headroom_sha256": mixes.HEADROOM,
            "rejected": rejected, "count": len(rejected)}


def archive_inputs(base, carry, payment, archive, tools):
    """Exercise the snapshot and projection stages without a build or certificate replay."""
    rejected = []
    with TemporaryDirectory(prefix="batch-inputs-") as tmp:
        work = Path(tmp)

        def linked_digest(root, info, directory):
            return {"function_sha256": verify.digest(verify.arm.linked(root / "measure"))}

        stage = work / "stage"
        with patch.object(verify, "replay", return_value={}), \
                patch.object(verify, "rebuild", side_effect=linked_digest), \
                patch.object(carry_run, "project", wraps=carry_run.project) as projection:
            report = carry_run.variant("room", archive, tools, stage, base=base, payment=payment)
        original, current, previous = (stage / k for k in ("base", "archive", "payment"))
        projection.assert_called_once_with("room", current / "package", original, stage / "expected", previous)
        expect("payment snapshot", report["payment_manifest_sha256"], mixes.digest(previous / "manifest.json"))
        variant = shutil.copytree(carry, work / "carry", symlinks=True)
        verify.inputs(variant, tools, expected_obligations=carry_run.TOTAL)
        carry_run.check_source(variant / "package", original, work / "expected")
        body = mixes.check_inputs(variant, mixes.carry_fixture(variant))

        release = Path("package/target/release") / source.PACKAGE
        receipt = release.with_suffix(".ofuda")
        blob = next((current / release.with_suffix(".evidence")).iterdir())
        for name, data, label, reason in [
            (blob.relative_to(current), blob.read_bytes() + b" ", "reindexed evidence", "evidence digest mismatch"),
            (receipt, verify.mutation("reassign", (current / receipt).read_bytes()),
             "reassigned evidence", "evidence inventory mismatch"),
        ]:
            with verify.rehashed(current, name.as_posix(), data), verify.rejects(rejected, label, reason):
                verify.inputs(current, tools, expected_obligations=carry_run.RELEASES["room"]["total"])

        before, after = [(folder / receipt).read_bytes() for folder in (original, variant)]
        reversed_base = json.loads(verify.mutation("payment", before))
        with verify.rejects(rejected, "baseline order", "baseline receipt"):
            carry_run.compare_goals(reversed_base, json.loads(after))
        altered = json.loads(verify.mutation("added", before, after))
        with verify.rejects(rejected, "new carry goal", "carry receipt"):
            carry_run.compare_goals(json.loads(before), altered)

        for name, label, reason, data in verify.edits(
                "carry", (variant / "measure").read_bytes(), body,
                (variant / "kernel.c").read_bytes(), (variant / "kernel.o").read_bytes()):
            with verify.rehashed(variant, name, data), verify.rejects(rejected, label, reason):
                carry_verify.join(original, variant, work)

        accepted = 0
        for run, fixture in [(original, mixes.rebuilt_fixture), (variant, mixes.carry_fixture)]:
            expected = mixes.check_inputs(run, fixture(run))
            alternate = verify.mutation("uuid", (run / "measure").read_bytes())
            with verify.rehashed(run, "measure", alternate):
                require(mixes.check_inputs(run, fixture(run)) == expected, "relink changed body")
                accepted += 1
    return {"archives": 4, "uuid_changes_accepted": accepted, "rejected": rejected, "count": len(rejected)}


def chain_controls(primary, chain):
    room_chain.check(primary, chain)
    rejected = []
    with TemporaryDirectory(prefix="chain-tests-") as temp:
        root = shutil.copytree(chain, Path(temp) / "chain", symlinks=True)
        verify.inventory(root)
        first, repeat = root / "first", root / "repeat"
        for name, label, reason, data in verify.edits(
                "chain", (primary / "selfcheck.rs").read_bytes(), (root / "main.rs").read_bytes(),
                (root / "kernel.o").read_bytes(), (repeat / "manifest.json").read_bytes()):
            with verify.rehashed(root, name, data), verify.rejects(rejected, label, reason):
                room_chain.check(primary, root)

        with (verify.edited(repeat / "trials.csv", (first / "trials.csv").read_bytes()),
              verify.edited(repeat / "measurement.log", (first / "measurement.log").read_bytes()),
              verify.rehashed(root, "repeat/manifest.json", (first / "manifest.json").read_bytes()),
              verify.rejects(rejected, "duplicated run", "duplicate trial data")):
            room_chain.check(primary, root)
    return {"count": len(rejected), "rejected": rejected}


def check(root):
    print(check_inventory(root), "archive file digests agree")
    projection = check_inputs(root)
    print("Four release manifests and the eight-file capacity package agree")
    times = check_measurements(root)
    check_edge(root)
    check_replay(root, projection, times)
    print("Matched the 1,635-goal replay report and the results for 4,674 boundary batches")
    report = load(root / "room-proof/report.json")
    expect("proof projection", report["projection"], projection)
    check_modules(root / "room-proof", report)
    check_sources(root, report)
    print(len(report["modules"]), "Lean modules, 38 rejected source edits and", check_controls(root),
          "rejected memory edits")
    expect("Linux builds and results", load(root / "checks/linux.json"), room_linux.check(root))
    print("Verified both Linux builds and compared all 35 result lines")
    print("Recomputed the primary run, 240 chained comparisons and 5,040 distribution pairs")
    print("Missed elapsed gates", ", ".join(MISSED))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--controls", action="store_true", help="run projection controls")
    mode.add_argument("--inputs", action="store_true", help="test the four input archives")
    mode.add_argument("--chain", type=Path, help="test the chained comparison directory")
    parser.add_argument("--carry", type=Path)
    for option in ("base", "payment", "tools", "output"):
        parser.add_argument("--" + option, type=Path)
    args = parser.parse_args()
    if args.carry and not args.inputs:
        parser.error("--carry requires --inputs")
    if args.output and not args.controls:
        parser.error("--output requires --controls")
    if args.inputs:
        if not all((args.base, args.carry, args.payment, args.tools)):
            parser.error("--inputs requires --base, --carry, --payment and --tools")
        result = archive_inputs(args.base, args.carry, args.payment, args.archive, args.tools)
        print(json.dumps(result, sort_keys=True))
    elif args.controls:
        if not all((args.base, args.payment, args.tools)):
            parser.error("--controls requires --base, --payment and --tools")
        if args.output and args.output.exists():
            parser.error("--output must be a new file")
        report = input_controls(args.archive, args.base, args.payment, args.tools)
        text = json.dumps(report, indent=2, sort_keys=True)
        if args.output:
            with args.output.open("x", encoding="utf-8") as out:
                out.write(text + "\n")
        print(text)
    elif any((args.base, args.payment, args.tools)):
        parser.error("--base, --payment and --tools require --inputs or --controls")
    elif args.chain:
        print(json.dumps(chain_controls(args.archive, args.chain), sort_keys=True))
    else:
        check(args.archive)

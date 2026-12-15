#!/usr/bin/env python3
"""Recompute retained data using trusted readers. No archive binaries or
Lean objects are loaded. Use closure_verify.py for fresh kernel checks.
"""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

if __package__:
    from . import closure_verify as proof
else:
    import closure_verify as proof

import count_runs
import p4_native_tests
import p4_smoke

expect, require = proof.expect, proof.require
digest, load = proof.digest, proof.load
VALIDATION = "89dc1814581c0c86bf21fa261cba3668a5f92353bb5ba79d2b27f8572d9799b8"
CALLER = "0743a3af6c84a22cb6e1f5b1dc75fd7cbe48a61d4a7ba101041825b9b7c2e150"
LOCAL = "8f801b073ea6c1b0dc7aade945df87f06a367f784b1f545d88b669bb41a2feab"
SMOKE = "07803a24f37c20edafc3c4f28fd143695e9066b2d55095c03268ab2718d9cd2f"


def proofs(root):
    base, folder = root / "validation", root / "closure-proof"
    prev = base / "count-proof"
    with TemporaryDirectory(prefix="closure-source-") as tmp:
        expected = proof.generate(base, prev, Path(tmp))
    saved = load(folder / "report.json")
    expect("Rust caller and controls", {k: v for k, v in saved.items() if k != "modules"}, expected)
    names = set(proof.PRINTS)
    files = {"report.json"} | {name + ext for name in names for ext in (".log", ".olean", ".lean")}
    inventory = proof.verify.inventory(folder)
    require(saved["modules"].keys() == names and inventory.keys() == files,
            "different closure module inventory")
    # Bind even the retained .olean bytes without loading them into Lean.
    canonical = proof.previous.count_run.source.canonical
    expect("retained caller files", proof.verify.digest(canonical(inventory)), CALLER)
    for path, pin in expected["source"].items():
        expect("closure source " + path, inventory[path], pin)
    earlier = [load(base / name / "report.json")["modules"] for name in ("grouped-proof", "count-proof")]
    version = earlier[-1]["CountLedger"]["lean"]
    for name, item in saved["modules"].items():
        expect("Lean log " + name, item, {"lean": version, "theorems": proof.dependencies(folder, name)})
    all_modules = [*earlier, saved["modules"]]
    counts = [len(group) for group in all_modules]
    targets = [sum(len(m["theorems"]) for m in group.values()) for group in all_modules]
    expect("module counts", counts, [54, 8, 11])
    expect("dependency counts", targets, [166, 50, 51])
    print(sum(counts), "modules and", sum(targets), "named dependency reports")
    controls = expected["controls"]
    print("Six linked callers,", controls["rejected"], "one-bit changes rejected and",
          len(controls["movz_widths"]), "equivalent MOVZ widths")


def measurements(root):
    base = root / "validation"
    run = base / "count-run"
    report = count_runs.check(run, root / "local")
    expect("additional timing report", digest(root / "local.json"), LOCAL)
    expect("additional paired comparisons", load(root / "local.json"), report)
    expect("additional table", (root / "local.md").read_text(), count_runs.markdown(report))
    # The primary Rust comparison appears in three reports. Count it once.
    paths = [run, base / "paired/count-first", base / "paired/grouped-first"]
    for campaign in (base, base / "recheck", root / "local"):
        slices = campaign / "comparisons/difference"
        paths.extend(d / label for d in (slices, slices / "chain") for label in ("first", "repeat"))
    expect("distinct trial streams", len({digest(d / "trials.csv") for d in paths}), 15)
    print("15 distinct trial files including 1,920 additional comparisons against matched Rust")
    print("Missed elapsed gates in the additional runs", ", ".join(report["missed"]))


def guests(root):
    pair = root / "p4"
    controls = p4_native_tests.check(root / "validation", pair=pair, count=True)
    expect("Linux kit checks", load(root / "p4-tests.json"), controls)
    smoke = p4_smoke.check(pair, root / "smoke")
    expect("retained guest summary", digest(root / "smoke.json"), SMOKE)
    expect("Linux consoles", load(root / "smoke.json"), smoke)
    print(len(controls["rejected"]), "kit controls and", sum(len(x["rejected"]) for x in smoke.values()),
          "console controls rejected")
    print("Both x86-64 guest harnesses passed the self-checks and matched all seven totals")


def compare_build(root, rebuilt):
    """Compare fresh proof files without importing either set of Lean objects."""
    previous = None
    modules = 0
    for name, link in (("grouped-proof", None), ("count-proof", "prior_sha256"),
                       ("closure-proof", "count_sha256")):
        saved = (root if name == "closure-proof" else root / "validation") / name
        fresh = rebuilt / name
        expected = proof.verify.inventory(saved)
        actual = proof.verify.inventory(fresh)
        report = load(saved / "report.json")
        if link:
            report[link] = previous
        else:
            # Only the two early objdump invocations retain a temporary
            # directory. Compare the complete instruction listing and
            # require the report to bind its exact, unmodified bytes.
            def listing(path):
                raw = path.read_bytes()
                heading = re.compile(rb"\A\n/[^\n]+/image:\tfile format mach-o arm64\n")
                match = heading.match(raw)
                require(match is not None, "missing ARM64 listing heading")
                return raw[match.end():]

            for filename in ("room-changed.txt", "room-llvm.txt"):
                require(listing(fresh / filename) == listing(saved / filename),
                        "changed disassembly " + filename)
                report["source"][filename] = expected[filename] = actual[filename]
        expect(name + " rebuilt report", load(fresh / "report.json"), report)
        previous = expected["report.json"] = actual["report.json"]
        require(actual == expected, "changed proof files in " + name)
        modules += len(report["modules"])
    print(modules, "rebuilt Lean sources, objects and dependency logs agree byte for byte")


def check(root, rebuilt=None):
    print(proof.previous.room.check_inventory(root), "files agree with the inventory")
    base = root / "validation"
    expect("prior inventory", digest(base / "SHA256SUMS"), VALIDATION)
    proof.previous.check(base)
    proofs(root)
    measurements(root)
    guests(root)
    if rebuilt is not None:
        compare_build(root, rebuilt)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--rebuilt", type=Path, help="also compare a fresh closure_verify.py output")
    args = parser.parse_args()
    check(args.archive, args.rebuilt)

#!/usr/bin/env python3
"""Rebuild the count-first proof and certify its 281-word Rust caller.

Use a trusted Lean 4.30.0 bin directory, llvm-objdump and matching local
compiler tools. Only fresh outputs from this invocation are used as imports.
"""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

if __package__:
    from . import arm, count_archive as previous
else:
    import arm
    import count_archive as previous

HERE = Path(__file__).resolve().parent
expect, require = previous.expect, previous.require
verify, digest, load = previous.verify, previous.digest, previous.load
RUNS = ("run", "carry", "pay-run", "room-run", "grouped-run", "count-run")
PRINTS = {
    "ClosureFrame": "spBounds stableStep outsideFrame initial observe restore result",
    "ClosureCalls": "ranges linked arguments lowByte checked rejected firstFailure stop",
    "ClosureReturn": "restored afterStores values",
    "ClosureBridge": "resumes linked",
    "ClosureMemory": "splitStack separation backing Header.keep Header.store launch",
    "ClosureSequence": "bindings execute",
    "ClosureResult": "outside million",
    "ClosureAcceptance": "fits noTruncation calls allRows sound iffValid",
    "ClosureImage": "endian bound common destinations success assertion Controls.missedRow Controls.widths",
    "ClosurePreserve": "adapter untouched restored reached",
    "ClosureVerdict": "accepted exactlyValid failedPrefix",
}


def extract(folder, manifest):
    """Match both linked symbols and the terminal assertion call."""
    path = folder / "measure"
    expect("release " + folder.name, digest(folder / "manifest.json"), manifest)
    expect("measured image", digest(path), load(folder / "manifest.json")["files"]["measure"])
    binary = arm.Image(path)
    start, body = arm.unique(binary, "_4main6corpus3runs_0B5_")
    adapter, raw = arm.unique(binary, "_4main6corpus3ffi12record_batch")
    src, dest, linked = verify.arm.adapter_link(path)
    require(src == adapter and raw == linked, "inconsistent adapter bytes")
    [panic] = [s for s in binary._symbols if "4core9panicking13assert_failedTyhE" in s]
    target = binary.address(panic)
    for pc, data in ((start, body), (adapter, raw)):
        require(not any(pc - 8 < fix < pc + len(data) for fix in binary.patches),
                "runtime patch overlaps a measured instruction")
    require(target % 4 == 0 and binary.function(target)[0] == panic, "ambiguous assertion entry")
    calls = arm.timing_calls(body, start, adapter, target)
    return body, {"start": start, "adapter": adapter, "panic": target, "calls": [list(c) for c in calls],
                  "sha256": verify.digest(body), "adapter_sha256": verify.digest(raw),
                  "surround": verify.digest(raw[:284] + raw[288:]), "batch": dest,
                  "bl": int.from_bytes(raw[284:288], "little")}


def generate(root, prev, out):
    manifest = {**previous.room.MANIFESTS, "grouped-run": previous.prior.MANIFEST,
                "count-run": previous.MANIFEST}
    reports, bodies = {}, {}
    for name in RUNS:
        bodies[name], reports[name] = extract(root / name, manifest[name])
    current = reports["count-run"]
    old = load(prev / "report.json")
    expect("prior caller", [hex(current["start"]), current["sha256"], current["calls"]],
           [old["driver"][k] for k in ("timed_entry", "sha256", "calls")])
    expect("adapter binding", [hex(current["adapter"]), current["adapter_sha256"]],
           [old["call"][k] for k in ("start", "adapter_sha256")])
    images = b"".join(bodies[name] for name in RUNS)
    bindings = json.dumps([reports[name] for name in RUNS]).encode()
    result = json.loads(arm.run_checker(arm.TIMED, ["family"], [images, bindings],
                                        trailing=[HERE / "ClosureImage.lean.in"]))
    (out / "ClosureImage.lean").write_text(result["source"])
    for name in PRINTS:
        if name != "ClosureImage":
            shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
    return {"images": reports, "controls": result["controls"], "source": verify.inventory(out),
            "count_sha256": digest(prev / "report.json")}


def dependencies(directory, name):
    """One explicit, ordered axiom report for each named proof."""
    lines = (directory / (name + ".log")).read_text().splitlines()
    targets = PRINTS[name].split()
    expect("number of declarations " + name, len(lines), len(targets))
    for target, line in zip(targets, lines):
        prefix = f"'NiuePay.A64.{name}.{target}' "
        allow = ("does not depend on any axioms", "depends on axioms: [propext]",
                 "depends on axioms: [propext, Quot.sound]",
                 "depends on axioms: [propext, Classical.choice, Quot.sound]")
        require(line.startswith(prefix) and line[len(prefix):] in allow,
                "unrecognized dependencies " + line)
    return lines


def extend(root, parent, lean_bin):
    """Use only the fresh dependency tree from the current maintainer run."""
    earlier, prev, out = (parent / d for d in ("grouped-proof", "count-proof", "closure-proof"))
    out.mkdir()
    headers = [(folder, load(folder / "report.json")) for folder in (earlier, prev)]
    expect("base proof", headers[1][1]["prior_sha256"], digest(earlier / "report.json"))
    expect("prior lengths", [len(header["modules"]) for _, header in headers], [54, 8])
    version = headers[1][1]["modules"]["CountLedger"]["lean"]
    report = generate(root, prev, out)
    result = report["modules"] = {}
    with tempfile.TemporaryDirectory(prefix="closure-lean-") as tmp:
        work = Path(tmp)
        for folder, header in headers:
            for path, pin in header["source"].items():
                expect("earlier source " + path, digest(folder / path), pin)
            for name, item in header["modules"].items():
                expect("earlier Lean version", item["lean"], version)
                path = name + ".olean"
                require(not (work / path).exists(), "duplicate import " + name)
                shutil.copyfile(folder / path, work / path)
        for name in PRINTS:
            path = name + ".lean"
            shutil.copyfile(out / path, work / path)
            expect("compilation source", digest(work / path), report["source"][path])
            try:
                info = verify.prove([name], {}, work, lean_bin)
            finally:
                log = work / (name + ".log")
                if log.exists():
                    shutil.copyfile(log, out / log.name)
            expect("Lean version", info["lean"], version)
            info["theorems"] = dependencies(out, name)
            result[name] = info
            shutil.copyfile(work / (name + ".olean"), out / (name + ".olean"))
    expect("retained sources", {p: digest(out / p) for p in report["source"]}, report["source"])
    (out / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Verified 73 modules including the 281-word Rust closure and 16 calls.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "tools", "output", "lean-bin"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--objdump", type=Path)
    args = p.parse_args()
    root = args.archive.resolve()
    out = args.output.resolve()
    command = [sys.executable, "-OB", HERE / "count_verify.py", "--archive", root,
               "--output", out, "--tools", args.tools, "--lean-bin", args.lean_bin]
    if args.objdump:
        command += ["--objdump", args.objdump]
    subprocess.run(command, check=True)
    extend(root, out, args.lean_bin.resolve())


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Rebuild the count-first proof and certify its 281-word Rust caller.

Use a trusted Lean 4.30.0 bin directory, llvm-objdump and matching local
compiler tools. Only fresh outputs from this invocation are used as imports.
"""
import argparse
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

if __package__:
    from . import count_archive as previous, driver
else:
    import count_archive as previous
    import driver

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
# Instruction index and single changed bit. Include each instruction of
# the first block, both extended literal forms, and the shared assertion.
EDITS = {14: 5, 15: 5, 16: 16, 17: 5, 18: 5, 19: 0, 20: 0, 21: 0,
         22: 0, 23: 0, 24: 16, 25: 5, 26: 10, 27: 5, 32: 16, 46: 5, 50: 5,
         54: 5, 56: 5, 248: 6, 249: 0, 254: 5, 258: 5, 260: 5, 278: 0, 279: 0, 280: 0}


def extract(folder, manifest):
    """Match both linked symbols and the terminal assertion call."""
    path = folder / "measure"
    expect("release " + folder.name, digest(folder / "manifest.json"), manifest)
    expect("measured image", digest(path), load(folder / "manifest.json")["files"]["measure"])
    binary = driver.arm.Image(path)
    start, body = driver.unique(binary, "_4main6corpus3runs_0B5_")
    adapter, raw = driver.unique(binary, "_4main6corpus3ffi12record_batch")
    src, dest, linked = verify.wrapper.linked(path)
    require(src == adapter and raw == linked, "inconsistent adapter bytes")
    [panic] = [s for s in binary._symbols if "4core9panicking13assert_failedTyhE" in s]
    target = binary.address(panic)
    for pc, data in ((start, body), (adapter, raw)):
        require(not any(pc - 8 < fix < pc + len(data) for fix in binary.patches),
                "runtime patch overlaps a measured instruction")
    require(target % 4 == 0 and binary.function(target)[0] == panic, "ambiguous assertion entry")
    pcs = struct.unpack("<281I", body)
    calls = driver.read(pcs, start, adapter, target)
    return body, {"start": start, "adapter": adapter, "panic": target, "calls": [list(c) for c in calls],
                  "sha256": verify.digest(body), "adapter_sha256": verify.digest(raw),
                  "surround": verify.digest(raw[:284] + raw[288:]), "batch": dest,
                  "bl": int.from_bytes(raw[284:288], "little")}


def controls(words, data):
    """Classify all one-bit changes with the independent procedural reader."""
    inputs = data["start"], data["adapter"], data["panic"]
    calls = driver.read(words, *inputs)
    widths = []
    alt = list(words)
    for pc, word in enumerate(words):
        for bit in range(32):
            changed = list(words)
            changed[pc] ^= 1 << bit
            try:
                decoded = driver.read(changed, *inputs)
            except ValueError:
                continue
            require(bit == 31 and (word >> 21) in (0x294, 0x694) and decoded == calls,
                    f"unexpected accepted word at {pc}, bit {bit}")
            widths.append(pc)
            alt[pc] = changed[pc]
    require(len(widths) == 42 and driver.read(alt, *inputs) == calls, "MOVZ variants disagree")
    return alt, {"rejected": len(words) * 32 - len(widths), "movz_widths": widths,
                 "lean_edits": [[k, v] for k, v in EDITS.items()]}


def generate(root, prev, out):
    manifest = {**previous.room.MANIFESTS, "grouped-run": previous.prior.MANIFEST,
                "count-run": previous.MANIFEST}
    reports, bodies = {}, {}
    for name in RUNS:
        bodies[name], reports[name] = extract(root / name, manifest[name])
    current = reports["count-run"]
    raw = bodies["count-run"]
    old = load(prev / "report.json")
    expect("prior caller", [hex(current["start"]), current["sha256"], current["calls"]],
           [old["driver"][k] for k in ("timed_entry", "sha256", "calls")])
    expect("adapter binding", [hex(current["adapter"]), current["adapter_sha256"]],
           [old["call"][k] for k in ("start", "adapter_sha256")])
    family, targets = [], []
    for name in RUNS:
        row = reports[name]
        for key in ("start", "adapter", "surround", "calls"):
            expect(name + " " + key, row[key], current[key])
        require(bodies[name][:-4] == raw[:-4], "different caller before assertion BL")
        targets.append(f"({hex(row['bl'])}, {hex(row['batch'])})")
        tail = ", ".join(map(str, bodies[name][-4:]))
        family.append(f"(bytes.take 1120 ++ [{tail}], {hex(row['panic'])})")
    words = struct.unpack("<281I", raw)
    alt, changes = controls(words, current)
    edits = [f"example : agrees (image.set {pc} {hex(words[pc] ^ (1 << bit))}) = false := by rfl"
             for pc, bit in EDITS.items()]
    code = (HERE / "ClosureImage.lean.in").read_text()
    for key, text in {
            "FIRST": hex(current["start"]), "PANIC": hex(current["panic"]),
            "BYTES": ", ".join(map(str, raw)), "WORDS": ", ".join(map(hex, words)),
            "FAMILY": ",\n  ".join(family), "EDITS": "\n".join(edits),
            "TARGETS": ", ".join(targets), "ALTERNATE": ", ".join(map(hex, alt))}.items():
        token = "@" + key + "@"
        require(code.count(token) == 1, "expected placeholder " + token)
        code = code.replace(token, text)
    (out / "ClosureImage.lean").write_text(code)
    for name in PRINTS:
        if name != "ClosureImage":
            shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
    return {"images": reports, "controls": changes, "source": verify.inventory(out),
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

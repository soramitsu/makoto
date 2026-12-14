#!/usr/bin/env python3
"""Inventory the two archived headroom Linux runs offline. No binaries are executed."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

import linux
import linux_elf


MANIFEST = "440e5b231b186d6b3bb06f1ea5e8c7bc34a20f2952ed1f764747f5fd3edebb6e"
# Pin linux.py's output through the QEMU command. This includes the tool
# versions, build flags and hashes of the binaries, kernel, BusyBox and RAM disk.
BUILDS = {
    "arm64": ("aarch64", "1984257fafa78a0862801e8f6d007d63ee6324fc3244aa99ece91fa203d2bd04"),
    "amd64": ("x86_64", "e070f3cfc4ce20efb199b36140a83da16b94c4772b4738e0f0ae8633534f4c6a"),
}
RESULTS = "05882a3598018d2e78c01ea5950623efae6a53badf9a41fa2a52ab268e3c0a82"
SOURCES = ("kernel.c", "selfcheck.rs", "oracles.rs", "timing.rs")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def release(archive):
    run = archive / "room-run"
    manifest = run / "manifest.json"
    require(digest(manifest) == MANIFEST, "unexpected headroom release manifest")
    files = json.loads(manifest.read_bytes())["files"]
    ofuda = "package/target/release/niue_fee_reconciliation.ofuda"
    for name in (*SOURCES, ofuda):
        require(digest(run / name) == files[name], "changed release input " + name)
    count = len(json.loads((run / ofuda).read_bytes())["obligations"])
    require(count == 1635, "unexpected obligation count")
    return {"manifest": MANIFEST, "ofuda": files[ofuda], "obligations": count,
            "sources": {name: files[name] for name in SOURCES}}


def artifacts(root, name, sources):
    target, expected = BUILDS[name]
    directory = root / name
    log = (root / (name + ".log")).read_text()
    command = re.search(r"^qemu-system-" + target + r" -machine .+\n", log, re.M)
    require(command, "missing QEMU command for " + target)
    header, transcript = log[:command.end()], log[command.end():]
    require(sha256(header.encode()).hexdigest() == expected, "changed build log for " + target)
    hashes = {n: h for h, n in re.findall(r"^([0-9a-f]{64}) (\S+)$", header, re.M)}
    for n, value in sources.items():
        require(hashes[n] == value, f"{target} source differs from the release for {n}")
    require(hashes["linux.rs"] == digest(linux.HERE / "linux.rs"), "changed guest driver")
    for n in (*SOURCES, "linux.rs", "kernel.o", "check", "control", "initramfs.cpio"):
        require(digest(directory / n) == hashes[n], f"changed {target} input {n}")

    functions = linux_elf.functions(directory / "kernel.o", target=target, relocatable=True)
    for program in ("check", "control"):
        linked = linux_elf.functions(directory / program, target=target)
        require(linked == functions, f"{target} linked functions differ in {program}")
    exports = {key: {"bytes": len(data), "sha256": sha256(data).hexdigest()}
               for key, data in functions.items()}
    return {"build_sha256": expected, "inputs": hashes, "exports": exports}, transcript


def results(console, target, transcript):
    # linux.py prints the decoded console with one extra newline after QEMU exits.
    text = console.read_text()
    require(transcript == text + "\n", "console differs from driver log for " + target)
    linux.check_console(text, target)
    lines = text.splitlines()
    rows = lines[lines.index("guest-" + target) + 1:lines.index("control-1") + 1]
    require(len(rows) == 35 and sha256(("\n".join(rows) + "\n").encode()).hexdigest() == RESULTS,
            "unexpected test transcript for " + target)
    return rows


def check(archive):
    report = release(archive)
    root = archive / "linux"
    rows = {}
    for name, (target, _) in BUILDS.items():
        info, transcript = artifacts(root, name, report["sources"])
        console = root / name / "console.log"
        rows[target] = results(console, target, transcript)
        report[target] = dict(info, console_sha256=digest(console))
    require(rows["aarch64"] == rows["x86_64"], "Linux results disagree")
    report["same_lines"] = len(rows["aarch64"])
    report["results"] = rows["aarch64"]
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True, help="7f2d9dfc-room directory")
    args = parser.parse_args()
    print(json.dumps(check(args.archive), indent=2, sort_keys=True))

#!/usr/bin/env python3
"""Check a pinned release's two Linux runs offline. No binaries are executed."""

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
GROUPED_MANIFEST = "7b06daeb0a514e2629ceabb7eaa5117c3639ba633db519017ccc9c09e4b38c62"
GROUPED_BUILDS = {
    "arm64": ("aarch64", "ddaec5587b73384ae329db0e3323e16a40be373f866fb7f02e5ce698ddf8d2d7"),
    "amd64": ("x86_64", "bb5558b7c0b1c4dcab6fbeee9b915971bb5d9bea7f67f19a74c23672ef81380f"),
}
GROUPED_REPORT = "1fea5b3821241da6b766c627c5212b8e1d8a90fb8d2086282d784bfc31668df3"
COUNT_MANIFEST = "e7f6a5ba3f610795f842d41e04800fcb233eb31e89c9fb751bda79a98ef2f327"
COUNT_BUILDS = {
    "arm64": ("aarch64", "60c7cab472530f20998cbeef186b6fad0dd01b4b3408421eea1193a7f0d47e52"),
    "amd64": ("x86_64", "0cfc914c46795a4489877033e140d4cc2d6aafb52f24c9fcd7dba36ec8b23725"),
}
RESULTS = "05882a3598018d2e78c01ea5950623efae6a53badf9a41fa2a52ab268e3c0a82"
# The archived guest program. Each archive keeps its text beside the binaries.
GUEST = "bdab02ef0652940e53dfe586590b9b1ad0209a36d5c592f061ec8a36106a2596"
SOURCES = ("kernel.c", "selfcheck.rs", "oracles.rs", "timing.rs")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def release(archive, *, grouped=False, count=False):
    require(not (grouped and count), "select only one release")
    if count:
        run, expected = archive / "count-run", COUNT_MANIFEST
    elif grouped:
        run, expected = archive / "grouped-run", GROUPED_MANIFEST
    else:
        run, expected = archive / "room-run", MANIFEST
    manifest = (run / "manifest.json").read_bytes()
    require(sha256(manifest).hexdigest() == expected, f"unexpected {run.name} manifest")
    index = json.loads(manifest)
    if grouped or count:
        for tool in ("kamotsu", "makotoc"):
            require(digest(archive / "tools" / tool) == index["tools"][tool],
                    "changed release tool " + tool)
    files = index["files"]
    ofuda = "package/target/release/niue_fee_reconciliation.ofuda"
    for name in (*SOURCES, ofuda):
        require(digest(run / name) == files[name], "changed release input " + name)
    obligations = len(json.loads((run / ofuda).read_bytes())["obligations"])
    require(obligations == (1633 if grouped or count else 1635), "unexpected obligation count")
    return {"manifest": expected, "ofuda": files[ofuda], "obligations": obligations,
            "sources": {name: files[name] for name in SOURCES}}


def artifacts(root, name, sources, *, builds=BUILDS):
    target, expected = builds[name]
    directory = root / name
    log = (root / (name + ".log")).read_text()
    command = re.search(r"^qemu-system-" + target + r" -machine .+\n", log, re.M)
    require(command, "missing QEMU command for " + target)
    header, transcript = log[:command.end()], log[command.end():]
    require(sha256(header.encode()).hexdigest() == expected, "changed build log for " + target)
    hashes = {n: h for h, n in re.findall(r"^([0-9a-f]{64}) (\S+)$", header, re.M)}
    for n, value in sources.items():
        require(hashes[n] == value, f"{target} source differs from the release for {n}")
    require(hashes["linux.rs"] == GUEST, "changed guest driver")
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


def comparison(previous, current):
    """Compare the complete suite, including every broken-oracle diagnostic."""
    require(previous["results"] == current["results"] and
            previous["same_lines"] == current["same_lines"] == 35,
            "count-first results differ from the grouped release")
    batches = {}
    for target in linux_elf.MACHINES:
        before, after = previous[target], current[target]
        changed = {name for name, value in before["inputs"].items()
                   if after["inputs"].get(name) != value}
        require(before["inputs"].keys() == after["inputs"].keys() and
                changed == {"kernel.c", "kernel.o", "check", "control", "initramfs.cpio"},
                "unexpected Linux fixture changes for " + target)
        old, new = before["exports"], after["exports"]
        require(old.keys() == new.keys() == linux_elf.EXPORTS and
                {name for name in old if old[name] != new[name]} == {"record_batch"},
                "unexpected changed function set for " + target)
        batches[target] = {"grouped_bytes": old["record_batch"]["bytes"],
                           "count_bytes": new["record_batch"]["bytes"]}
    return {"grouped_report_sha256": GROUPED_REPORT, "same_lines": 35, "record_batch": batches}


def check(archive, *, grouped=False, count=False):
    report = release(archive, grouped=grouped, count=count)
    builds = COUNT_BUILDS if count else GROUPED_BUILDS if grouped else BUILDS
    root = archive / "linux"
    rows = {}
    for name, (target, _) in builds.items():
        info, transcript = artifacts(root, name, report["sources"], builds=builds)
        console = root / name / "console.log"
        rows[target] = results(console, target, transcript)
        report[target] = dict(info, console_sha256=digest(console))
    require(rows["aarch64"] == rows["x86_64"], "Linux results disagree")
    report["same_lines"] = len(rows["aarch64"])
    report["results"] = rows["aarch64"]
    if count:
        # Retain the exact earlier report with the new run. Only a separate
        # --grouped recheck needs the two earlier guest filesystems.
        data = (archive / "checks/grouped-linux.json").read_bytes()
        require(sha256(data).hexdigest() == GROUPED_REPORT, "changed grouped Linux report")
        previous = json.loads(data)
        for key, value in release(archive, grouped=True).items():
            require(previous[key] == value, "earlier release differs for " + key)
        report["comparison"] = comparison(previous, report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True, help="release directory with linux/")
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--grouped", action="store_true",
                        help="select the grouped release pins (default 7f2d9dfc-room)")
    choice.add_argument("--count", action="store_true",
                        help="check count-first and compare with the pinned grouped results")
    args = parser.parse_args()
    print(json.dumps(check(args.archive, grouped=args.grouped, count=args.count),
                     indent=2, sort_keys=True))

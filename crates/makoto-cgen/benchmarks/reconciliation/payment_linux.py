#!/usr/bin/env python3
"""Recheck or rerun the x86-64 Linux tests for the 1,162-obligation payment release."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess

import linux
import linux_elf


MANIFEST = "23d4eed9331fca9b410dd53a3ce3a224d403495ed090a603b134f73d995c5783"
BUILD_LOG = "d95194cd0d9b862bb8f58f125d527f25fb2354c9242da7cb9587ffad840cecc1"
ARM_CONSOLE = "f68a935bd6f9311942f698687b05169a360357ce154668c9f57d681d79112e3d"
QEMU = "qemu-system-x86_64"
VERSION = "QEMU emulator version 11.1.4"
PROGRAMS = ("check", "control")


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def record(path, data, checking):
    raw = (json.dumps(data, sort_keys=True, indent=2) + "\n").encode()
    if checking:
        require(raw == path.read_bytes(), f"unexpected {path}")
    else:
        path.write_bytes(raw)


def inputs(base, src, binary):
    archive = base / "pay-run"
    manifest = archive / "manifest.json"
    build = src / "linux-x86_64.log"
    require(digest(manifest) == MANIFEST, "unexpected payment manifest")
    require(digest(build) == BUILD_LOG, "unexpected x86-64 build log")
    files = json.loads(manifest.read_bytes())["files"]
    ofuda = "package/target/release/niue_fee_reconciliation.ofuda"
    require(digest(archive / ofuda) == files[ofuda], "changed payment Ofuda")
    count = len(json.loads((archive / ofuda).read_bytes())["obligations"])
    require(count == 1162, "unexpected obligation count")

    # The retained build log predates the successful guest. Use only its inputs.
    log = build.read_text()
    hashes = {name: sha for sha, name in re.findall(r"^([0-9a-f]{64}) (\S+)$", log, re.M)}
    require(VERSION in log.splitlines(), "unexpected QEMU version")
    for name in ("kernel.c", "selfcheck.rs", "oracles.rs", "timing.rs"):
        require(digest(archive / name) == files[name] == hashes[name], "changed source " + name)
    require(digest(src / "linux.rs") == hashes["linux.rs"], "changed Linux driver")
    for name, sha in hashes.items():
        if name not in ("kernel", "bb-amd64", "initramfs.cpio"):
            require(digest(binary / name) == sha, "changed x86-64 input " + name)

    exports = linux_elf.functions(binary / "kernel.o", relocatable=True)
    for program in PROGRAMS:
        require(linux_elf.functions(binary / program) == exports, "linked code differs in " + program)
    sources = [manifest, build, binary / "console.log", src / "linux-check.py",
               src / "linux.py", src / "linux.rs"]
    return {"inputs": hashes, "obligations": count, "version": VERSION,
            "sources": {str(p.relative_to(base)): digest(p) for p in sources},
            "exports": {k: {"bytes": len(v), "sha256": sha256(v).hexdigest()}
                        for k, v in exports.items()}}


def prepare(kernel, busybox, binary, out, hashes):
    require(digest(kernel) == hashes["kernel"], "unexpected Linux kernel")
    require(digest(busybox) == hashes["bb-amd64"], "unexpected static BusyBox")
    version = subprocess.check_output([QEMU, "--version"], text=True).splitlines()[0]
    require(version == VERSION, "unexpected QEMU version")
    out.mkdir()
    for program in PROGRAMS:
        shutil.copyfile(binary / program, out / program)
    linux.initramfs(out, busybox, PROGRAMS)
    require(digest(out / "initramfs.cpio") == hashes["initramfs.cpio"], "changed initramfs")
    return digest(Path(shutil.which(QEMU)))


def rows(path, arch):
    text = path.read_text()
    linux.check_console(text, arch)
    lines = text.splitlines()
    return lines[lines.index("guest-" + arch) + 1:lines.index("control-1") + 1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True, help="7f2d9dfc-payment directory")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", type=Path, help="check a completed run offline")
    mode.add_argument("--out", type=Path, help="run in a new output directory")
    parser.add_argument("--kernel", type=Path, help="archived build's amd64 bzImage")
    parser.add_argument("--busybox", type=Path, help="archived build's static amd64 BusyBox")
    parser.add_argument("--prepare-only", action="store_true", help="stop before booting QEMU")
    args = parser.parse_args()
    checking = args.check is not None
    if checking and (args.kernel or args.busybox or args.prepare_only):
        parser.error("--check takes only --archive and the evidence directory")
    if not checking and not (args.kernel and args.busybox):
        parser.error("--out requires --kernel and --busybox")

    base = args.archive.resolve()
    src = base / "linux/apple-21"
    binary = src / "linux-x86_64"
    arm = src / "linux-aarch64/console.log"
    require(digest(arm) == ARM_CONSOLE, "changed AArch64 console")
    info = inputs(base, src, binary)
    out = (args.check or args.out).resolve()
    inventory = out / "inputs.json"
    if checking:
        # The host executable and local kernel path are observations. Never run
        # a command read from the evidence directory or the archived scripts.
        observed = json.loads(inventory.read_bytes())
        args_recorded = observed["qemu"]
        require(isinstance(args_recorded, list) and "-kernel" in args_recorded[:-1],
                "missing kernel argument")
        kernel = args_recorded[args_recorded.index("-kernel") + 1]
        host = observed["qemu_sha256"]
        require(isinstance(kernel, str) and Path(kernel).is_absolute(), "invalid kernel path")
        require(re.fullmatch("[0-9a-f]{64}", host), "invalid QEMU digest")
    else:
        kernel = str(args.kernel.resolve())
        host = prepare(args.kernel, args.busybox, binary, out, info["inputs"])
    command = [QEMU, "-machine", "q35", "-accel", "tcg", "-cpu", "max",
               "-m", "1024M", "-smp", "1", "-kernel", kernel, "-initrd", "initramfs.cpio",
               "-nodefaults", "-nographic", "-monitor", "none", "-no-reboot", "-serial", "stdio",
               "-net", "none", "-append", "console=ttyS0 panic=1 loglevel=3 random.trust_cpu=on"]
    record(inventory, dict(info, qemu=command, qemu_sha256=host), checking)
    print("Verified payment sources and seven x86-64 functions in both programs.", flush=True)
    if args.prepare_only:
        print("Verified initramfs. Guest execution skipped.")
        return

    console = out / "console.log"
    if not checking:
        with console.open("xb") as stream:
            subprocess.run(command, cwd=out, stdin=subprocess.DEVNULL, stdout=stream,
                           stderr=subprocess.STDOUT, timeout=10800, check=True)
    lines = rows(console, "x86_64")
    require(lines == rows(arm, "aarch64"), "Linux guest results disagree")
    summary = [r for r in lines if r.startswith(("check-", "control-", "total ", "record_batch "))]
    record(out / "results.json", {"same_lines": len(lines), "qemu_exit": 0, "results": summary,
           "inputs_sha256": digest(inventory), "console_sha256": digest(console),
           "arm_console_sha256": digest(arm)}, checking)
    print(*summary, sep="\n")
    print(len(lines), "result lines agree with Linux AArch64")


if __name__ == "__main__":
    main()

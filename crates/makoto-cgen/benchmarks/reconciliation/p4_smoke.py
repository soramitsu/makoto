#!/usr/bin/env python3
"""Exercise both exact P4 executables in diskless x86-64 Linux guests.

The six trials only exercise the complete order cycle, totals and clock
readers. The runner deliberately exports no performance verdict or speed.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
from unittest.mock import patch

import linux
import p4_build
import p4_native

require = p4_build.require
KERNEL = "ed8f0dbdbefe3994093937f5ee934818ae902b88cb0b6bc423811c10d55b87b0"
BUSYBOX = "7ae95c260622412ceba6eb9f45d68f616cdc091a1d71d6c0a08b5875bb2c31dd"
BOOT = ["qemu-system-x86_64", "-machine", "q35", "-accel", "tcg", "-cpu", "max",
        "-m", "1024M", "-smp", "1", "-kernel", "kernel", "-initrd", "initramfs.cpio",
        "-nodefaults", "-nographic", "-monitor", "none", "-no-reboot",
        "-serial", "stdio", "-net", "none", "-append",
        "console=ttyS0 panic=1 loglevel=3 random.trust_cpu=on"]


def init(case, image):
    return f"""#!/bin/sh
export PATH=/bin
busybox mount -t proc proc /proc
busybox mount -t devtmpfs dev /dev
busybox mount -t sysfs sys /sys
echo machine-$(busybox uname -m)
echo p4-{case}-{image}
/measure 6 /trials.csv
echo status-$?
echo trials-begin
busybox cat /trials.csv
echo trials-end
busybox poweroff -f
""".encode("ascii")


def run(pair, root, kernel, busybox):
    inputs = p4_build.check_bundle(pair, count=True)
    require(p4_native.digest(kernel) == KERNEL and p4_native.digest(busybox) == BUSYBOX,
            "different guest kernel or BusyBox")
    root.mkdir()
    with tempfile.TemporaryDirectory(prefix="p4-smoke-") as tmp:
        # Stage serially so each init script names the exact measured binary.
        for case in p4_build.CASES:
            work = Path(tmp) / case
            work.mkdir()
            shutil.copyfile(kernel, work / "kernel")
            shutil.copyfile(pair / case / "measure", work / "measure")
            image = inputs["files"][case + "/measure"]
            require(p4_native.digest(work / "measure") == image and
                    p4_native.digest(work / "kernel") == KERNEL, "changed staged files")
            with patch.object(linux, "INIT", init(case, image)):
                linux.initramfs(work, busybox, ["measure"])

        def boot(case):
            with (root / (case + ".log")).open("xb") as f:
                subprocess.run(BOOT, cwd=Path(tmp) / case, check=True, stdout=f, timeout=5400)
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(boot, p4_build.CASES))
    return check(pair, root)


def transcript(raw, case, image):
    text = raw.decode("utf-8").replace("\r\n", "\n")
    marker = f"machine-x86_64\np4-{case}-{image}\n"
    require(text.count(marker) == 1, "wrong guest or program")
    body = text.split(marker, 1)[1]
    require(body.count("\nstatus-") == 1 and body.count("trials-begin\n") == 1 and
            body.count("trials-end\n") == 1, "incomplete smoke test")
    log, tail = body.split("status-", 1)
    status, csv = tail.split("\ntrials-begin\n")
    require(status in ("0", "2"), "guest program failed")
    csv = csv.split("trials-end\n", 1)[0]
    with tempfile.TemporaryDirectory(prefix="p4-record-") as tmp:
        folder = Path(tmp)
        files = {"measurement.log": log.encode(), "trials.csv": csv.encode()}
        for name, data in files.items():
            (folder / name).write_bytes(data)
        result = p4_native.timing.check(folder, {
            "format": 1, "samples": 6, "thread_cpu": True, "exit": int(status),
            "files": {name: sha256(data).hexdigest() for name, data in files.items()}})
    return {"image": image, "console": sha256(raw).hexdigest(),
            **{k: result[k] for k in ("checks", "samples", "cycles", "totals", "receipts")}}


def checked(raw, case, image):
    result = transcript(raw, case, image)
    status = b"status-0" if b"status-0" in raw else b"status-2"
    other = b"status-2" if status == b"status-0" else b"status-0"
    rejected = []
    for label, before, after, reason in [
        ("image", image.encode(), b"unknown", "wrong guest or program"),
        ("checks", b"checks, 0 mismatches", b"checks, 1 mismatch", "self-check transcript"),
        ("totals", b"all seven totals agree: (", b"all seven totals agree: (0", "line 12"),
        ("order", b"1,MCR,1000000,", b"1,CRM,1000000,", "execution order"),
        ("clock", b"makoto_cpu_ns,", b"makoto_ns,", "clock columns"),
        ("duration", b"6,CMR,1000000,", b"6,CMR,1000000,0", "invalid nanoseconds"),
        ("status", status, other, "manifest exit disagrees"),
        ("incomplete", b"trials-end", b"", "incomplete smoke test"),
    ]:
        require(raw.count(before) == 1, "ambiguous control " + label)
        try:
            transcript(raw.replace(before, after), case, image)
        except ValueError as exc:
            require(reason in str(exc), f"unexpected rejection for {label}: {exc}")
            rejected.append(label)
        else:
            raise ValueError("accepted changed " + label)
    return {**result, "rejected": rejected}


def check(pair, root):
    inputs = p4_build.check_bundle(pair, count=True)
    require({p.name for p in root.iterdir()} == {case + ".log" for case in p4_build.CASES},
            "unexpected console files")
    return {case: checked((root / (case + ".log")).read_bytes(), case,
                          inputs["files"][case + "/measure"]) for case in p4_build.CASES}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pair", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--kernel", type=Path)
    parser.add_argument("--busybox", type=Path)
    args = parser.parse_args()
    if args.out:
        if not (args.kernel and args.busybox):
            parser.error("--out requires --kernel and --busybox")
        data = run(args.pair, args.out, args.kernel, args.busybox)
    else:
        data = check(args.pair, args.replay)
    print(json.dumps(data, indent=2, sort_keys=True))

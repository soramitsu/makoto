#!/usr/bin/env python3
"""Cross-check one emitted reconciliation library in a diskless Linux guest."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess


HERE = Path(__file__).resolve().parent
INIT = b"""#!/bin/sh
export PATH=/bin
busybox mount -t proc proc /proc
busybox mount -t devtmpfs dev /dev
busybox mount -t sysfs sys /sys
busybox uname -a
echo guest-$(busybox uname -m)
/check
echo check-$?
if [ -x /control ]; then
    /control
    echo control-$?
fi
busybox poweroff -f
"""


def initramfs(out, busybox, binaries):
    """Write a small newc archive without requiring root or host device files."""
    image = bytearray()

    def entry(name, mode, data=b"", device=(0, 0)):
        path = name.encode() + b"\0"
        fields = (len(image) + 1, mode, 0, 0, 1, 0, len(data), 0, 0, *device, len(path), 0)
        image.extend(b"070701" + b"".join(b"%08x" % n for n in fields) + path)
        image.extend(b"\0" * (-len(image) % 4))
        image.extend(data)
        image.extend(b"\0" * (-len(image) % 4))

    for directory in ("bin", "proc", "sys", "dev", "tmp"):
        entry(directory, 0o40755)
    entry("dev/console", 0o20600, device=(5, 1))
    entry("dev/null", 0o20666, device=(1, 3))
    entry("bin/busybox", 0o100755, busybox.read_bytes())
    entry("bin/sh", 0o120777, b"busybox")
    for binary in binaries:
        entry(binary, 0o100755, (out / binary).read_bytes())
    entry("init", 0o100755, INIT)
    entry("TRAILER!!!", 0)
    image.extend(b"\0" * (-len(image) % 512))
    (out / "initramfs.cpio").write_bytes(image)


def stage_inputs(inputs, out):
    manifest = inputs / "manifest.json"
    digests = None
    if manifest.exists():
        index = json.loads(manifest.read_bytes())
        if (not isinstance(index, dict) or index.get("format") != 1
                or not isinstance(index.get("files"), dict)):
            raise SystemExit("expected a format 1 benchmark archive")
        digests = index["files"]
    for source in ("kernel.c", "selfcheck.rs", "oracles.rs", "timing.rs"):
        data = (inputs / source).read_bytes()
        if digests is not None and hashlib.sha256(data).hexdigest() != digests.get(source):
            raise SystemExit(f"archive digest mismatch for {source}")
        (out / source).write_bytes(data)
    shutil.copyfile(HERE / "linux.rs", out / "linux.rs")


def check_console(log, arch, million_only=False):
    markers = ("guest-", "total ", "record_batch ", "check-", "control-")
    results = [line for line in log.splitlines() if line.startswith(markers)]
    expected = [f"guest-{arch}"]
    if not million_only:
        expected.append("total 17867493 checks, 0 mismatches")
    expected.extend([
        "record_batch 1000000 rows (199782, 83800600, 79651843, 4148757, "
        "800218, 1599865, 10690050)",
        "check-0",
    ])
    if not million_only:
        expected.extend(["total 6664493 checks, 8208 mismatches", "control-1"])
    if results != expected:
        raise SystemExit(f"unexpected guest results: {results}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, help="directory with kernel.c and Rust fixture files")
    parser.add_argument("--arch", required=True, choices=("aarch64", "x86_64"))
    parser.add_argument("--headers", type=Path, required=True, help="target musl include dir")
    parser.add_argument("--kernel", type=Path, required=True, help="target Linux kernel")
    parser.add_argument("--busybox", type=Path, required=True, help="target static BusyBox")
    parser.add_argument("--accel", default="tcg", choices=("tcg", "hvf", "kvm"))
    parser.add_argument("--million-only", action="store_true",
                        help="only check the million-row batch, skipping self-check and control")
    parser.add_argument("--timeout", type=int, default=3600,
                        help="guest timeout in elapsed seconds (default 3600)")
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout requires a positive number of seconds")
    out = args.out.resolve()
    out.mkdir()
    target = args.arch + "-unknown-linux-musl"
    stage_inputs(args.inputs, out)

    def run(*cmd, **kwargs):
        print(*cmd, flush=True)
        return subprocess.run(cmd, cwd=out, check=True, **kwargs)

    run("rustc", "--version")
    run("clang", "--version")
    resource = subprocess.check_output(["clang", "-print-resource-dir"], text=True).strip()
    run("clang", "--no-default-config", "-target", target, "-nostdinc",
        "-isystem", Path(resource) / "include", "-isystem", args.headers.resolve(),
        "-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin",
        "-c", "kernel.c", "-o", "kernel.o")
    builds = {"check": [], "control": ["--cfg", "broken_oracle"]}
    if args.million_only:
        builds = {"check": ["--cfg", "million_only"]}
    for name, extra in builds.items():
        run("rustc", "--edition=2021", "--target", target, "-C", "linker=rust-lld",
            "-C", "link-self-contained=yes", "--cfg", "inline_port", *extra,
            "-C", "opt-level=2", "-C", "link-arg=kernel.o", "linux.rs", "-o", name)

    initramfs(out, args.busybox, builds)
    for path in [args.kernel, args.busybox, *sorted(out.iterdir())]:
        print(hashlib.sha256(path.read_bytes()).hexdigest(), path.name)

    arm = args.arch == "aarch64"
    machine, console = ("virt", "ttyAMA0") if arm else ("q35", "ttyS0")
    qemu = "qemu-system-" + args.arch
    run(qemu, "--version")
    transcript = out / "console.log"
    with transcript.open("wb") as stream:
        run(qemu, "-machine", machine, "-accel", args.accel,
            "-cpu", "max" if args.accel == "tcg" else "host", "-m", "1024M", "-smp", "1",
            "-kernel", args.kernel.resolve(), "-initrd", "initramfs.cpio",
            "-nodefaults", "-nographic", "-monitor", "none", "-no-reboot",
            "-serial", "stdio", "-net", "none", "-append",
            f"console={console} panic=1 loglevel=3 random.trust_cpu=on",
            stdin=subprocess.DEVNULL, stdout=stream, stderr=subprocess.STDOUT, timeout=args.timeout)
    log = transcript.read_text(errors="replace")
    print(log, flush=True)
    check_console(log, args.arch, args.million_only)


if __name__ == "__main__":
    main()

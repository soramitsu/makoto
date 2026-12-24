#!/usr/bin/env python3
"""Run supplementary Tokio and Actix Web conformance tests on Linux glibc.

Build makotoc from the same checkout with cargo build --release --locked -p makotoc.
Requires Clang, LLD, OpenSSL 3 development files, Python and /usr/bin/curl.
The compiler checks each application before emitting checked C. This harness
links it to the in-tree scheduler and host runtime with the system allocator
and OpenSSL. It exercises loopback sockets and produces no release evidence.
"""
import argparse
import hashlib
import importlib
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
frameworks = importlib.import_module("check-services-frameworks")
ROOT = frameworks.ROOT
PROGRAMS = {"tokio": "tokio_sync_conformance", "actix_web": "actix_web_demo"}
SWITCH = {"aarch64": "arm64", "x86_64": "x86_64"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exercise(compiler, work, name, arch):
    package, env = frameworks.copy_export(work, name)
    app = frameworks.copy_application(package)
    source = package.parent / "checked.c"
    with source.open("xb") as output:
        subprocess.run([compiler, "emit-c", app], cwd=app, env=env, stdout=output, check=True)
    print(f"{name} checked C sha256:{digest(source)}", flush=True)

    # Same ABI as tests/runtime/run.sh. Neither application calls the
    # separate host_crypto unit. TLS is required by the linked socket module.
    runtime = ROOT / "crates/makoto-cgen/src"
    units = ["rt_sched.c", "host_io.c", "host_net.c", f"rt_switch_{arch}.S"]
    exe = app / "target/debug" / PROGRAMS[name]
    exe.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["clang", "-std=c11", "-O2", "-fwrapv", "-fno-strict-aliasing",
                    "-fstack-clash-protection", "-fuse-ld=lld", "-DMK_OPENSSL", "-DMK_TLS",
                    source, *(runtime / unit for unit in units),
                    "-pthread", "-lssl", "-lcrypto", "-ldl", "-o", exe],
                   cwd=app, env=env, check=True)
    frameworks.run_application(name, app, env)
    print(f"{name} checked glibc conformance passed on {arch}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--makotoc", type=Path, default=ROOT / "target/release/makotoc")
    parser.add_argument("--package", choices=PROGRAMS, help="default: run both applications")
    args = parser.parse_args()
    arch = SWITCH.get(platform.machine())
    if (platform.system() != "Linux" or not arch or "CS_GNU_LIBC_VERSION" not in os.confstr_names
            or not os.confstr("CS_GNU_LIBC_VERSION")):
        parser.error("requires Linux glibc on aarch64 or x86_64")
    with tempfile.TemporaryDirectory(prefix="makoto-glibc-") as tmp:
        work = Path(tmp).resolve()
        compiler = work / "makotoc"
        shutil.copy2(args.makotoc, compiler)
        compiler.chmod(0o555)
        print(f"{os.confstr('CS_GNU_LIBC_VERSION')}, makotoc sha256:{digest(compiler)}", flush=True)
        for name in ([args.package] if args.package else PROGRAMS):
            exercise(compiler, work, name, arch)


if __name__ == "__main__":
    main()

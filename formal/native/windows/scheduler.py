"""Run the scheduler's one-worker cancellation and directory-flush controls."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from native_io import kernel32
from sdk_abi import WINDOWS


def check(clang, arch):
    kernel32(arch)
    machine = {"x86_64": "x64", "aarch64": "arm64"}[arch]
    cc = [clang, "--no-default-config", f"--target={arch}-pc-windows-msvc", "-nostdinc",
          "-ffreestanding", "-fno-strict-aliasing", "-O3", "-Wall", "-Wextra", "-Werror",
          "-I", WINDOWS / "include", "-I", WINDOWS, "-I", WINDOWS.parents[1], "-c"]
    linker = clang.with_name("lld-link.exe")
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)

        def run(*args):
            subprocess.run(args, cwd=directory, check=True, timeout=30)

        run(*cc, "-DMAKOTO_SERVICES=1", WINDOWS / "runtime.c", "-o", "runtime.obj")
        run(*cc, WINDOWS / "stack.S", "-o", "stack.obj")
        run(*cc, Path(__file__).resolve().with_suffix(".c"), "-o", "scheduler.obj")
        probe = directory / "probe.def"
        probe.write_text("LIBRARY KERNEL32.dll\nEXPORTS\n    CreatePipe\n    GetThreadIOPendingFlag\n",
                         encoding="ascii")
        libraries = []
        for name in ("kernel32", "services", "shell32", "advapi32", "ws2_32", "bcrypt", "probe"):
            source = probe if name == "probe" else WINDOWS / f"{name}.def"
            libraries.append(f"{name}.lib")
            run(linker, "/lib", f"/machine:{machine}", f"/def:{source}", f"/out:{libraries[-1]}")
        run(linker, f"/machine:{machine}", "/subsystem:console", "/entry:makoto_service_entry",
            "/nodefaultlib", "/WX", "/out:scheduler.exe", "runtime.obj", "stack.obj",
            "scheduler.obj", *libraries)
        run(directory / "scheduler.exe")
    print(f"{arch} Windows scheduler passed two blocked reads, two DNS races and directory flush controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--architecture", choices=("x86_64", "aarch64"), required=True)
    parser.add_argument("--clang", type=Path, default=Path("C:/Program Files/LLVM/bin/clang.exe"))
    options = parser.parse_args()
    try:
        check(options.clang.resolve(), options.architecture)
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"scheduler check failed: {error}\n")

"""Run one-worker cancellation controls and inspect publication after process death."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from native_io import kernel32
from sdk_abi import WINDOWS


def expected_files(step):
    # 8 is a failed file sync. 9 is a failed directory sync after link.
    expected = {}
    if step not in (6, 7):
        expected["tmp"] = b"ma" if step == 0 else b"makoto"
    if step in (4, 5, 6, 7, 9):
        expected["live"] = b"makoto"
    return expected


def check_publication(executable, directory):
    # Neither a graceful exit nor a delayed read in the original process
    # can stand in for fresh opens by the parent after child termination.
    for step in range(10):
        root = directory / f"cut-{step}"
        data = root / "d"
        data.mkdir(parents=True)
        result = subprocess.run([executable, str(step)], cwd=root, timeout=30)
        if result.returncode != 20000 + step:
            raise ValueError(f"publication cut {step} stopped with {result.returncode}")
        expected = expected_files(step)
        actual = {p.name: p.read_bytes() for p in data.iterdir()}
        if actual != expected or (len(expected) == 2 and not (data / "live").samefile(data / "tmp")):
            raise ValueError(f"unexpected publication at cut {step}: {actual}")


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
        probe.write_text("LIBRARY KERNEL32.dll\nEXPORTS\n    CreateNamedPipeW\n    ConnectNamedPipe\n    TerminateProcess\n",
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
        check_publication(directory / "scheduler.exe", directory)
    print(f"{arch} Windows scheduler passed six transfer races, two DNS races and directory flush controls")
    print("NTFS publication passed eight abrupt termination points and two flush failures")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--architecture", choices=("x86_64", "aarch64"), required=True)
    parser.add_argument("--clang", type=Path, default=Path("C:/Program Files/LLVM/bin/clang.exe"))
    options = parser.parse_args()
    try:
        check(options.clang.resolve(), options.architecture)
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"scheduler check failed: {error}\n")

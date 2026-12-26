"""Run one-worker cancellation controls and inspect publication after process death."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from native_io import kernel32
from sdk_abi import WINDOWS


def releases(prefix, pending, suffix):
    """The root releases its worker for join during this part of the trace."""
    return tuple(prefix + pending[:i] + "l" + pending[i:] + suffix for i in range(len(pending) + 1))


# The kernel checks every distinct (wire bytes, final cancellation state)
# accepted by this comparison in scheduler_tests.py. Keep both worker
# threads' semaphore operations, including the first WSAStartup suspension.
def histories():
    stopped = releases("lELRQec", "ADFX", "ELELe")
    yield "blocked read", stopped, True
    yield "read with close", stopped, True
    yield "before submit", releases("lELReC", "QADFX", "ELELe"), True
    yield "successful race", stopped, True
    yield "write with close", stopped, True
    yield "refused cancellation", stopped, True
    yield "wait failure", releases("lELRQe", "ADFX", "ELELe"), False
    yield "direct completion", releases("lELRQe", "DFX", "ELELe"), False
    yield "DNS cancellation", releases("lELELSec", "ADFX", "ELe"), True
    yield "DNS successful race", releases("lELSec", "ADFX", "ELe"), True
    yield "DNS wait failure", releases("lELSe", "ADFX", "ELe"), False
    yield "DNS direct completion", releases("lELSe", "FX", "ELe"), False


def check_histories(raw):
    cases = list(histories())
    rows = raw.decode("ascii").split("\n")
    if len(rows) != len(cases) + 1 or rows.pop():
        raise ValueError("incomplete or extra scheduler history")
    for (name, accepted, _), row in zip(cases, rows, strict=True):
        if row not in accepted:
            raise ValueError(f"unexpected scheduler history for {name}: {row!r}")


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


def check_walk(executable, directory):
    root = directory / "walk"
    real = root / "real"
    real.mkdir(parents=True)
    (real / "雪").write_bytes(b"makoto")
    # NTFS directory junctions need neither developer mode nor symlink privilege.
    subprocess.run(["cmd.exe", "/d", "/c", "mklink", "/J", "junction", "real"], cwd=root,
                   check=True, stdout=subprocess.DEVNULL, timeout=30)
    base = root.as_posix()
    cases = {
        "/": (-22, 1), base[:3]: (-22, 1),
        f"{base}/real/雪": (1, -20), str(real / "雪"): (1, -20),
        f"{base[2:]}/real/雪": (1, -20), f"{base}/real": (-22, 1),
        f"{base}/real/雪/missing": (-20, -20), f"{base}/missing": (-2, -2),
        f"{base}/junction": (-40, -40), f"{base}/junction/雪": (-40, -40),
        f"{base}/junction/missing": (-40, -40),
    }
    for bad in ("real/雪", "C:real", "//./pipe/p", f"{base}/real/", f"{base}//real",
                f"{base}/real/../real", f"{base}/./real", f"{base}/missing/..",
                f"{base}/real/雪:stream", f"{base}/real\\雪", f"{base}/real."):
        cases[bad] = (-22, -22)
    for path, expected in cases.items():
        status = subprocess.run([executable, path, "walk"], cwd=root, timeout=30).returncode
        actual = tuple(n - 125 for n in divmod(status - 100000, 256))
        if actual != expected:
            raise ValueError(f"unexpected file/directory walk for {path!r}: {actual}, expected {expected}")
    print(f"NTFS walk passed {len(cases)} paths in both modes")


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
        for name in ("kernel32", "services", "ntdll", "shell32", "advapi32", "ws2_32", "bcrypt", "probe"):
            source = probe if name == "probe" else WINDOWS / f"{name}.def"
            libraries.append(f"{name}.lib")
            run(linker, "/lib", f"/machine:{machine}", f"/def:{source}", f"/out:{libraries[-1]}")
        run(linker, f"/machine:{machine}", "/subsystem:console", "/entry:makoto_service_entry",
            "/nodefaultlib", "/WX", "/out:scheduler.exe", "runtime.obj", "stack.obj",
            "scheduler.obj", *libraries)
        check_histories(subprocess.check_output([directory / "scheduler.exe"], cwd=directory, timeout=30))
        check_walk(directory / "scheduler.exe", directory)
        check_publication(directory / "scheduler.exe", directory)
    print(f"{arch} Windows scheduler matched eight transfer and four DNS histories, passed directory flush controls")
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

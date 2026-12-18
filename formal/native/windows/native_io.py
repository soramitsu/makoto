"""Run locally produced Windows PEs with real EOF, broken pipes and denied access."""

import argparse
from contextlib import ExitStack
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile

import pe
import receipt
import refine


def cases():
    # Match the EOF fallbacks, read diagnostics and all-failing write schedules.
    for name, status in (("octet", 77), ("pair", 16)):
        yield name, "empty", None, (status, b"", b"")
        yield name, "closed", None, (status, b"", b"")
        yield name, "write-only", None, (1, b"", refine.READ_ERROR)
        yield name, "write-only", "stderr", (1, b"", b"")
    yield "pair", "byte-then-closed", None, (249, b"", b"")
    yield "workspace", "write-only", "stdout", (36, b"", b"")
    for name in refine.FIXTURES:
        if name not in ("octet", "pair", "workspace"):
            yield name, "empty", "stdout", (0, b"", b"")


def kernel32(arch):
    if os.name != "nt":
        raise ValueError("run the native I/O checks on Windows")
    api = ctypes.WinDLL("kernel32", use_last_error=True)
    process, native = ctypes.c_ushort(), ctypes.c_ushort()
    # The host architecture matters even when Python itself runs under emulation.
    if not api.IsWow64Process2(ctypes.c_void_p(-1), ctypes.byref(process), ctypes.byref(native)):
        raise ctypes.WinError(ctypes.get_last_error())
    if native.value != pe.MACHINES[arch]:
        raise ValueError(f"{arch} is not the native Windows architecture")
    return api


def probe(operation, stream, error):
    """Check a one-byte Kernel32 request on the actual handle passed to the child."""
    import msvcrt

    handle = ctypes.c_void_p(msvcrt.get_osfhandle(stream.fileno()))
    byte, count = ctypes.c_ubyte(), ctypes.c_ulong()
    ok = operation(handle, ctypes.byref(byte), 1, ctypes.byref(count), None)
    code = 0 if ok else ctypes.get_last_error()
    if code != error or count.value != 0:
        raise ValueError(f"expected error {error} and zero bytes, got {code} and {count.value} bytes")


def observe(api, binary, source, denied):
    with tempfile.TemporaryDirectory(prefix="windows-io-") as tmp, ExitStack() as stack:
        path = Path(tmp)
        if source in ("closed", "byte-then-closed"):
            reader, writer = os.pipe()
            stdin = stack.enter_context(os.fdopen(reader, "rb", buffering=0))
            with os.fdopen(writer, "wb") as send:
                if source == "byte-then-closed":
                    send.write(b"\0")
            if source == "closed":
                probe(api.ReadFile, stdin, 109)
        else:
            empty = path / "input"
            empty.touch()
            stdin = stack.enter_context(empty.open("wb" if source == "write-only" else "rb"))
            probe(api.ReadFile, stdin, 5 if source == "write-only" else 0)

        handles = dict(stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if denied:
            destination = path / denied
            destination.touch()
            handles[denied] = stack.enter_context(destination.open("rb"))
            probe(api.WriteFile, handles[denied], 5)
        result = subprocess.run([binary], cwd=path, stdin=stdin, **handles, timeout=30)
        if source == "byte-then-closed":
            probe(api.ReadFile, stdin, 109)
        stdout = destination.read_bytes() if denied == "stdout" else result.stdout
        stderr = destination.read_bytes() if denied == "stderr" else result.stderr
        return result.returncode, stdout, stderr


def check(arch, directory):
    api = kernel32(arch)
    builds = set()
    images = {}
    for name, count in refine.FIXTURES.items():
        binary = directory / f"{name}.exe"
        image = binary.read_bytes()
        pe.parse(image, arch)
        raw = (directory / f"{name}.ofuda").read_bytes()
        verdict = json.loads((directory / f"{name}.json").read_bytes())
        _, build = receipt.bind(name, count, arch, image, raw, verdict)
        builds.add(build)
        images[name] = binary, image
    if len(builds) != 1:
        raise ValueError("mixed Windows producer builds")

    scenarios = list(cases())
    for name, source, denied, expected in scenarios:
        binary, image = images[name]
        if binary.read_bytes() != image:
            raise ValueError(f"{name}: changed executable")
        actual = observe(api, binary, source, denied)
        if actual != expected:
            raise ValueError(f"{name} stdin={source} denied={denied}: {actual!r}, expected {expected!r}")
    print(f"{arch}: {len(scenarios)} native Windows I/O cases matched across {len(images)} linked executables")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=pe.MACHINES)
    parser.add_argument("--inputs", required=True, type=Path, help="trusted local export from check-windows-release.py")
    args = parser.parse_args()
    check(args.arch, args.inputs.resolve())

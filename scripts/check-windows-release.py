"""Qualify both the producer and a fresh verifier process on a native Windows host."""

import argparse
import json
import os
import re
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = {"transfer": 28, "search": 53, "divrem": 42, "mask": 11,
            "codec": 52, "fill": 54, "ledger": 77}
TARGETS = {"x86_64": (0x8664, "cc-windows-x86_64/1"),
           "aarch64": (0xAA64, "cc-windows-arm64/1")}


def generation(package):
    pointer = (package / "target/release").read_bytes()
    assert re.fullmatch(b"[0-9a-f]{64}\n", pointer), pointer
    return package / "target/releases" / pointer[:-1].decode("ascii")


def contents(directory):
    return {p.relative_to(directory): p.read_bytes() for p in directory.rglob("*") if p.is_file()}


def qualify(kamotsu, arch, directory, name, count):
    package = directory / name
    shutil.copytree(ROOT / "examples" / name, package, ignore=shutil.ignore_patterns("target", ".git"))
    # The embedded checker and the absolute LLVM tool paths must suffice for this run.
    env = {**os.environ, "PATH": str(directory / "empty-path"), "KAMOTSU_EVIDENCE_CACHE": "off"}

    def run(*args, failure=None):
        result = subprocess.run([kamotsu, *args], cwd=package, env=env, input=b"", capture_output=True)
        if failure is None:
            if result.returncode:
                raise RuntimeError((result.stdout + result.stderr).decode("utf-8", "replace"))
        else:
            message = (result.stdout + result.stderr).decode("utf-8", "replace")
            assert result.returncode == 1 and failure in message, message
        return result.stdout

    run("build", "--release", "--unreviewed", "--native-proofs")
    release = generation(package)
    cert = release / f"{name}.ofuda"
    binary = release / f"{name}.exe"
    receipt = json.loads(cert.read_bytes())
    triple = f"{arch}-pc-windows-msvc"
    machine, recipe = TARGETS[arch]
    assert receipt["codegen"]["target"] == triple
    assert receipt["codegen"]["recipe"]["id"] == recipe
    assert receipt["codegen"]["evidence_kind"] == "trusted-native-rebuild"
    assert receipt["codegen"]["reproducible"] is True
    assert len(receipt["obligations"]) == count
    image = binary.read_bytes()
    pe = struct.unpack_from("<I", image, 0x3C)[0]
    assert image[:2] == b"MZ" and image[pe:pe + 4] == b"PE\0\0"
    assert struct.unpack_from("<H", image, pe + 4)[0] == machine
    reference = run("run")
    output = subprocess.run([binary], cwd=package, input=b"", capture_output=True, check=True)
    assert output.stdout == reference, (output.stdout, reference)
    run("verify", "--unreviewed", cert, binary)

    # Rebuild from the lock with an empty output directory and regenerate the witnesses.
    first = contents(release)
    lock = (package / "Kamotsu.lock").read_bytes()
    (package / "target").rename(package / "first-build")
    run("build", "--release", "--unreviewed", "--locked")
    assert generation(package) == release and contents(release) == first
    assert (package / "Kamotsu.lock").read_bytes() == lock

    if name == "transfer":
        run("test", "--native")
        altered = package / "changed.exe"
        altered.write_bytes(image + b"\0")
        run("verify", "--unreviewed", cert, altered, failure="K0403")
        other = "aarch64" if arch == "x86_64" else "x86_64"
        copy = package / "changed"
        shutil.copytree(release, copy)
        wrong = copy / cert.name
        wrong.write_bytes(cert.read_bytes().replace(triple.encode(), f"{other}-pc-windows-msvc".encode()))
        run("verify", "--unreviewed", wrong, binary, failure="codegen.target")
        wrong.write_bytes(cert.read_bytes())
        witness = next((copy / f"{name}.evidence").iterdir())
        witness.write_bytes(witness.read_bytes() + b"!")
        run("verify", "--unreviewed", wrong, binary, failure="evidence")
    print(f"{name}: {count} obligations, {triple}, verified and reproduced "
          f"(toolchain {receipt['toolchain']['build']})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kamotsu", type=Path)
    parser.add_argument("architecture", choices=TARGETS)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto windows ") as tmp:
        for name, count in FIXTURES.items():
            qualify(args.kamotsu.resolve(), args.architecture, Path(tmp), name, count)


if __name__ == "__main__":
    main()

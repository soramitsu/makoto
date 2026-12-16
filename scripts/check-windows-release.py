"""Qualify both the producer and a fresh verifier process on a native Windows host."""

import argparse
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from formal.native.windows import receipt as audit

WINDOWS = ROOT / "formal/native/windows/fixtures"
EXTRA = {"octet": 1, "workspace": 9, "pair": 12}
FIXTURES = {"transfer": 28, "search": 53, "divrem": 42, "mask": 11,
            "codec": 52, "fill": 54, "ledger": 77, **EXTRA}
TARGETS = {"x86_64": 0x8664, "aarch64": 0xAA64}


def generation(package):
    pointer = (package / "target/release").read_bytes()
    assert re.fullmatch(b"[0-9a-f]{64}\n", pointer), pointer
    return package / "target/releases" / pointer[:-1].decode("ascii")


def contents(directory):
    return {p.relative_to(directory): p.read_bytes() for p in directory.rglob("*") if p.is_file()}


def cases(name):
    if name == "octet":
        yield b"", 77
        for byte in range(256):
            yield bytes([byte]), (byte + 1) % 256
    elif name == "pair":
        for sample in ("", "00", "ff", "00 00", "ff 00", "00 ff", "ff ff", "11 22", "80 7f", "11 22 33"):
            data = bytes.fromhex(sample)
            first = data[0] if data else 23
            second = data[1] if len(data) > 1 else 7
            yield data, (first - second) % 256
    else:
        yield b"", 36 if name == "workspace" else 0


def compare_execution(kamotsu, package, binary, core, name):
    for data, status in cases(name):
        reference, result = audit.reference(kamotsu, package, core, data)
        assert result == status, (name, data, result)
        output = subprocess.run([binary], cwd=package, input=data, capture_output=True)
        assert output.returncode == status and output.stdout == reference and not output.stderr, (
            name, data, status, output, reference)


def qualify(kamotsu, arch, directory, name, count, proof_inputs=None):
    package = directory / name
    source = (WINDOWS if name in EXTRA else ROOT / "examples") / name
    shutil.copytree(source, package, ignore=shutil.ignore_patterns("target", ".git"))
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
    first = contents(release)
    raw = first[Path(cert.name)]
    triple = f"{arch}-pc-windows-msvc"
    machine = TARGETS[arch]
    image = first[Path(binary.name)]
    pe = struct.unpack_from("<I", image, 0x3C)[0]
    assert image[:2] == b"MZ" and image[pe:pe + 4] == b"PE\0\0"
    assert struct.unpack_from("<H", image, pe + 4)[0] == machine
    verified = run("--message-format", "json", "verify", "--unreviewed", cert, binary)
    verdict, = (r for r in map(json.loads, verified.splitlines()) if r["kind"] == "verify")
    core, build = audit.bind(name, count, arch, image, raw, verdict)
    compare_execution(kamotsu, package, binary, core, name)

    # Rebuild from the lock with an empty output directory and regenerate the witnesses.
    assert generation(package) == release and contents(release) == first
    lock = (package / "Kamotsu.lock").read_bytes()
    (package / "target").rename(package / "first-build")
    run("build", "--release", "--unreviewed", "--locked")
    assert generation(package) == release and contents(release) == first
    assert (package / "Kamotsu.lock").read_bytes() == lock

    if proof_inputs is not None:
        # Only export the bytes verified above and reproduced from the lock.
        # The separate Lean audit regenerates the Core observation itself.
        (proof_inputs / binary.name).write_bytes(image)
        (proof_inputs / cert.name).write_bytes(raw)
        (proof_inputs / f"{name}.json").write_text(json.dumps(verdict), encoding="utf-8")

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
          f"(toolchain {build})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kamotsu", type=Path)
    parser.add_argument("architecture", choices=TARGETS)
    parser.add_argument("--proof-inputs", type=Path,
                        help="export verified PE, Ofuda and verdict files to a new audit directory")
    args = parser.parse_args()
    if not __debug__:
        parser.error("the release checks require Python assertions")
    if args.proof_inputs is not None:
        args.proof_inputs.mkdir(parents=True)
    with tempfile.TemporaryDirectory(prefix="makoto windows ") as tmp:
        for name, count in FIXTURES.items():
            qualify(args.kamotsu.resolve(), args.architecture, Path(tmp), name, count, args.proof_inputs)


if __name__ == "__main__":
    main()

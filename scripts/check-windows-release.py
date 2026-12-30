"""Qualify both the producer and a fresh verifier process on a native Windows host."""

import argparse
import atexit
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
WINDOWS = ROOT / "formal/native/windows/fixtures"
EXTRA = {"octet": 11, "workspace": 80, "pair": 20}
FIXTURES = {"transfer": 28, "search": 53, "divrem": 42, "mask": 11,
            "codec": 52, "fill": 54, "ledger": 77, **EXTRA}
TARGETS = {"x86_64": 0x8664, "aarch64": 0xAA64}
PAIR_SHA256 = "3939c501509adb7c121268d6fa0f5fe954397388d99b139f3fa12c2aa76df35e"


@lru_cache(maxsize=1)
def audit_tools():
    directory = tempfile.mkdtemp(prefix="makoto-audit-")
    atexit.register(shutil.rmtree, directory, ignore_errors=True)
    return directory


def audit(host, *args, data=b""):
    """Run a Windows audit host. All its calls here share the Makoto checkers they build."""
    script = WINDOWS.parent / f"{host}.sh"
    env = {**os.environ, "MAKOTO_WINDOWS_TOOLS": os.environ.get("MAKOTO_WINDOWS_TOOLS") or audit_tools()}
    result = subprocess.run(["sh", *(a.as_posix() if isinstance(a, Path) else a for a in (script, *args))],
                            input=data, env=env, capture_output=True)
    if result.returncode:
        raise ValueError(result.stderr.decode("utf-8", "replace").strip())
    return result.stdout


def audit_files(host, args, inputs, trailing=()):
    """Append complete byte strings to the arguments as private files."""
    with tempfile.TemporaryDirectory(prefix="makoto-inputs-") as tmp:
        paths = [Path(tmp) / str(i) for i in range(len(inputs))]
        for path, data in zip(paths, inputs):
            path.write_bytes(data)
        return audit(host, *args, *paths, *trailing)


def gate(args, inputs=()):
    return audit_files("receipt", ["check", "release_gate", *args], inputs)


def reference(kamotsu, package, core, data):
    # The host keeps the program's status apart from its own refusals.
    with tempfile.TemporaryDirectory(prefix="makoto-reference-") as tmp:
        status = Path(tmp) / "status"
        output = audit("receipt", "reference", kamotsu, package, core, status, data=data)
        return output, int(status.read_text())


def generation(package):
    pointer = (package / "target/release").read_bytes()
    assert re.fullmatch(b"[0-9a-f]{64}\n", pointer), pointer
    return package / "target/releases" / pointer[:-1].decode("ascii")


def contents(directory):
    return {p.relative_to(directory): p.read_bytes() for p in directory.rglob("*") if p.is_file()}


def pair_status(data):
    first = data[0] if data else 23
    second = data[1] if len(data) > 1 else 7
    return (first - second) % 256


def cases(name):
    if name == "escape":
        yield b"", 255
        for byte in range(256):
            yield bytes([byte]), 254 if byte == 125 else byte
            yield bytes([125, byte]), byte ^ 32
        yield bytes([124, 1]), 124
        yield bytes([125, 32, 1]), 0
    elif name == "octet":
        yield b"", 77
        for byte in range(256):
            yield bytes([byte]), (byte + 1) % 256
    elif name == "pair":
        for sample in ("", "00", "ff", "00 00", "ff 00", "00 ff", "ff ff", "11 22", "80 7f", "11 22 33"):
            data = bytes.fromhex(sample)
            yield data, pair_status(data)
    else:
        yield b"", 36 if name == "workspace" else 0


def compare_execution(kamotsu, package, binary, core, name):
    for data, status in cases(name):
        expected, result = reference(kamotsu, package, core, data)
        assert result == status, (name, data, result)
        output = subprocess.run([binary], cwd=package, input=data, capture_output=True)
        assert output.returncode == status and output.stdout == expected and not output.stderr, (
            name, data, status, output, expected)


@lru_cache(maxsize=1)
def pair_prefixes():
    return json.loads(gate(["prefixes"]))


def pair_block(binary, package, first):
    statuses = bytearray()
    stdout = stderr = b""
    for prefix in pair_prefixes()[first]:
        output = subprocess.run([binary], cwd=package, input=bytes.fromhex(prefix),
                                capture_output=True, timeout=30)
        if not 0 <= output.returncode <= 255:
            raise ValueError(f"pair.exe input {prefix or 'EOF'}: {output!r}")
        statuses.append(output.returncode)
        stdout, stderr = output.stdout, output.stderr
        if stdout or stderr:
            break
    return gate(["block", str(first)], [statuses, stdout, stderr])


def sweep_pair(binary, package, path):
    statuses = bytearray()
    pair_prefixes()
    with ThreadPoolExecutor(max_workers=8) as workers:
        blocks = workers.map(lambda first: pair_block(binary, package, first), range(257))
        for block in blocks:
            statuses.extend(block)
            if len(statuses) % 4096 == 0:
                print(f"pair.exe: {len(statuses)}/65793 native processes checked", flush=True)
    digest = hashlib.sha256(statuses).hexdigest()
    if len(statuses) != 65793 or digest != PAIR_SHA256:
        raise ValueError(f"unexpected native pair status sequence ({len(statuses)} bytes, SHA-256 {digest})")
    with path.open("xb") as output:
        output.write(statuses)
    print(f"pair.exe: {len(statuses)} native processes checked, SHA-256 {digest}", flush=True)


def check_suite(name, raw):
    data = raw if isinstance(raw, bytes) else raw.encode()
    return int(gate(["suite", name], [data]))


def qualify(kamotsu, arch, directory, name, count, proof_inputs=None, pair_statuses=None):
    package = directory / name
    source = (WINDOWS if name in EXTRA or name == "escape" else ROOT / "examples") / name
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
    core, build = json.loads(audit_files("receipt", ["bind", name, str(count), arch],
                                         [image, raw, json.dumps(verdict).encode()]))
    compare_execution(kamotsu, package, binary, core, name)
    suite = check_suite(name, run("--message-format", "json", "test", "--native"))
    run("verify", cert, binary, failure="O0915")

    altered = package / "changed.exe"
    altered.write_bytes(image + b"\0")
    run("verify", "--unreviewed", cert, altered, failure="K0403")
    other = "aarch64" if arch == "x86_64" else "x86_64"
    copy = package / "changed"
    shutil.copytree(release, copy)
    wrong = copy / cert.name
    wrong.write_bytes(raw.replace(triple.encode(), f"{other}-pc-windows-msvc".encode()))
    run("verify", "--unreviewed", wrong, binary, failure="codegen.target")
    wrong.write_bytes(raw)
    witness = min((copy / f"{name}.evidence").iterdir())
    witness.write_bytes(witness.read_bytes() + b"!")
    run("verify", "--unreviewed", wrong, binary, failure="O0804")

    # Rebuild from the lock with an empty output directory and regenerate the witnesses.
    assert generation(package) == release and contents(release) == first
    lock = (package / "Kamotsu.lock").read_bytes()
    (package / "target").rename(package / "first-build")
    run("build", "--release", "--unreviewed", "--locked")
    assert generation(package) == release and contents(release) == first
    assert (package / "Kamotsu.lock").read_bytes() == lock

    if name == "pair" and pair_statuses is not None:
        sweep_pair(binary, package, pair_statuses)
        assert binary.read_bytes() == image

    if proof_inputs is not None:
        # Only export the bytes verified above and reproduced from the lock.
        # The separate Lean audit regenerates the Core observation itself.
        (proof_inputs / binary.name).write_bytes(image)
        (proof_inputs / cert.name).write_bytes(raw)
        (proof_inputs / f"{name}.json").write_text(json.dumps(verdict), encoding="utf-8")

    print(f"{name}: {count} obligations, {suite} native suite cases, {triple}, verified and reproduced, "
          "rejected missing approval and changed executable, target and evidence "
          f"(toolchain {build})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kamotsu", type=Path)
    parser.add_argument("architecture", choices=TARGETS)
    parser.add_argument("--proof-inputs", type=Path,
                        help="export verified PE, Ofuda and verdict files to a new audit directory")
    parser.add_argument("--reader-inputs", type=Path,
                        help="also qualify the variable-read regression and export it separately")
    parser.add_argument("--pair-statuses", type=Path,
                        help="run pair.exe on all 65,793 inputs of length 0–2 and save exit bytes to a new file")
    args = parser.parse_args()
    # Use this compiler for the receipt checker as well as the release.
    os.environ["KAMOTSU"] = str(args.kamotsu.resolve())
    if not __debug__:
        parser.error("the release checks require Python assertions")
    if args.pair_statuses is not None and args.pair_statuses.exists():
        parser.error("--pair-statuses requires a new file")
    if args.proof_inputs is not None:
        args.proof_inputs.mkdir(parents=True)
    if args.reader_inputs is not None:
        args.reader_inputs.mkdir(parents=True)
    with tempfile.TemporaryDirectory(prefix="makoto windows ") as tmp:
        for name, count in FIXTURES.items():
            qualify(args.kamotsu.resolve(), args.architecture, Path(tmp), name, count,
                    args.proof_inputs, args.pair_statuses)
        if args.reader_inputs is not None:
            qualify(args.kamotsu.resolve(), args.architecture, Path(tmp), "escape", 5, args.reader_inputs)


if __name__ == "__main__":
    main()

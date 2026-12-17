"""Exercise a real Windows distribution in a private prefix and PowerShell process."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import zipfile

INSTALLER = Path(__file__).resolve().parents[1] / "makoto-lang.org/install.ps1"
TARGETS = ("x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc")


def digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def check(dist, target, root):
    archive = f"makoto-{target}.zip"
    checksum = digest(dist / archive)
    if (dist / (archive + ".sha256")).read_text().strip() != f"{checksum}  {archive}":
        raise AssertionError("wrong checksum sidecar")
    prefix = root / "install here"
    slot = prefix / f"{target}-{checksum}"
    env = dict(os.environ, KAMOTSU_EVIDENCE_CACHE="off", ELAN_HOME=str(root / "absent-elan"),
               TEST_INSTALLER=str(INSTALLER), TEST_PREFIX=str(prefix))

    def install(directory, expected, error=None, shell="pwsh"):
        script = """
            $ErrorActionPreference = 'Stop'
            & $env:TEST_INSTALLER -Prefix $env:TEST_PREFIX -FromDir $env:TEST_ARCHIVES -Sha256 $env:TEST_DIGEST
            if ($LASTEXITCODE) { throw "Installer left exit code $LASTEXITCODE" }
            (Get-Command kamotsu.exe).Source
            (Get-Command makotoc.exe).Source
        """
        result = subprocess.run(
            [shell, "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "RemoteSigned", "-Command", script],
            cwd=root, capture_output=True, text=True, errors="replace",
            env=dict(env, TEST_ARCHIVES=str(directory), TEST_DIGEST=expected),
        )
        if error is None:
            # Hosted runners can expose an 8.3 TEMP path while Get-Command
            # prints the long names. Check both resolved programs in order.
            paths = [Path(line) for line in result.stdout.splitlines()[-2:]]
            wanted = [slot / "bin" / name for name in ("kamotsu.exe", "makotoc.exe")]
            if result.returncode or len(paths) != len(wanted) or any(
                not path.is_absolute() or not path.is_file()
                or path.resolve(strict=True) != expected.resolve(strict=True)
                for path, expected in zip(paths, wanted)
            ):
                raise AssertionError(f"expected installed commands {wanted}, got {result}")
        elif not result.returncode or error not in result.stderr:
            raise AssertionError(result)
        if list(prefix.glob(".install-*")):
            raise AssertionError("installer left a staging directory")

    install(dist, checksum)
    install(dist, checksum, shell="powershell.exe")
    if list(prefix.iterdir()) != [slot]:
        raise AssertionError("reinstall created another generation")
    programs = [slot / "bin" / name for name in ("kamotsu.exe", "makotoc.exe")]
    with zipfile.ZipFile(dist / archive) as expected:
        for program in programs:
            if program.read_bytes() != expected.read("bin/" + program.name):
                raise AssertionError(f"incorrect installed bytes for {program.name}")
    kamotsu, makotoc = programs
    subprocess.run([kamotsu, "new", "hello"], cwd=root, env=env, check=True)
    project = root / "hello"
    output = subprocess.check_output([kamotsu, "run"], cwd=project, env=env, text=True)
    if output.splitlines() != ["hello, world"]:
        raise AssertionError(output)
    (project / "src/main.mkt").write_text("fn main() { assert 1 == 2; }\n")
    for tool in programs:
        result = subprocess.run([tool, "check"], cwd=project, env=env, text=True, capture_output=True)
        if result.returncode != 1 or "error[K0201]" not in result.stderr:
            raise AssertionError(result)

    # A sidecar in the downloaded directory cannot override the independent pin.
    bad = root / "damaged"
    bad.mkdir()
    path = bad / archive
    path.write_bytes(b"not an archive")
    (bad / (archive + ".sha256")).write_text(f"{digest(path)}  {archive}\n")
    install(bad, checksum, "SHA-256 mismatch")
    for wrong in ("../escape", "bin/Kamotsu.exe", "bin/kamotsu.exe:stream"):
        with zipfile.ZipFile(path, "w") as test:
            for name in ("LICENSE", wrong, "bin/makotoc.exe"):
                info = zipfile.ZipInfo(name)
                info.external_attr = 0o100644 << 16
                test.writestr(info, b"bad")
        install(bad, digest(path), "invalid archive member")
    with zipfile.ZipFile(path, "w") as test:
        for name in ("LICENSE", "bin/kamotsu.exe", "bin/makotoc.exe"):
            info = zipfile.ZipInfo(name)
            info.external_attr = 0o100644 << 16
            # A well-formed signature for the opposite architecture cannot be
            # accepted even when Windows could run it through emulation.
            other = 0xaa64 if target.startswith("x86_64") else 0x8664
            header = b"MZ" + bytes(58) + (64).to_bytes(4, "little") + b"PE\0\0" + other.to_bytes(2, "little")
            test.writestr(info, header)
    install(bad, digest(path), "Expected a native")
    if list(prefix.iterdir()) != [slot] or (prefix / "escape").exists():
        raise AssertionError("rejected archive altered the installation")
    makotoc.write_bytes(b"corrupt")
    install(dist, checksum, "Modified installation")
    if makotoc.read_bytes() != b"corrupt":
        raise AssertionError("installer overwrote an existing file")
    print(f"{target} passed Windows PowerShell and pwsh installation, proof and integrity checks.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dist", type=Path, required=True)
    parser.add_argument("--target", required=True, choices=TARGETS)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="Makoto install ") as tmp:
        check(args.dist.resolve(strict=True), args.target, Path(tmp))

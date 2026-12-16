"""Exercise /3 plan approval, provider mutation and independent verification."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from fixture import RECIPES, require
from stage import WINDOWS, inventory, tool

HERE = Path(__file__).resolve().parent
ENV = "MAKOTO_WINDOWS_CRYPTO"


def check(compiler, arch, tmp):
    original = Path(os.environ[ENV]).resolve(strict=True)
    provider, package = tmp / "provider", tmp / "tls"
    (provider / "lib").mkdir(parents=True)
    for name in (WINDOWS / "provider-files.txt").read_text("ascii").splitlines():
        shutil.copyfile(original / "lib" / name, provider / "lib" / name)
    lock = provider / "provider.lock"
    shutil.copyfile(original / "provider.lock", lock)
    shutil.copytree(HERE / "tls", package, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))

    def run(*args, absent=False, failure=None):
        env = {**os.environ, ENV: str(provider), "PATH": str(tmp / "empty"), "KAMOTSU_EVIDENCE_CACHE": "off"}
        if absent:
            del env[ENV]
        result = subprocess.run([compiler, "--message-format", "json", *args], cwd=package,
                                env=env, capture_output=True, timeout=600, input=b"")
        rows = list(map(json.loads, result.stdout.splitlines()))
        diagnostics = [r for r in rows if r["kind"] == "diagnostic"]
        require(result.returncode == (1 if failure else 0), (args, diagnostics, result.stderr[-500:]))
        if failure:
            require(any(failure in str(r) for r in diagnostics), (failure, diagnostics))
        return {r["kind"]: r for r in rows}

    def plan():
        data = run("plan", "--release", "--resolve-tools")["plan"]
        require(data["recipe"]["id"] == RECIPES[f"{arch}-pc-windows-msvc"], data["recipe"])
        lib, = data["host_libraries"]["libraries"]
        expected = inventory(arch, provider)
        require(lib["headers"] == tool(expected) and expected == lock.read_bytes(), lib)
        for path, digest in lib["libraries"].items():
            require(tool((provider / path).read_bytes()) == digest, path)
        approval, = data["approvals"]
        require(approval["status"] == "measured", approval)
        return approval["approval_digest"]

    build = ["build", "--release", "--unreviewed"]
    run(*build, absent=True, failure="C0721")
    approved = plan()
    saved = lock.read_bytes()
    archive = provider / "lib/blst.lib"
    pristine = archive.read_bytes()
    # Change only an archive member timestamp so the COFF remains linkable.
    require(pristine.startswith(b"!<arch>\n") and pristine[24:25] == b"0", "unexpected archive timestamp")
    archive.write_bytes(pristine[:24] + b"1" + pristine[25:])
    run(*build, failure="Windows provider lock differs")
    lock.write_bytes(inventory(arch, provider))
    require(plan() != approved, "replaced archive retained its approval")
    run(*build, "--expect-plan", approved, failure="K0007")
    require(not (package / "target/release").exists(), "refused build published a release")

    archive.write_bytes(pristine)
    lock.write_bytes(saved)
    require(plan() == approved, "restoring inputs changed the plan")
    release = run(*build, "--expect-plan", approved)["release"]
    generation = Path(release["generation"])
    verify = ["verify", "--unreviewed", "--policy", "Kotowari.toml",
              generation / "tls.ofuda", generation / "tls.exe"]
    require(run(*verify)["verify"]["outcome"] == "accepted", "verification failed")
    archive.write_bytes(pristine[:24] + b"1" + pristine[25:])
    lock.write_bytes(inventory(arch, provider))
    run(*verify, failure="O0701")
    print(f"{arch} rejected absent, modified and substituted providers and an obsolete approval.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--architecture", choices=("x86_64", "aarch64"), required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto provider controls ") as work:
        check(args.kamotsu.resolve(), args.architecture, Path(work))

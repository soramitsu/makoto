"""Check external specification approvals on disposable native Windows releases.

The operator supplies verifier policies separately from the detached signatures.
Never import keys from the review tree or fall back to an unreviewed build.
The unreviewed machine audit has its own policy and separate input files.
"""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CONSOLE = runpy.run_path(str(HERE / "check-windows-release.py"))
SERVICES = runpy.run_path(str(HERE / "check-windows-services.py"))
COUNTS = {**CONSOLE["FIXTURES"], **SERVICES["FIXTURES"]}


def qualify(args, root, name):
    pkg = root / name
    console = name in CONSOLE["FIXTURES"]
    if console:
        source = CONSOLE["WINDOWS"] if name in CONSOLE["EXTRA"] else HERE.parent / "examples"
        shutil.copytree(source / name, pkg, ignore=shutil.ignore_patterns("target", ".git"))
    policy = args.policies / ("console.toml" if console else f"{name}.toml")
    env = {**os.environ, "PATH": str(root / "empty"), "KAMOTSU_EVIDENCE_CACHE": "off", "KAMOTSU_JOBS": "2"}

    def run(*command):
        result = subprocess.run([args.kamotsu, "--message-format", "json", *command], cwd=pkg,
                                env=env, input=b"", capture_output=True, timeout=600)
        if result.returncode:
            raise RuntimeError((name, command, (result.stdout + result.stderr)[-2000:]))
        return {event["kind"]: event for event in map(json.loads, result.stdout.splitlines())}

    pin = run("review", "--write", "subject.json")["review"]["digest"]
    if pin != SERVICES["digest"]("review", (pkg / "subject.json").read_bytes()):
        raise ValueError(f"{name} review payload does not match its digest")
    directory = args.reviews / pin.removeprefix("sha256:")

    def approved(kind, *command):
        records = run(*command, "--policy", policy, "--reviews", directory, "--expect-review", pin)
        review = records["review-verified"]
        if (review["digest"] != pin or review["required"] < 1
                or len(set(review["reviewers"])) < review["required"] or records[kind]["reviewed"] is not True):
            raise ValueError(f"{name} approval is missing or incomplete")
        return records[kind]

    baseline = None
    for mode in ("--native-proofs", "--locked"):
        release = approved("release", "build", "--release", mode)
        generation = CONSOLE["generation"](pkg)
        cert, binary = generation / f"{name}.ofuda", generation / f"{name}.exe"
        verified = approved("verify", "verify", cert, binary)
        if (release["obligations"] != COUNTS[name] or verified["outcome"] != "accepted"
                or any(verified[key] != release[key] for key in ("artifact", "ofuda"))
                or SERVICES["pe_machine"](binary.read_bytes()) != args.machine):
            raise ValueError(f"{name} verification differs from the release")
        current = (CONSOLE["contents"](generation), (pkg / "Kamotsu.lock").read_bytes(),
                   (pkg / "target/release").read_bytes())
        if baseline is None:
            if name == "echo":
                subprocess.run([sys.executable, "-B", HERE.parent / "formal/lean/audit/NativeProof/echo_delivery.py",
                                "--observer", args.observer, "--package", pkg, "--ofuda", cert], check=True)
            baseline = current
            (pkg / "target").rename(pkg / "first-release")
        elif current != baseline:
            raise ValueError(f"{name} changed in the locked build")
    print(f"{name} {pin} passed signed verification and locked reproduction", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=HERE.parent / "target/release/kamotsu.exe")
    parser.add_argument("--observer", type=Path, default=HERE.parent / "target/release/examples/echo_core.exe")
    parser.add_argument("--policies", type=Path, required=True, help="operator-controlled verifier policy directory")
    parser.add_argument("--reviews", type=Path, required=True, help="detached signatures grouped by review digest")
    args = parser.parse_args()
    if os.name != "nt" or not __debug__:
        parser.error("use a Windows host with Python assertions enabled")
    for key, path in vars(args).items():
        setattr(args, key, path.resolve(strict=True))
    args.machine = SERVICES["pe_machine"](args.kamotsu.read_bytes())
    if args.machine not in CONSOLE["TARGETS"].values():
        parser.error("requires Windows x86-64 or ARM64 kamotsu")
    with tempfile.TemporaryDirectory(prefix="makoto reviewed ") as tmp:
        root = Path(tmp)
        SERVICES["prepare"](root)
        for name in COUNTS:
            qualify(args, root, name)


if __name__ == "__main__":
    main()

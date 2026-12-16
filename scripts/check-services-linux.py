#!/usr/bin/env python3
"""Exercise services binaries on a Linux host with LLVM and musl.

Test-only signing keys are generated in memory, independently of the packages.
This checks the approval protocol, without providing a human endorsement.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

from echo_clients import exercise

ROOT = Path(__file__).resolve().parents[1]
PACKAGES = {
    "fees": 151, "split": 394, "router": 101, "amount": 502, "sorted": 907,
    "kvstore": 2031, "gate": 8, "echo": 233,
}
TARGETS = {"aarch64": "cc-linux-arm64-musl/1", "x86_64": "cc-linux-x86_64-musl/1"}
KVSTORE_CASES = {
    ("test", "main::put_then_get_returns_the_value"),
    ("test", "main::undo_restores_the_previous_view"),
    ("test", "main::delete_of_an_absent_key_reports_false"),
} | {
    ("example", f"{module}::@example{index}")
    for module, count in (("kvstore", 13), ("collections", 9), ("string", 12))
    for index in range(1, count + 1)
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def snapshot(pkg):
    release = pkg / "target/release"
    return {str(file.relative_to(pkg)): file.read_bytes()
            for file in [pkg / "Kamotsu.lock", *release.rglob("*")] if file.is_file()}


def qualify(tool, arch, name, expected, tmp, observer=None):
    package = tmp / name
    runtime = name in {"gate", "echo"}
    source = ROOT / ("crates/kamotsu/tests/fixtures/services_gate" if name == "gate" else "examples/0.2") / name
    recipe = TARGETS[arch].removesuffix("/1") + ("/2" if runtime else "/1")
    shutil.copytree(source, package, ignore=shutil.ignore_patterns("target", ".git"))
    if name == "echo":
        shutil.copytree(source.parent / "net", tmp / "net", ignore=shutil.ignore_patterns("target", ".git"))
    env = {**os.environ, "ELAN_HOME": str(tmp / "absent"), "PATH": str(tmp / "empty"),
           "KAMOTSU_EVIDENCE_CACHE": "off", "KAMOTSU_JOBS": "2"}
    producer_env = {**env, "KAMOTSU_EVIDENCE_CACHE": str(tmp / (name + "-cache"))}

    def run(*args, refusal=None, raw=False):
        cmd = [tool, *([] if raw else ["--message-format", "json"]), *args]
        # Reuse checked candidates only within this disposable package. Verification
        # and the clean locked rebuild always run with the evidence cache disabled.
        reuse = args[0] in {"check", "test", "prove", "run", "build"} and "--locked" not in args
        r = subprocess.run(cmd, cwd=package, env=producer_env if reuse else env,
                           capture_output=True, input=b"")
        detail = f"{name} {args}: {(r.stdout + r.stderr)[-2000:]!r}"
        require(r.returncode == (1 if refusal else 0), detail)
        if raw:
            return r.stdout
        records = [json.loads(line) for line in r.stdout.splitlines()]
        if refusal:
            require(any(row.get("code") == refusal for row in records), detail)
        if "--native" in args:
            cases = {"interpreter": [], "native": []}
            for row in records:
                if row["kind"] in ("test", "example") and row["mode"] in cases:
                    require(row["passed"] is True and not row.get("skipped"), f"{name}: {row}")
                    cases[row["mode"]].append((row["kind"], row["name"]))
            require(cases["native"] and sorted(cases["native"]) == sorted(cases["interpreter"]),
                    f"{name}: test or example inventory differs between execution modes")
            if name == "kvstore":
                # Agreement alone would miss cases dropped or duplicated in both modes.
                require(sorted(cases["native"]) == sorted(KVSTORE_CASES),
                        f"kvstore: expected three tests and 34 linked examples, got {cases['native']}")
        return {row["kind"]: row for row in records}

    run("check")
    run("test", "--native")
    run("prove", "--native-proofs")
    if not runtime:
        expected_output = run("run", raw=True)
        if name == "kvstore":
            require(expected_output == b"green\n-\ngreen\n", f"kvstore demo: {expected_output!r}")
    elif name == "gate":
        expected_output = b"nonzero\n"
    run("build", "--release", refusal="O0915")
    release = package / "target/release"
    require(not release.exists(), f"{name}: refused build published a release")
    key = Ed25519PrivateKey.generate()
    public = key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
    policy = tmp / (name + ".toml")
    policy.write_text((package / "Kotowari.toml").read_text() +
                      f'\n[specification]\nreviewers = ["ed25519:{public}"]\n', encoding="utf-8")
    payload = tmp / (name + ".json")
    identity = run("review", "--write", payload)["review"]["digest"]
    (tmp / (public + ".sig")).write_bytes(key.sign(payload.read_bytes()))
    trust = ["--policy", policy, "--reviews", tmp, "--expect-review", identity]
    binary, cert = release / name, release / (name + ".ofuda")
    baseline = None
    for mode in ("--native-proofs", "--locked"):
        built = run("build", "--release", mode, *trust)
        require(built["release"]["reviewed"] and built["release"]["obligations"] == expected, name)
        if mode == "--locked":
            stats = built["witness-cache"]
            require(stats["searches"] == stats["replays"] == expected and
                    stats["cache_hits"] == stats["rejected"] == 0, str(stats))
        receipt = json.loads(cert.read_bytes())
        require(len(receipt["obligations"]) == expected and not receipt["assumptions"]
                and all(not goal["axioms"] for goal in receipt["obligations"]),
                f"{name}: unexpected obligations, assumptions or axioms")
        codegen = receipt["codegen"]
        require(codegen["target"] == f"{arch}-unknown-linux-musl" and
                codegen["recipe"]["id"] == recipe and codegen["reproducible"] and
                codegen["evidence_kind"] == "trusted-native-rebuild", str(codegen))
        require(receipt["toolchain"]["saniwa_profile"] == "makoto-linear/4", "wrong proof profile")
        if runtime:
            context = "arm64" if arch == "aarch64" else "x86_64"
            components = [item["id"] for item in receipt["runtime"]["components"]]
            require(components == [f"context-switch-{context}/1", "host-runtime/2",
                                   "mimalloc/3.0.1", "scheduler/1"], str(components))
        else:
            require("runtime" not in receipt, f"{name}: unexpected host runtime in {recipe}")
        verified = run("verify", cert, binary, *trust)["verify"]
        require(verified["outcome"] == "accepted" and verified["reviewed"], str(verified))
        if name == "echo":
            if observer and baseline is None:
                subprocess.run([sys.executable, "-B", ROOT / "formal/lean/audit/NativeProof/echo_delivery.py",
                                "--observer", observer, "--package", package, "--ofuda", cert], check=True)
            exercise(binary, env)
        else:
            native = subprocess.run([binary], cwd=package, env=env, input=b"", check=True,
                                    capture_output=True, timeout=30)
            require(native.stdout == expected_output, f"{name} output differs from the expected bytes")
        if baseline is None:
            run("verify", cert, binary, refusal="O0915")
            damaged = tmp / (name + ".changed")
            damaged.write_bytes(binary.read_bytes() + b"!")
            run("verify", cert, damaged, *trust, refusal="K0403")
            baseline = snapshot(package)
            shutil.rmtree(package / "target")
        else:
            require(baseline == snapshot(package), f"{name} locked release differs")
    print(f"{recipe} {name} {expected} goals, signed verification and locked rebuild passed", flush=True)
    return cert


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu")
    parser.add_argument("--observer", type=Path, help="cargo-built echo_core example for the delivery audit")
    args = parser.parse_args()
    machine = platform.machine()
    require(platform.system() == "Linux" and machine in TARGETS, "requires Linux ARM64 or x86-64")
    with tempfile.TemporaryDirectory() as tmp:
        reader = ROOT / "formal/lean/audit/NativeProof/evidence_wire.py"
        audit = [sys.executable, "-B", reader, "--controls"]
        for package, count in PACKAGES.items():
            cert = qualify(args.kamotsu.resolve(), machine, package, count, Path(tmp), args.observer)
            audit.extend(["--ofuda", cert])
        subprocess.run(audit, check=True)

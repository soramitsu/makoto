"""Bind the PE, Windows verifier record and fresh Core executions."""

import hashlib
import json
import os
from pathlib import Path
import subprocess


# Policy::strict().digest() in crates/ofuda/src/policy.rs. The Windows
# producer invokes verify without a policy override.
STRICT = "sha256:37b61be0d482d345f92f605e690ad569cf78815ed53b0e6cf77d3f53f81d32cc"


def digest(kind: str, data: bytes) -> str:
    return "sha256:" + hashlib.sha256(b"makoto." + kind.encode() + b".v1\0" + data).hexdigest()


def bind(name, count, arch, image, raw, verdict):
    """Require the exact inputs of the Windows release gate, including its verdict."""
    artifact = digest("artifact", image)
    # Require the JSON boolean even though Python compares 0 equal to False.
    if (verdict != dict(schema="makoto.kamotsu.message.v0", kind="verify", outcome="accepted",
                        reviewed=False, policy=STRICT, ofuda=digest("ofuda", raw), artifact=artifact)
            or verdict["reviewed"] is not False):
        raise ValueError("Windows verification record does not match the Ofuda and executable")
    receipt = json.loads(raw)
    codegen = receipt["codegen"]
    recipe = {"x86_64": "cc-windows-x86_64/1", "aarch64": "cc-windows-arm64/1"}[arch]
    if (codegen["evidence_kind"] != "trusted-native-rebuild" or codegen["reproducible"] is not True
            or codegen["target"] != f"{arch}-pc-windows-msvc" or codegen["recipe"]["id"] != recipe
            or receipt["artifact"]["digest"] != artifact or receipt["artifact"]["size"] != len(image)):
        raise ValueError("wrong Windows executable or release target")
    environment = ["E-HW", "E-OS", "E-STACK", "E-IO", "E-CC"]
    environment.extend({
        "octet": ["E-INPUT"], "workspace": ["E-WORKSPACE"], "pair": ["E-INPUT", "E-WORKSPACE"],
    }.get(name, []))
    if (receipt["stage"] != "S0" or receipt["package_policy"]["verdict"] != "pass"
            or receipt["package"]["kind"] != "bin" or receipt["package"]["name"] != name
            or receipt["entry_points"] != ["main::main"]
            or receipt["environment"] != environment
            or receipt["toolchain"]["saniwa_profile"] != "makoto-linear/3"
            or receipt["assumptions"] != [] or len(receipt["obligations"]) != count
            or any(o["status"] != "proved" or o["axioms"] != [] for o in receipt["obligations"])
            or receipt["summary"] != dict(total=count, proved=count, assumed=0, open=0)):
        raise ValueError("unexpected obligations, profile or environment for this entry")
    return receipt["core"], receipt["toolchain"]["build"]


def reference(kamotsu: Path, package: Path, core: str, data: bytes = b"") -> tuple[bytes, int]:
    # 'run' sends the identity of the program it actually interprets to stderr,
    # leaving stdout untouched. A separate 'check' could observe another snapshot.
    command = [kamotsu.resolve(), "--message-format", "json", "--package", package.resolve(), "run"]
    env = dict(os.environ, PATH="", KAMOTSU_EVIDENCE_CACHE="off")
    run = subprocess.run(command, env=env, cwd=package, input=data, capture_output=True)
    if not 0 <= run.returncode <= 255:
        raise ValueError(run.stderr.decode("utf-8", "replace"))
    messages = list(map(json.loads, run.stderr.splitlines()))
    loaded, = (m["message"] for m in messages if m["kind"] == "status"
               and m["component"] == "Makotoc" and m["message"].startswith("front end checked "))
    result, = (m for m in messages if m["kind"] == "run")
    if not loaded.endswith(f"; Core {core})"):
        raise ValueError("interpreted Core differs from the accepted Ofuda")
    if any(m["kind"] == "diagnostic" for m in messages):
        raise ValueError("unexpected interpreter diagnostic")
    if result["exit_status"] != run.returncode or result["unknown_checks"] != 0:
        raise ValueError("inconclusive reference execution")
    return run.stdout, run.returncode

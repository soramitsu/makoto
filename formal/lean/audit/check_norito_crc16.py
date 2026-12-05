"""Check the native CRC-16 arithmetic and optionally its Makoto and Rust sources."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


FORMAL = Path(__file__).resolve().parents[1]
ROOT = FORMAL.parents[1]
AUDIT = Path("audit/Norito")
LEAN = ["lean", "-DwarningAsError=true"]


def check_rust(iroha):
    """Check the fixed Rust constants, iterator order and entire crc16 body."""
    path = iroha / "crates/norito/src/literal.rs"
    text = path.read_text()
    # The audited function has no strings, raw strings, or comment delimiters
    # in character literals. Restrict normalization to its definition.
    match = re.search(r"(?m)^fn crc16\b.*?^\}", text, re.DOTALL)
    if not match:
        raise ValueError(f"missing checksum function in {path}")
    body = re.sub(r"//[^\n]*|/\*.*?\*/", "", match.group(), flags=re.DOTALL)
    expected = """fn crc16(tag: &str, body: &str) -> u16 {
        let mut crc = CRC_INIT;
        for byte in tag.as_bytes().iter().copied().chain(Some(b':')).chain(body.as_bytes().iter().copied()) {
            crc ^= (byte as u16) << 8;
            for _ in 0..8 {
                if (crc & 0x8000) != 0 { crc = (crc << 1) ^ CRC_POLY; }
                else { crc <<= 1; }
            }
        }
        crc
    }"""
    if "".join(body.split()) != "".join(expected.split()):
        raise ValueError(f"Rust crc16 update differs from the verified recurrence in {path}")
    for name, value in [("CRC_INIT", 0xFFFF), ("CRC_POLY", 0x1021)]:
        matches = re.findall(rf"(?m)^const {name}: u16 = (0[xX][0-9a-fA-F_]+);$", text)
        if len(matches) != 1 or int(matches[0], 16) != value:
            raise ValueError(f"Rust {name} differs from the verified constant in {path}")


def check(package):
    subprocess.run(
        ["lake", "build", "--wfail", "Makoto.Crc64Fold", "Makoto.SourceAudit", "Makoto.Proof.Word"],
        check=True, cwd=FORMAL,
    )
    with tempfile.TemporaryDirectory(prefix="norito-crc16-") as scratch:
        work = Path(scratch).resolve()
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([str(work), str(FORMAL / ".lake/build/lib/lean")])
        opts = dict(check=True, env=env, cwd=FORMAL)
        (work / AUDIT).mkdir(parents=True)

        def module(name):
            subprocess.run(
                [*LEAN, "-o", work / AUDIT / f"{name}.olean", AUDIT / f"{name}.lean"], **opts,
            )

        for name in ["Crc16", "Crc16Fold", "Crc16Machine", "ProofPolicy"]:
            module(name)
        for name in ["Crc16Source", "NativePolicy"]:
            subprocess.run([*LEAN, AUDIT / f"{name}.lean"], **opts)
        subprocess.run(["leanchecker", "audit.Norito.Crc16Fold"], **opts)
        subprocess.run(["leanchecker", "audit.Norito.Crc16Machine"], **opts)
        print("Checked portable and hardware CRC-16 proofs and native source correspondence.", flush=True)

        if package:
            defs = work / "MakotoPkg/Defs.lean"
            defs.parent.mkdir()
            with defs.open("wb") as output:
                subprocess.run(
                    ["cargo", "run", "--release", "--locked", "-q", "-p", "kamotsu", "--example",
                     "emit_lean_defs", "--", package], check=True, stdout=output, cwd=ROOT,
                )
            subprocess.run(
                [*LEAN, "-DautoImplicit=false", "-Dlinter.unusedVariables=false",
                 "-DmaxRecDepth=4096", "-R", str(work), "-o", defs.with_suffix(".olean"), defs], **opts,
            )
            module("Crc16Contract")
            subprocess.run([*LEAN, AUDIT / "ContractPolicy.lean"], **opts)
            subprocess.run(["leanchecker", "audit.Norito.Crc16Contract"], **opts)
            print("Both CRC-16 kernels satisfy Norito's generated Ukehi contract.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, help="regenerate the Norito package definitions")
    parser.add_argument("--iroha", type=Path, help="check the Rust literal checksum body")
    args = parser.parse_args()
    if args.iroha:
        check_rust(args.iroha)
        print("Rust crc16 body and parameters match.", flush=True)
    check(args.package.resolve() if args.package else None)

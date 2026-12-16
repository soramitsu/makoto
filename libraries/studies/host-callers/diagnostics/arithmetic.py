"""Recheck the exact decimal model against the reviewed client sources, offline.

Run from a workspace with Lean 4.30.0 and leanchecker on PATH. The digests
guard a manual correspondence review. This comparison does not translate
Makoto to Lean or issue native proofs for the client.
"""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

PINS = {
    "itoa.mkt": "b023302900d5e6f38264596ac49d2503ef7952641f1c6a81b759aa867f008d0f",
    "itoa.proof.mkt": "ed2fcc6a6144537a41a698da0500730227b5f70404ab85024db372f5cfaaa19d",
    "itoa.spec.mkt": "ccf43962dc3e83ff09eaa793da871007f1d888e69eb47bd498a7e95fb49646b1",
}


def validate(sources):
    for file, expected in PINS.items():
        if hashlib.sha256(sources[file]).hexdigest() != expected:
            raise ValueError(f"Review the arithmetic model against the changed {file}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="linked iroha export containing itoa")
    args = parser.parse_args()
    sources = {file: (args.export / "itoa/src" / file).read_bytes() for file in PINS}
    validate(sources)
    lean = shutil.which("lean")
    checker = shutil.which("leanchecker")
    if not lean or not checker:
        raise SystemExit("Lean 4.30.0 and leanchecker required for the maintainer audit")
    if not subprocess.check_output([lean, "--version"], text=True).startswith("Lean (version 4.30.0,"):
        raise SystemExit("Expected Lean 4.30.0")
    with tempfile.TemporaryDirectory(prefix="itoa-") as tmp:
        source = Path(__file__).with_name("Decimal.lean")
        shutil.copyfile(source, Path(tmp) / "Decimal.lean")
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="1")
        subprocess.run([lean, "-DautoImplicit=false", "-DwarningAsError=true", "-o", "Decimal.olean",
                        "Decimal.lean"], cwd=tmp, env=env, check=True)
        subprocess.run([checker, "Decimal"], cwd=tmp, env=env, check=True)
    print("Checked the reviewed decimal model for signed and unsigned 64-bit and 128-bit inputs")


if __name__ == "__main__":
    main()

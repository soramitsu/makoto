#!/usr/bin/env python3
"""Bind the native CRC64 recurrence to the selected package's Ukehi definitions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / "formal/lean"


def check(package, *, retain_definitions=None):
    with tempfile.TemporaryDirectory(prefix="norito-crc64-contract-") as directory:
        work = Path(directory)
        defs = work / "MakotoPkg/Defs.lean"
        defs.parent.mkdir()
        with defs.open("wb") as output:
            subprocess.run(["cargo", "run", "--release", "--locked", "-q", "-p", "kamotsu", "--example",
                            "emit_lean_defs", "--", package.resolve()], check=True, stdout=output, cwd=ROOT)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(work), str(FORMAL/".lake/build/lib/lean"))))

        def run(*args):
            subprocess.run(args, check=True, cwd=FORMAL, env=env)

        run("lean", "-DwarningAsError=true", "-DautoImplicit=false", "-Dlinter.unusedVariables=false",
            "-DmaxRecDepth=4096", "-R", work, "-o", defs.with_suffix(".olean"), defs)
        audit = work / "audit/Norito"
        audit.mkdir(parents=True)
        run("lean", "-DwarningAsError=true", "-o", audit / "Crc64Contract.olean",
            "audit/Norito/Crc64Contract.lean")
        run("leanchecker", "audit.Norito.Crc64Contract")
        data = defs.read_bytes()
        if retain_definitions is not None:
            retain_definitions.write_bytes(data)
        return {"definitions_sha256": hashlib.sha256(data).hexdigest(),
                "ofuda_definitions": "sha256:" + hashlib.sha256(b"makoto.definitions.v1\0" + data).hexdigest(),
                "contract": "frame::checksum", "theorem": "Norito.Crc64Contract.checksum_correct"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, default=ROOT/"libraries/norito")
    print(json.dumps(check(parser.parse_args().package), sort_keys=True))

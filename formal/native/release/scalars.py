"""Verify the optimized encoder state updates and retain their entry-specific LRAT certificates."""

import json
from pathlib import Path
import subprocess
import sys

from core_verify import RELEASE_ENCODER
from macho import require


def check(imagefile, corefile, out, replay=None):
    args = [
        sys.executable,
        Path(__file__).resolve().parents[1] / "core_verify.py",
        "--object", imagefile,
        "--core", corefile,
        "--output", out,
    ]
    for name in sorted(RELEASE_ENCODER):
        args.extend(["--only", name])
    if replay is not None:
        args.extend(["--replay", replay])
    subprocess.run(args, check=True)
    report = json.loads((out / "core-results.json").read_bytes())
    require({r["name"] for r in report["entries"]} == RELEASE_ENCODER, "incomplete release encoder proofs")
    return report

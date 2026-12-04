"""Check optimized no-argument, capability-free, total Unit functions."""

from pathlib import Path
import struct
import os
import subprocess

from macho import require

FORMAL = Path(__file__).resolve().parents[1] / "lean"


def run(image, core, out):
    # This rule requires a successful source-proof replay and an empty capability
    # closure in the caller. No arguments, mutable globals or I/O means that
    # Unit and normal termination are the complete public observations.
    entries = image.core_entries(core)
    report = []
    lines = [
        "import Std",
        "def zeroReturn (w ret : Nat) := w &&& 0xff80001f == 0x52800000 && "
        "(w >>> 5) % 65536 == 0 && (w >>> 21) % 4 < 2 && ret == 0xd65f03c0",
    ]
    for i, (pc, data) in entries.items():
        f = core["fns"][i]
        if f["params"] or f["ret"] != "Unit" or f["effects"] or f["requires"] or len(data) != 8:
            continue
        w, ret = struct.unpack("<II", data)
        if w & 0xFF80001F != 0x52800000 or w >> 5 & 65535 or (w >> 21 & 3) >= 2 or ret != 0xD65F03C0:
            continue
        lines.append(f"theorem returns{i} : zeroReturn {w:#x} {ret:#x} = true := by decide +kernel")
        report.append(
            {
                "id": i,
                "name": f["name"]["module"] + "::" + f["name"]["name"],
                "address": pc,
                "domain": "no parameters, pure total Core, no mutable input or external effects",
                "proof": "source certificate and leaf MOVZ W0,#0; RET X30",
            }
        )
    require(report, "no qualifying Unit leaf")
    out.mkdir(parents=True, exist_ok=True)
    src = out / "ClosedUnit.lean"
    src.write_text("\n".join(lines) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        ["lean", "-DwarningAsError=true", "-R", str(out), "-o", str(out / "ClosedUnit.olean"), str(src)],
        cwd=FORMAL,
        env=env,
        check=True,
    )
    subprocess.run(["leanchecker", "ClosedUnit"], cwd=FORMAL, env=env, check=True)
    return report

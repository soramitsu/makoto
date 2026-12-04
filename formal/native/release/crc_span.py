"""Bind the release-mode frame checksum slice entry to the proved linked CRC64 helper."""

import os
from pathlib import Path
import shutil
import subprocess

from flow import words
from macho import require
from norito import sha

HERE = Path(__file__).resolve().parent


def expression(prop):
    if isinstance(prop, dict):
        if "kind" in prop and "ty" in prop:
            return expression(prop["kind"])
        return {key: expression(v) for key, v in prop.items()}
    if isinstance(prop, list):
        return [expression(v) for v in prop]
    return prop


def check(image, core, helper, out):
    index = next(
        i for i, fn in enumerate(core["fns"]) if fn["name"] == {"module": "frame", "name": "crc64_xz"}
    )
    spec = next(
        i for i, fn in enumerate(core["spec_fns"]) if fn["name"] == {"module": "frame", "name": "checksum"}
    )
    fn = core["fns"][index]
    require(
        fn["params"]
        == [{"local": 0, "mode": "Ref"}, {"local": 1, "mode": "Value"}, {"local": 2, "mode": "Value"}]
        and fn["ret"] == {"Int": "U64"}
        and len(fn["ensures"]) == 1
        and expression(fn["ensures"][0]["prop"])
        == {
            "Binary": [
                "Eq",
                "Result",
                {"Call": [spec, [{"View": {"Local": 0}}, {"Lift": {"Local": 1}}, {"Lift": {"Local": 2}}]]},
            ]
        },
        "changed CRC64 Core contract",
    )
    start, code = image.core_entries(core)[index]
    dest, machine = image.symbol("_mk_crc64_xz_copy")
    require(
        helper["image_sha256"] == sha(image.data)
        and helper["symbol"] == "_mk_crc64_xz_copy"
        and helper["function_start"] == dest
        and 4 * helper["whole_routine_words"] == len(machine),
        "missing release CRC64 helper proof",
    )
    out.mkdir()
    shutil.copyfile(HERE / "CrcSpan.lean", out / "CrcSpan.lean")
    source = [
        "import CrcSpan",
        "open Norito.Native.ReleaseCrc",
        "namespace Candidate",
        f"def code := #[{','.join(map(str, words(code)))}]",
        f"theorem shape : decode code {start} = some {dest} := by decide +kernel",
        "theorem correct (base lo hi size : Nat) (ordered : lo ≤ hi) (bounded : hi ≤ size) :",
        f"    exec code {start} base lo hi size = some",
        f"      (if lo = hi then .returned 0 else .tail {dest} 0 (base+lo) (hi-lo)) :=",
        "  validSpan shape ordered bounded",
        "end Candidate",
    ]
    (out / "Candidate.lean").write_text("\n".join(source) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out.resolve()))
    for name in ("CrcSpan", "Candidate"):
        subprocess.run(
            [
                "lean",
                "-DwarningAsError=true",
                "-R",
                out.resolve(),
                "-o",
                (out / (name + ".olean")).resolve(),
                (out / (name + ".lean")).resolve(),
            ],
            cwd=HERE.parents[1] / "lean",
            env=env,
            check=True,
        )
        subprocess.run(["leanchecker", name], cwd=HERE.parents[1] / "lean", env=env, check=True)
    return {
        "name": "frame::crc64_xz",
        "entry": start,
        "helper": dest,
        "domain": "valid immutable nonwrapping slice; start ≤ end ≤ length",
    }

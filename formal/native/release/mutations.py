"""Kernel-check mutations of the actual release CRC64 slice dispatch."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import signed, words
from macho import Image
from norito import ROOT


def check(imagefile):
    img = Image(imagefile)
    start, raw = img.symbol("_mk_fn70")
    target, _ = img.symbol("_mk_crc64_xz_copy")
    code = words(raw)
    empty = 1 + signed((code[1] >> 5) % (1 << 19), 19)
    nonempty = 4 + signed((code[4] >> 5) % (1 << 19), 19)
    mutations = {
        "spanLength": (0, 1 << 5),
        "emptyCondition": (1, 1),
        "boundsCondition": (4, 1),
        "emptyReturn": (empty, 1 << 5),
        "inputPointer": (nonempty, 1 << 5),
        "helperLength": (nonempty + 2, 1 << 16),
        "helperTarget": (nonempty + 3, 1),
    }
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        shutil.copyfile(HERE / "CrcSpan.lean", stage / "CrcSpan.lean")
        lines = [
            "import CrcSpan",
            "open Norito.Native.ReleaseCrc",
            "def code := #[" + ",".join(map(str, code)) + "]",
            f"theorem positive : decode code {start} = some {target} := by decide +kernel",
        ]
        for name, (index, mask) in mutations.items():
            lines.append(
                f"theorem {name} : decode (code.set! {index} {code[index] ^ mask}) {start} ≠ some {target} := by decide +kernel"
            )
        (stage / "Mutations.lean").write_text("\n".join(lines) + "\n")
        env = dict(os.environ, LEAN_PATH=str(stage))
        for name in ("CrcSpan", "Mutations"):
            subprocess.run(
                [
                    "lean",
                    "-DwarningAsError=true",
                    "-R",
                    stage,
                    "-o",
                    stage / (name + ".olean"),
                    stage / (name + ".lean"),
                ],
                env=env,
                cwd=ROOT / "formal/lean",
                check=True,
            )
        subprocess.run(["leanchecker", "Mutations"], env=env, cwd=ROOT / "formal/lean", check=True)
        print("Rejected changes to " + ", ".join(mutations))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    check(parser.parse_args().image)

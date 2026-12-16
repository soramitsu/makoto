"""Specialize the local Lean decoder to the verified Mach-O's caller words."""
import hashlib
import os
from pathlib import Path
import struct
import subprocess

from linked import require

HERE = Path(__file__).resolve().parent


def check(image, work):
    def word(offset):
        pc = image.entry + offset
        require(0 <= pc - image.text.addr <= image.text.size - 4, "word outside text")
        return struct.unpack_from("<I", image.data, image.text.offset + pc - image.text.addr)[0]

    segments = dict(first=(0xe0, 3), second=(0x2a4, 3), lastRead=(0x448, 7), cleanup=(0x4c0, 3))
    defs = []
    for name, (start, length) in segments.items():
        row = [hex(word(start + i * 4)) for i in range(length)]
        defs.append(f"def {name} : List Word := [{', '.join(row)}]")
    defs.append(f"def failure : Word := {hex(word(0xb0))}")
    for name, symbol in (("showOffset", "_mk_fn6"), ("dropOffset", "_mk_drop_mk_s2")):
        defs.append(f"def {name} : Int := {image.symbols[symbol] - image.entry}")
    template = (HERE / "ReadSites.lean.inc").read_text(encoding="utf-8")
    require(template.count("@image@") == 1, "missing linked read sites")
    source = template.replace("@image@", "\n".join(defs)).encode()
    (work / "ReadSites.lean").write_bytes(source)
    axioms = Path("audit/NativeProof/AxiomCheck.lean")
    (work / axioms).parent.mkdir(parents=True)
    (work / axioms).write_bytes((HERE.parents[1] / "lean" / axioms).read_bytes())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), os.environ.get("LEAN_PATH", "")]))
    for module in (axioms, Path("ReadSites.lean")):
        subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                        "-o", module.with_suffix(".olean"), module], check=True, cwd=work, env=env)
    subprocess.run(["leanchecker", "ReadSites"], check=True, cwd=work, env=env)
    return dict(sha256=hashlib.sha256(source).hexdigest(), inputs=defs)

"""Bind the Darwin library entry adapter to the closed Unit entry in Core."""

import os
import struct
import subprocess
from hashlib import sha256
from pathlib import Path

from macho import require

HERE = Path(__file__).resolve().parent


def run(image, core, out):
    fn = core["fns"][core["entry"]]
    require(
        fn["params"] == []
        and fn["ret"] == "Unit"
        and not fn["effects"]
        and not fn["requires"]
        and len(fn["body"]) == 1
        and fn["body"][0]["kind"] == {"Return": {"value": None}},
        "unexpected Core entry",
    )
    address, code = image.symbol("_norito_generated_main")
    require(
        image.export_address("_norito_generated_main") == address, "entry symbol and exported address differ"
    )
    mov, ret = struct.unpack("<II", code)
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(out))
    source = out / "LibraryEntry.lean"
    source.write_text(
        "import EntryAdapter\nopen Norito.Native.EntryAdapter\n"
        f"theorem adapter (s : State) : returnsZero {mov:#x} {ret:#x} s := by rfl\n"
    )
    for root, file in ((HERE, HERE / "EntryAdapter.lean"), (out, source)):
        subprocess.run(
            ["lean", "-DwarningAsError=true", "-R", root, "-o", out / (file.stem + ".olean"), file],
            cwd=HERE.parent / "lean",
            env=env,
            check=True,
        )
    subprocess.run(["leanchecker", "LibraryEntry"], cwd=HERE.parent / "lean", env=env, check=True)
    return {
        "symbol": "_norito_generated_main",
        "address": address,
        "machine_sha256": sha256(code).hexdigest(),
        "reachable_words": 2,
        "core_entry": core["entry"],
        "property": "returns zero to LR and preserves memory, SP and X1-X30",
    }

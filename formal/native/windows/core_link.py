"""Bind proof-admitted canonical Core to the terms used in PE entry theorems."""

import os
from pathlib import Path
import subprocess

import core_translate
import receipt
import writer_translate


DIAGNOSTICS = ("octet", "pair", "workspace")
WRITERS = ("mask", "codec", "ledger", "fill", "search", "divrem", "transfer")
FIXTURES = DIAGNOSTICS + WRITERS


def theorems(writers):
    return {name: name + "_core" for name in (WRITERS if writers else DIAGNOSTICS)}


def export(makotoc, directory, entries):
    """Run the checked frontend with no witness cache and archive its exact Core."""
    root = directory / "core"
    root.mkdir()
    here = Path(__file__).resolve().parent
    for name in FIXTURES:
        package = (here / "fixtures" if name in DIAGNOSTICS else here.parents[2] / "examples") / name
        result = subprocess.run([makotoc.resolve(), "emit-core", package], cwd=package,
                                env=dict(os.environ, PATH="", KAMOTSU_EVIDENCE_CACHE="off"),
                                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, check=True)
        raw = result.stdout.removesuffix(b"\n")
        if receipt.digest("core", raw) != entries[name]["core"]:
            raise ValueError(f"emitted Core differs from the Windows release for {name}")
        (root / f"{name}.json").write_bytes(raw)


def programs(directory, entries, *, writers=False):
    root = directory / "core"
    if (root.is_symlink() or not root.is_dir()
            or {p.name for p in root.iterdir()} != {name + ".json" for name in FIXTURES}):
        raise ValueError("wrong Windows Core inventory")
    model = "Writer" if writers else "Source"
    translate = writer_translate.translate if writers else core_translate.translate
    lines = ["import Core" + model, "", "open Windows", ""]
    for name in theorems(writers):
        path = root / f"{name}.json"
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"missing or invalid Core for {name}")
        raw = path.read_bytes()
        if receipt.digest("core", raw) != entries[name]["core"]:
            raise ValueError(f"wrong Windows Core digest for {name}")
        term = translate(raw)
        lines.append(f"def {name}Source : {model}.Program := {term}\n")
    return "\n".join(lines)

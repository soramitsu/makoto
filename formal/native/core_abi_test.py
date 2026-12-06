#!/usr/bin/env python3
"""Check the Darwin argument convention for small signed Makoto integers."""

import argparse
import json
import subprocess
import tempfile
from pathlib import Path

from core_closed import ClosedCalls
from core_expr import Terms, num
from core_verify import FORMAL, KERNEL, ROOT, check_one
from macho import Image
from norito import link_library

MANIFEST = """[package]
name = "small-signed-abi"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[library]
modules = ["probe"]
"""
SPEC = """pub fn raw8(value: i8) -> u32
    ensures result == ((value as% u8) as u32);
pub fn raw16(value: i16) -> u32
    ensures result == ((value as% u16) as u32);

example raw8(-1) == 255;
example raw8(-1) != 0;
example raw16(-1) == 65535;
example raw16(-1) != 255;
"""
SOURCE = """pub fn raw8(value: i8) -> u32 { (value as% u8) as u32 }
pub fn raw16(value: i16) -> u32 { (value as% u16) as u32 }
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compiler", type=Path, default=ROOT / "target/release/makotoc")
    compiler = p.parse_args().compiler.resolve()
    prefix = subprocess.check_output(
        ["lake", "env", "lean", "--print-prefix"], cwd=FORMAL, text=True
    ).strip()
    with tempfile.TemporaryDirectory(prefix="makoto-signed-abi-") as tmp:
        d = Path(tmp)
        (d / "Kamotsu.toml").write_text(MANIFEST)
        (d / "src").mkdir()
        (d / "src/probe.spec.mkt").write_text(SPEC)
        (d / "src/probe.mkt").write_text(SOURCE)
        core = json.loads(subprocess.check_output([compiler, "emit-core", d]))
        c = subprocess.check_output([compiler, "emit-c", d]).decode()
        (d / "library.c").write_text(c)
        rows = [
            "0" if f["intrinsic"] is not None else f"(void(*)(void))mk_fn{i}"
            for i, f in enumerate(core["fns"])
        ]
        (d / "probe.c").write_text(
            '#define main abi_probe_main\n#include "library.c"\n#undef main\n'
            '__attribute__((used,visibility("default"))) void (*const makoto_core_entries[])(void) = {'
            + ", ".join(rows)
            + "};\n"
        )
        link_library(d, "probe.c", "probe.dylib")
        image = Image(d / "probe.dylib")
        records = image.core_entries(core)
        names = {"probe::raw8", "probe::raw16"}
        KERNEL.update(names)
        for i, (addr, body) in records.items():
            name = core["fns"][i]["name"]
            if name["module"] != "probe":
                continue
            bits = {"raw8": 8, "raw16": 16}[name["name"]]
            if f"static uint32_t mk_fn{i}(uint{bits}_t v0);" not in c:
                raise ValueError("unexpected C parameter representation")
            # A wide return of the raw low bits exposes any incorrectly modeled
            # sign-extended incoming value in the actual optimized machine code.
            check_one(core, image, i, addr, body, d, Path(prefix) / "bin/cadical")
            for raw, ok in [
                (0, True),
                ((1 << bits) - 1, True),
                ((1 << 32) - (1 << (bits - 1)), False),
                ((1 << 63) | (1 << (bits - 1)), True),
            ]:
                t = Terms()
                regs = {0: num(raw, 64), -3: ()}
                calls = ClosedCalls(core, image, t, names)
                domain = calls.invoke(
                    addr, regs, lambda r, w, terms=t, registers=regs: terms.resize(registers[r], w)
                )
                if domain.literal != int(ok):
                    raise ValueError(f"wrong physical ABI for i{bits} argument {raw:#x}")
        print("Verified real i8/i16 native callees and closed-call argument domains.")


if __name__ == "__main__":
    main()

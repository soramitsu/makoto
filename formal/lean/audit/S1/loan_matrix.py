"""Compare whole-word call legality with the compiler on all three-argument cases."""

from itertools import product
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
MODES = ("Value", "Ref", "RefMut")
SLOTS = "xyz"
PREFIX = ("", "&", "&mut ")


def admitted(args):
    # An exclusive root occurs exactly once, including reads by value.
    for slot in SLOTS:
        uses = [mode for mode, name in args if name == slot]
        if "RefMut" in uses and len(uses) != 1:
            return False
    return True


def source(args):
    declarations = []
    actuals = []
    for name, (mode, slot) in zip("abc", args, strict=True):
        prefix = PREFIX[MODES.index(mode)]
        declarations.append(f"{name}: {prefix}u32")
        actuals.append(prefix + slot)
    return (f"fn lend({', '.join(declarations)}) {{}}\n"
            "fn probe(x: &mut u32, y: &mut u32, z: &mut u32) { "
            f"lend({', '.join(actuals)}); }}\nfn main() {{}}\n")


def check_source(tool, src, error=None):
    """Check a fresh 0.2 source against an exact frontend verdict before proving."""
    with tempfile.TemporaryDirectory(prefix="s1-loan-") as tmp:
        pkg = Path(tmp) / "probe"
        (pkg / "src").mkdir(parents=True)
        shutil.copyfile(HERE / "fixture/Kamotsu.toml", pkg / "Kamotsu.toml")
        (pkg / "src/main.mkt").write_bytes(src)
        env = {**os.environ, "PATH": tmp, "ELAN_HOME": str(pkg / "absent"),
               "KAMOTSU_EVIDENCE_CACHE": "off"}
        proc = subprocess.run([tool, "--message-format", "json", "check"], cwd=pkg,
                              env=env, input=b"", capture_output=True)
        errors = {r["code"] for r in map(json.loads, proc.stdout.splitlines())
                  if r["kind"] == "diagnostic" and r["severity"] == "error"}
        if proc.returncode != int(error is not None) or errors != ({error} if error else set()):
            raise ValueError(f"expected {error} for {src!r}, saw {errors}, "
                             f"exit {proc.returncode}, {proc.stderr[-500:]!r}")


def generate(directory, kamotsu):
    code = ["import Owned", "open Makoto.S1.Owned"]
    accepted = refused = 0
    for args in product(product(MODES, SLOTS), repeat=3):
        expected = admitted(args)
        if kamotsu is not None:
            check_source(kamotsu, source(args).encode(), None if expected else "E0652")
        accepted += int(expected)
        refused += int(not expected)
        modes = ", ".join(f".{mode}" for mode, _ in args)
        actuals = ", ".join(f"⟨.{mode},.reg {SLOTS.index(slot)}⟩" for mode, slot in args)
        code.append(f"example : legal (fun _ => true) [{modes}] [{actuals}] none = "
                    f"{str(expected).lower()} := by decide +kernel")
    if (accepted, refused) != (402, 327):
        raise ValueError("incomplete three-argument loan matrix")
    (directory / "LoanMatrix.lean").write_bytes(("\n".join(code) + "\n").encode())
    if kamotsu is not None:
        print(f"Compiler accepted {accepted} calls and rejected {refused} with E0652", flush=True)

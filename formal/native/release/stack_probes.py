"""Bind Darwin guard-page probe byte counts to the stack space allocated by each caller."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, words
from macho import Image, require
from norito import sha, write_json
from release.control_bounds import lean_module


def run(image, guard_report, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    require(guard_report["image_sha256"] == sha(image.data), "stack guard closure belongs to another image")
    _, probes = linkage(image)
    guards = {row["start"]: row for row in guard_report["sites"]}
    lines = ["""import Lean
def bits (w low n : Nat) := (w >>> low) % (2^n)
def probe (z k high low : Nat) : Option (Nat × Nat) := do
  -- MOVZ W9,#imm16 and MOVK W9,#imm16,LSL #16 set all of X9.
  guard (z &&& 0xffe0001f == 0x52800009 && k &&& 0xffe0001f == 0x72a00009)
  -- The two SUB SP,SP instructions execute after the returning Darwin probe.
  guard (high &&& 0xffc003ff == 0xd14003ff && low &&& 0xffc003ff == 0xd10003ff)
  return (bits z 5 16 + 65536*bits k 5 16, 4096*bits high 10 12 + bits low 10 12)
"""]
    rows = []
    for pc in sorted(probes):
        start = max(addr for addr in image.starts if addr <= pc)
        require(start in guards and start <= pc-16 and pc+8 < guards[start]["save"],
                "probe outside the verified straight-line guard prologue")
        z,k,_,_,branch,high,low = words(image.read(pc-16,28))
        require(branch == 0xd63f0200,"expected checked Darwin probe call")
        n = ((z >> 5) & 65535) + 65536*((k >> 5) & 65535)
        lines += [f"def pair{pc} := probe {z} {k} {high} {low}",
                  f"theorem abi{pc} : pair{pc} = some ({n},{n}) := by decide +kernel",
                  f"theorem region{pc} (sp : Nat) (stack : {n} ≤ sp ∧ sp < 2^64 ∧ sp % 16 = 0) :",
                  f"    ((sp-{n})%16 = 0) ∧ sp-{n}+{n} = sp ∧ sp-{n} < 2^64 := by omega",
                  f"example : probe {z^32} {k} {high} {low} ≠ some ({n},{n}) := by decide +kernel"]
        rows.append({"pc":pc,"target":"___chkstk_darwin","caller_start":start,"requested_bytes":n})
    require(rows,"missing stack probes")
    lean_module(out,"StackProbes","\n".join(lines)+"\n")
    report = {"image_sha256":sha(image.data),"sites":rows,
              "domain":"valid private stack, fixed guard prologue and Darwin returning probe ABI"}
    write_json(out/"probes.json",report)
    return report


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ("image","guard_report","out"):
        cli.add_argument(key,type=Path)
    args=cli.parse_args()
    run(Image(args.image),json.loads(args.guard_report.read_bytes()),args.out)

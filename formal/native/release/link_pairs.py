"""Connect every A64 saved-X30 pair in the image to its byte-addressed stack effect."""

import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import annotate, linkage, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module


def run(image, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    paths = [out]
    sources = {
        "Flow": (HERE.parent / "Flow.lean").read_text(),
        "LinkRegister": (HERE / "link_register.lean.inc").read_text(),
        "GuardModel": "import Flow\n" + (HERE / "guards.lean.inc").read_text(),
        "LinkPair": (HERE / "link_pair.lean.inc").read_text(),
    }
    digests = {name: compile_module(out, name, src, paths) for name, src in sources.items()}
    starts, (imports, probes) = set(image.starts), linkage(image)
    rows = []
    for start in image.starts:
        code = words(image._function_bytes(start))
        depth, _ = annotate(start, code, starts, imports, probes)
        for i, word in enumerate(code):
            if word & 0x3a000000 != 0x28000000 or word & (1 << 26):
                continue
            if 30 not in (word & 31, (word >> 10) & 31):
                continue
            rows.append((start + i * 4, word, depth[i], bool(word & (1 << 22))))
    def site(pc, word, depth, load):
        return f"⟨{pc},{word},{depth},{str(load).lower()}⟩"
    pc, word, depth, load = next(row for row in rows if row[3])
    proof = "\n".join([
        "import LinkPair", "import Lean", "namespace Norito.Release.PairImage",
        "open Norito.Native.Flow Norito.Release.LinkPair Norito.Release.LinkRegister",
        "set_option maxRecDepth 65536", "def sites : List Site := [" + ",".join(site(*row) for row in rows) + "]",
        "theorem allChecked : sites.all checked = true := by decide +kernel",
        "theorem everyPair (member : s ∈ sites) (word : (s.pc,s.word) ∈ f.code)",
        "    (flow : eval env f.start f.finish s.word ⟨s.pc,s.depth⟩ = some es) (edge : e ∈ es)",
        "    (top : W) (m : Machine) :",
        "    Transition env f labels ⟨s.pc,s.depth⟩ (project top m) e (project top (execute s top m)) :=",
        "  pairTransition s (List.all_eq_true.mp allChecked s member) word flow edge top m",
        f"example : checked {site(pc,word ^ (1 << 22),depth,load)} = false := by decide +kernel",
        f"example : checked {site(pc,word,depth+16,load)} = false := by decide +kernel",
        "open Lean in", "run_cmd do", "  for ax in ← collectAxioms ``everyPair do",
        '    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
        "end Norito.Release.PairImage", "",
    ])
    digests["PairImage"] = compile_module(out, "PairImage", proof, paths)
    loads = sum(load for _, _, _, load in rows)
    require(loads and len(rows) > loads, "expected both store-pair and load-pair instructions")
    report = dict(image_sha256=sha(image.data), save=len(rows)-loads, restore=loads, sites=rows, modules=digests,
                  property="real paired stores and loads implement the saved link-register transition for every stack address, frame pointer, link register and byte memory")
    write_json(out / "link-pairs.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("out", type=Path)
    a = parser.parse_args()
    result = run(Image(a.image), a.out)
    print(result["save"], result["restore"])

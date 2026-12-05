"""Bind each return-continuation theorem to the exact linked caller and certified callee."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import re
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module


def sites_in(image):
    """Inventory every direct transfer that crosses an entry boundary or writes X30."""
    entries = set(image.starts)
    imports, _ = linkage(image)
    result = []
    for start in image.starts:
        body = image._function_bytes(start)
        for index, word in enumerate(words(body)):
            opcode = word >> 26
            if opcode not in (5, 37):
                continue
            pc = start + 4 * index
            dest = pc + 4 * signed(word & 0x3ffffff, 26)
            if opcode == 5 and start <= dest < start + len(body):
                continue
            if dest in imports:
                continue
            require(dest in entries, f"direct transfer to unknown entry at {pc:#x}")
            result.append(dict(caller=start, pc=pc, word=word, dest=dest, link=opcode == 37))
    return result


def literal(site):
    return f"⟨{site['pc']},{site['word']},{site['dest']},{str(site['link']).lower()}⟩"


def check_registers(registers, out, paths, count):
    """Check permissible integer-register destinations at each PC and stack depth."""
    model = compile_module(out, "RegisterWrites", (HERE / "register_writes.lean.inc").read_text(), paths)
    inputs = sorted(registers.glob("LinkRoutines*.lean"))
    batches = [(f.stem, [int(i) for i in re.findall(r"^def f(\d+) : Routine", f.read_text(), re.MULTILINE)])
               for f in inputs]
    require(sorted(i for _, ids in batches for i in ids) == list(range(count)), "missing native register-use input")
    def verify(batch):
        previous, ids = batch
        name = previous.replace("LinkRoutines", "Writes")
        lines = [f"import {previous}", "import RegisterWrites", "namespace Norito.Release.RegisterImage",
                 "open Norito.Native.Flow Norito.Release.LinkCandidate Norito.Release.RegisterWrites",
                 "set_option maxRecDepth 65536", "set_option maxHeartbeats 16000000"]
        for i in ids:
            lines.extend([f"theorem keep{i} : f{i}.code.all (fun w => ordinary w.2 (f{i}.depth w.1)) = true :=",
                          "  by decide +kernel"])
        lines.append("end Norito.Release.RegisterImage")
        return name, compile_module(out, name, "\n".join(lines) + "\n", paths)
    with ThreadPoolExecutor(max_workers=2) as pool:
        return model, dict(pool.map(verify, batches))


def run(image, registers, out):
    registers, out = registers.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    reportfile = registers / "link-register.json"
    cert = json.loads(reportfile.read_bytes())
    starts = list(image.starts)
    require(cert["image_sha256"] == sha(image.data) and
            [r["start"] for r in cert["routines"]] == starts, "different linked certificate inventory")
    require((registers/"LinkRegister.lean").read_bytes() == (HERE/"link_register.lean.inc").read_bytes() and
            (registers/"Flow.lean").read_bytes() == (HERE.parent/"Flow.lean").read_bytes(),
            "return certificate uses a different instruction model")
    paths = [out, registers]
    source_hashes = {"CallFrames": compile_module(out, "CallFrames", (HERE / "call_frames.lean.inc").read_text(), paths)}
    source_hashes["RegisterWrites"], writes = check_registers(registers, out, paths, len(starts))
    rows = sites_in(image)
    indices = {pc: i for i, pc in enumerate(starts)}
    def ref(row):
        i = (row["pc"] - row["caller"]) // 4
        return f"⟨e{indices[row['caller']]},e{indices[row['dest']]},{i},{literal(row)}⟩"
    declarations = []
    changed_dest = None
    for j, pc in enumerate(starts):
        body = image._function_bytes(pc)
        require(sha(body) == cert["routines"][j]["machine_sha256"], "different routine bytes")
        code = words(body)
        if changed_dest is None:
            for word in code:
                if word & 0x7f80001f == 0x52800000:
                    changed_dest = word | 30
                    break
        pairs = ",".join(f"({pc+4*i},{w})" for i, w in enumerate(code))
        declarations.extend([f"def e{j} : Entry env := ⟨f{j},marks{j},checked{j}⟩",
                             f"def bytes{j} : Nat × Nat × List (Nat × Nat) := ⟨{pc},{pc+len(body)},[{pairs}]⟩"])
    require(changed_dest is not None, "no immediate MOV into register zero for destination control")
    entries = ",".join(f"e{i}" for i in range(len(starts)))
    bodies = ",".join(f"bytes{i}" for i in range(len(starts)))
    kept = ",".join(f"⟨f{i},keep{i}⟩" for i in range(len(starts)))
    control = next(row for row in rows if row["link"])
    wrong_kind = dict(control, word=control["word"] ^ (1 << 31))
    wrong_displacement = dict(control, word=control["word"] ^ 1)
    wrong_callee = next(pc for pc in starts if pc != control["dest"])
    offset = (control["pc"] - control["caller"]) // 4
    wrong_idx = f"⟨e{indices[control['caller']]},e{indices[control['dest']]},{offset+1},{literal(control)}⟩"
    wrong_entry = f"⟨e{indices[control['caller']]},e{indices[wrong_callee]},{offset},{literal(control)}⟩"
    proof = "\n".join([
        *[f"import {name}" for name in writes], "import LinkedReturn", "import CallFrames", "import Lean", "namespace Norito.Release.PhysicalCalls",
        "open Norito.Native.Flow Norito.Release.LinkCandidate Norito.Release.LinkRegister",
        "open Norito.Release.CallFrames Norito.Release.RegisterImage Norito.Release.RegisterWrites",
        "set_option maxRecDepth 65536", "set_option maxHeartbeats 16000000", *declarations,
        f"def frames : List (Entry env) := [{entries}]", f"def bytes := [{bodies}]",
        "def identity (e : Entry env) := (e.f.start,e.f.finish,e.f.code)",
        "theorem physicalFrames : frames.map identity = bytes := rfl",
        "def inImage (e : Entry env) := e ∈ frames",
        "theorem frameBody (owned : inImage e) : identity e ∈ bytes := by",
        "  rw [← physicalFrames]; exact List.mem_map_of_mem owned",
        "def safe (f : Routine) := f.code.all (fun w => ordinary w.2 (f.depth w.1)) = true",
        f"def kept : List {{ f : Routine // safe f }} := [{kept}]",
        "theorem linkedKept : frames.map Entry.f = kept.map Subtype.val := rfl",
        "theorem ordinaryAt {a : Entry env} (member : inImage a) (fetch : (pc,w) ∈ a.f.code) :",
        "    ordinary w (a.f.depth pc) = true := by",
        "  have included : a.f ∈ frames.map Entry.f := List.mem_map_of_mem member",
        "  rw [linkedKept] at included",
        "  obtain ⟨v,_,equal⟩ := List.mem_map.mp included",
        "  rw [← equal] at fetch ⊢",
        "  exact List.all_eq_true.mp v.property (pc,w) fetch",
        "theorem linkedOrdinaryStep (member : inImage a) (fetch : (pc,w) ∈ a.f.code)",
        "    (keep : decode w (a.f.depth pc) = some .keep) (ds : destinations w = some outputs)",
        "    (writes : List (Nat × W)) (regs : Nat → W) (declared : ∀ p ∈ writes, p.1 ∈ outputs)",
        "    (edgeList : eval env a.f.start a.f.finish w ⟨pc,a.f.depth pc⟩ = some es) (edge : e ∈ es)",
        "    (privateBytes : (a.marks pc).slot = true → nextSlot = slot) :",
        "    Transition env a.f a.marks ⟨pc,a.f.depth pc⟩ ⟨regs 30,slot⟩ e ⟨applyWrites regs writes 30,nextSlot⟩ :=",
        "  ordinaryTransition (ordinaryAt member fetch) keep ds writes regs declared fetch edgeList edge privateBytes",
        f"example : destinations {changed_dest} = some [30] ∧ ordinary {changed_dest} 0 = false := by decide +kernel",
        "def refs : List (Ref env) := [" + ",".join(ref(r) for r in rows) + "]",
        "theorem allBound : refs.all bound = true := by decide +kernel",
        "theorem linkedReturnTarget (site : r ∈ refs) (slide oldLR : W)",
        "    (step : dispatch r.site.word (slide + BitVec.ofNat 64 r.site.pc) oldLR = some (pc,lr))",
        "    (returns : Trace env inImage r.dst lr finalPC) :",
        "    (r.site.pc,r.site.word) ∈ r.src.f.code ∧ pc = slide + BitVec.ofNat 64 r.dst.f.start ∧",
        "      finalPC = (if r.site.link then slide + BitVec.ofNat 64 r.site.pc + 4 else oldLR) :=",
        "  physicalReturn (List.all_eq_true.mp allBound r site) slide oldLR step returns",
        f"example : checksSite {literal(wrong_kind)} = false := by decide +kernel",
        f"example : checksSite {literal(wrong_displacement)} = false := by decide +kernel",
        f"example : bound ({wrong_idx} : Ref env) = false := by decide +kernel",
        f"example : bound ({wrong_entry} : Ref env) = false := by decide +kernel",
        "open Lean in", "run_cmd do", "  for th in [``linkedReturnTarget,``frameBody,``linkedOrdinaryStep] do",
        "    for ax in ← collectAxioms th do",
        '      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
        "end Norito.Release.PhysicalCalls", "",
    ])
    source_hashes["PhysicalCalls"] = compile_module(out, "PhysicalCalls", proof, paths)
    result = dict(image_sha256=sha(image.data), register_proof=sha(reportfile.read_bytes()), entries=len(starts),
                  direct_calls=sum(row["link"] for row in rows), tail_calls=sum(not row["link"] for row in rows),
                  modules=source_hashes, register_modules=writes, mutation_controls=["wrong fetched instruction index", "wrong callee frame", "BL changed to B", "wrong displacement", "GPR write redirected to X30"],
                  property="every linked returning trace, including internal tail chains, resumes at the address written or preserved by the actual call instruction",
                  domain=cert["domain"])
    write_json(out / "call-frames.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("image","registers","out"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    print(run(Image(args.image), args.registers, args.out))

"""Prove the return-address register invariant at every return and tail call in a Norito image."""

import argparse
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import annotate, lean_lookup, linkage, literal, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.control_bounds import successors


def candidate(start, code, depth, entries, imports, probes):
    region = range(start, start+4*len(code))
    marks = {start: 1}
    work = deque([start])
    while work:
        pc = work.popleft()
        i = (pc-start)//4
        w, mark = code[i], marks[pc]
        if w == 0xd63f0200 or w >> 26 == 37:
            after = mark & 2
        elif w & 0x3a000000 == 0x28000000 and (w >> 26) & 1 == 0 and w >> 10 & 31 == 30:
            bit = 2 if w >> 22 & 1 else 1
            after = 3 if mark & bit else 0
        else:
            after = mark
        kind, successor_pcs = successors(pc, w, imports, probes, entries, region)
        require(kind != "return" or after & 1, f"return lost the entry link register at {pc:#x}")
        for dest in successor_pcs:
            new = after if depth[(dest-start)//4] >= 8 else after & 1
            if dest in marks:
                new &= marks[dest]
            if marks.get(dest) != new:
                marks[dest] = new
                work.append(dest)
    require(len(marks) == len(code), "unclassified return-address control state")
    return [marks[pc] for pc in region[::4]]


def piecewise(start, values, render):
    changes = [(start + 4*i, render(v)) for i, v in enumerate(values) if i == 0 or v != values[i-1]]
    var = "_" if len(changes) == 1 else "p"
    return f"fun {var} => " + lean_lookup(changes)


def run(image, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    path = [out]
    compile_module(out, "Flow", (HERE.parent / "Flow.lean").read_text(), path)
    compile_module(out, "LinkRegister", (HERE / "link_register.lean.inc").read_text(), path)
    starts = set(image.starts)
    imports, probes = linkage(image)
    fatal = [pc for pc,s in imports.items() if s in ("___stack_chk_fail", "_exit")]
    namespace = "Norito.Release.LinkCandidate"
    header = ["import LinkRegister", "import Lean", f"namespace {namespace}",
              "open Norito.Native.Flow Norito.Release.LinkRegister", "set_option maxRecDepth 65536",
              "set_option maxHeartbeats 16000000"]
    env = f"⟨{literal(sorted(starts))},{literal(sorted(imports))},{literal(sorted(fatal))},{literal(sorted(probes))}⟩"
    compile_module(out, "LinkImage", "\n".join([*header, "def env : Env := "+env, "end "+namespace]), path)
    header[0] = "import LinkImage"
    counts = Counter()
    rows = []
    batches = []
    batch = []
    nwords = 0
    mark = ["⟨false,false⟩","⟨true,false⟩","⟨false,true⟩","⟨true,true⟩"]
    control = []
    restore_control = []
    for i, start in enumerate(image.starts):
        body = image._function_bytes(start)
        code = words(body)
        d, tally = annotate(start, code, starts, imports, probes)
        labels = candidate(start, code, d, starts, imports, probes)
        pairs = "["+",".join(f"({start+4*j},{w})" for j,w in enumerate(code))+"]"
        saves = [j for j,w in enumerate(code) if w & 0x3a400000 == 0x28000000 and w & 0x7fff == 0x7bfd]
        reloads = [j for j,w in enumerate(code) if w & 0x3a400000 == 0x28400000 and w & 0x7fff == 0x7bfd]
        if saves and not control:
            j = saves[0]
            w, dep = code[j], d[j]
            control = [
                f"example : decode {w} {dep} = some .save ∧ decode {w ^ (1<<15)} {dep} = none := by decide +kernel",
                f"example : decode {code[reloads[0]]} {d[reloads[0]]} = some .restore ∧",
                f"    decode {code[reloads[0]] ^ (1<<22)} {d[reloads[0]]} = some .save := by decide +kernel",
            ]
        if not restore_control:
            for j in reloads:
                if labels[j] == 2 and j+1 < len(labels) and labels[j+1] & 1:
                    pc, w = start + 4*j, code[j]
                    restore_control = [f"example : checks env f{i} marks{i} ({pc},{w}) = true ∧",
                                       f"    checks env f{i} marks{i} ({pc},{w ^ (1<<22)}) = false := by decide +kernel"]
                    break
        counts.update(tally)
        counts.update(saved=len(saves), restored=len(reloads))
        rows.append(dict(start=start, machine_sha256=sha(body), instructions=len(code), saved=bool(saves)))
        batch.extend([f"def f{i} : Routine := ⟨{start},{start+len(body)},{pairs},{piecewise(start,d,str)}⟩",
                      f"def marks{i} : Nat → Mark := {piecewise(start,labels,mark.__getitem__)}",
                      f"theorem checked{i} : Certified env f{i} marks{i} := ⟨by decide +kernel,rfl,by decide +kernel⟩"])
        nwords += len(code)
        if nwords >= 380:
            batches.append(batch)
            batch, nwords = [], 0
    if batch:
        batches.append(batch)
    def check_batch(item):
        index, decls = item
        name = f"LinkRoutines{index}"
        compile_module(out, name, "\n".join([*header,*decls,"end "+namespace])+"\n", path)
        return name
    with ThreadPoolExecutor(max_workers=2) as pool:
        modules = list(pool.map(check_batch, enumerate(batches)))
    require(restore_control, "no live saved-LR return control")
    final = [*["import "+m for m in modules],*header[2:],
             "def Linked (f : Routine) := f ∈ ["+",".join(f"f{i}" for i in range(len(rows)))+"]",
             "theorem linkedHasCertificate (linked : Linked f) : ∃ marks, Certified env f marks := by",
             "  simp only [Linked,List.mem_cons,List.not_mem_nil,or_false] at linked",
             "  rcases linked with "+" | ".join(["rfl"]*len(rows)),
             *[f"  · exact ⟨_,checked{i}⟩" for i in range(len(rows))],
             "theorem linkedReturn (linked : Linked f) : ∃ labels, Certified env f labels ∧",
             "    ∀ {incoming q v depth u}, Run env f labels incoming q v →",
             "      Transition env f labels q v (.ret depth) u → depth = 0 ∧ u.reg = incoming := by",
             "  obtain ⟨labels,cert⟩ := linkedHasCertificate linked",
             "  exact ⟨labels,cert,fun run step => returnToCaller cert run step⟩",
             "theorem linkedTail (linked : Linked f) : ∃ labels, Certified env f labels ∧",
             "    ∀ {incoming q v dstPC depth u}, Run env f labels incoming q v →",
             "      Transition env f labels q v (.tailCall dstPC depth) u → u.reg = incoming := by",
             "  obtain ⟨labels,cert⟩ := linkedHasCertificate linked",
             "  exact ⟨labels,cert,fun run step => tailPreservesCaller cert run step⟩",
             *control, *restore_control, "open Lean in", "run_cmd do", "  for th in [``linkedReturn,``linkedTail] do",
             "    for ax in ← collectAxioms th do",
             '      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
             "end "+namespace]
    proof = compile_module(out,"LinkedReturn","\n".join(final)+"\n",path)
    result = dict(image_sha256=sha(image.data), proof_sha256=proof, routines=rows, instructions=sum(r["instructions"] for r in rows),
                  counts=dict(counts), property="at every normal return SP is balanced and X30 equals the incoming link; tail transfers preserve that link",
                  domain="normal instruction flow and ABI calls, private saved return-address slot unaffected by other stores while live")
    write_json(out/"link-register.json",result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image",type=Path)
    parser.add_argument("out",type=Path)
    a=parser.parse_args()
    print(run(Image(a.image),a.out)["counts"])

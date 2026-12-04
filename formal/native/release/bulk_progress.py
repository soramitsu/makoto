"""Prove full return of Norito's span and owned text writers on the linked ARM64 words."""

import argparse
from graphlib import TopologicalSorter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release.control_bounds import lean_module, successors

# (loop entry, interval start, interval end, unique exit), in bytes from the symbol.
# Counter registers are checked by instruction decoding and the universal descent theorem.
LOOPS = {
    "payload::put_span": [
        (0x34, 0x34, 0x44, 0x44, "shift", 12),
        (0xa4, 0xa4, 0xb4, 0xb4, "shift", 13),
        (0xe0, 0xc4, 0xf8, 0x118, "shift", 12),
        (0x1b8, 0x1a4, 0x1d0, 0x1d4, "down", 2),
    ],
    "text::write": [
        (0x30, 0x30, 0x40, 0x40, "shift", 11),
        (0xa4, 0xa4, 0xb4, 0xb4, "shift", 12),
        (0xe0, 0xc4, 0xf8, 0x12c, "shift", 11),
        (0x1c8, 0x1c8, 0x208, 0x208, "up", 10),
    ],
}


def op(pc, w):
    d, n, m = w % 32, (w >> 5) % 32, (w >> 16) % 32
    if w >> 26 == 5:
        return f".jump {pc+4*signed(w%2**26,26)}"
    dst = pc + 4*signed((w >> 5) % 2**19, 19)
    if w & 0xfe000000 == 0xb4000000:
        return f".cb {d} {str(not (w >> 24) % 2).lower()} {dst}"
    if w & 0xff000010 == 0x54000000:
        return f".cond {w%16} {dst}"
    if w & 0xffc0fc00 == 0xd340fc00:
        return f".lsr {d} {n} {(w>>16)%64}"
    if w & 0xffe0ffe0 == 0xaa0003e0:
        return f".mov {d} {m}"
    if w & 0xfffffc00 in (0x91000400,0xf1000400):
        return (".inc" if w >> 28 == 9 else ".subsOne") + f" {d} {n}"
    if w & 0xffe0fc1f == 0xeb00001f:
        return f".cmp {n} {m}"
    if w & 0xffe0fc00 == 0x38206800:
        return ".noop"
    if w & 0xfffffc00 == 0x38401400:
        require(d != n and d != 31 and n != 31, "ambiguous post-indexed load")
        return f".postLoad {d} {n}"
    # The kernel decoder independently restricts this overapproximation to known opcodes.
    return f".havoc {d}"


def loop_proof(body, base, params):
    h, a, b, end, kind, reg = params
    head, lo, hi, exit_pc = (base+p for p in (h, a, b, end))
    seen = set()

    def tree(p, trail):
        if trail and p in (exit_pc, head):
            return f"(.leaf {p})", 0
        require(lo <= p < hi and p not in trail, "additional loop exit or cycle")
        seen.add(p)
        w = body[(p-base)//4]
        instruction = op(p,w)
        tag, targets = successors(p,w,{},set(),set(),None)
        children = [tree(q, trail | {p}) for q in targets]
        require(tag in ("choose","next"), "internal transfer in bulk loop")
        ctor = "branch" if tag == "choose" else "linear"
        return (f"(.{ctor} {p} ({instruction}) {' '.join(t for t,_ in children)})",
                1+max(n for _,n in children))

    path, depth = tree(head,set())
    require(seen == set(range(lo,hi,4)), "unbound loop instructions")
    rank = {"shift":f"(s.x {reg}).toNat","down":f"positiveDistance (s.x {reg})",
            "up":f"positiveDistance (s.x 19 - s.x {reg})"}[kind]
    end_test = {"shift":f"s.x {reg} >>> 14 = 0", "down":f"s.x {reg}-1#64 = 0#64",
                "up":f"s.x 19 = s.x {reg}+1#64"}[kind]
    upper = (1<<64) + 1
    upper_defs = "rank" if kind == "shift" else "rank,positiveDistance"
    bound = upper*depth
    lines = [f"namespace L{head}", f"def tree : Tree := {path}", f"def rank (s : State) := {rank}",
             f"theorem checked : tree.valid read {head} {exit_pc} = true := by decide +kernel",
             f"theorem descends : Descent tree {head} {exit_pc} rank := by",
             "  intro s sel fresh",
             f"  by_cases stop : {end_test}",
             "  all_goals simp [tree,Tree.run,applyInsn,put,rank, *] <;> repeat' first | apply shiftReduces; assumption | apply downReduces; assumption | apply upReduces; assumption | split <;> simp_all",
             f"theorem regionBound : Region read {head} {exit_pc} {bound} := by",
             f"  refine ⟨tree,{upper},rfl,checked,?_,by decide +kernel,?_⟩",
             f"  · intro s; apply bounded _ _ _ rank descends {upper} s",
             f"    simp only [{upper_defs}]; first | exact Nat.lt_trans (BitVec.isLt _) (by decide) | split <;> first | decide | exact Nat.lt_trans (BitVec.isLt _) (by decide)",
             f"  · exact fun s sel fresh => decodedTrip tree read {head} {exit_pc} checked sel fresh s",
             f"end L{head}"]
    return lines, (head, exit_pc, seen, bound)


def build(image, core):
    entries = {"::".join(core["fns"][i]["name"][k] for k in ("module","name")):(base,data)
               for i,(base,data) in image.core_entries(core).items()}
    imports, probes = linkage(image)
    libc = sorted(p for p,s in imports.items() if s in {"_memmove","_memcpy"})
    require(len(libc)==2, "missing Darwin imports")
    lines = ["import BulkProgress","open Norito.Release.BulkProgress Norito.Release.Bounds Norito.Native.Flow",
             "set_option maxRecDepth 32768","set_option maxHeartbeats 4000000", "namespace BulkEntries",
             f"def env : Env := ⟨#[],#[{','.join(map(str,libc))}],#[],#[]⟩"]
    report = {}
    for name, regions in LOOPS.items():
        base, data = entries[name]
        body = words(data)
        lines += [f"namespace E{base}",f"def raw : Array Nat := #[{','.join(map(str,body))}]",
                  "def word (pc : Nat) : Option Nat := do",
                  f"  guard (pc ≥ {base} && (pc-{base})%4 == 0); raw[(pc-{base})/4]?",
                  "def read (pc : Nat) : Option Insn := do decodeLoop pc (← word pc)"]
        loops = {}
        mid = set()
        for region in regions:
            fragment, (head, exit_pc, seen, budget) = loop_proof(body,base,region)
            lines.extend(fragment)
            require(not mid & seen and head not in loops, "overlapping phases")
            mid.update(seen-{head})
            loops[head] = exit_pc, budget
        lines += ["def event (p : Nat) : Option Norito.Release.BulkProgress.Event := do"]
        for h,(e,_) in loops.items():
            lines.append(f"  if p = {h} then return .region {e}")
        lines += [f"  return .op (← decode env false {base} {base+len(data)} p (← word p))"]
        graph = {}
        for i, w in enumerate(body):
            pc = base+4*i
            if pc in mid:
                continue
            if pc in loops:
                graph[pc] = "region", (loops[pc][0],)
            else:
                graph[pc] = successors(pc,w,imports,probes,image.starts,None)
        require(all(q in graph for _,dst in graph.values() for q in dst), "side entry into bulk loop")
        costs = {}
        for pc in TopologicalSorter({p:v[1] for p,v in graph.items()}).static_order():
            kind,targets = graph[pc]
            budget = loops[pc][1] if kind == "region" else 1
            costs[pc] = budget+max((costs[t] for t in targets),default=0)
            ctor = {"return":"ret","next":"go","choose":"choose","region":"region"}[kind]
            args = ["(by decide +kernel)"]
            if kind=="region":
                args.append(f"L{pc}.regionBound")
            args.extend(f"p{t}" for t in targets)
            lines.append(f"theorem p{pc} : Ends event read {pc} {costs[pc]} := .{ctor} " + " ".join(args))
        # Replacing the entry of the shift loop with a branch to itself invalidates the tree.
        first = next(iter(loops))
        lines += [f"example : L{first}.tree.valid (fun p => if p = {first} then decodeLoop p 0x14000000 else read p) {first} {loops[first][0]} = false := by decide +kernel",
                  f"end E{base}"]
        report[name] = {"pc":base,"instruction_bound_including_ret":costs[base],"loops":len(loops),
                        "linked_words":len(body),"self_loop_control_pc":first}
    pairs = [(r["pc"],r["instruction_bound_including_ret"]) for r in report.values()]
    lines += ["def entries : List (Nat × Nat) := ["+",".join(f"({pc},{n})" for pc,n in pairs)+"]",
              "def FinishAt (p budget : Nat) : Prop := match p with"]
    for pc,_ in pairs:
        lines += [f"  | {pc} => Ends E{pc}.event E{pc}.read {pc} budget"]
    lines += ["  | _ => False", "theorem named : ∀ p budget, (p,budget) ∈ entries → FinishAt p budget := by",
              "  intro p budget h; simp [entries] at h",
              "  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩"]
    for p,_ in pairs:
        lines.append(f"  · exact E{p}.p{p}")
    return "\n".join(lines+["end BulkEntries","#print axioms BulkEntries.named",""]), report


def run(image, core, out):
    out = out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    for module, path in (("Flow", HERE.parent/"Flow.lean"),("ControlBounds", HERE/"ControlBounds.lean.inc"),
                         ("BulkProgress",HERE/"BulkProgress.lean.inc")):
        lean_module(out,module,path.read_text())
    source, entries = build(image,core)
    lean_module(out,"BulkEntries",source)
    report = {"entries":entries, "image_sha256":sha(image.data),"proof_sha256":sha(source.encode()),
              "domain":"normal ARM64 instructions, valid memory and stack, returning Darwin memcpy and memmove",
              "units":"linked instructions through RET including the BL at each returning Darwin import"}
    write_json(out/"bulk-progress.json",report)
    return report


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out"):
        parser.add_argument(key,type=Path)
    args=parser.parse_args()
    print(run(Image(args.image),json.loads(args.core.read_bytes()),args.out)["entries"])

"""Select checked witnesses for every ordered caller and operand site."""
from collections import Counter
import json

import inner_join as join
import inner_plain as plain
import inner_replies as replies
from open_operands import check, dims
from operand_proofs import HERE


def tickets(lines, rows, family, owner, constructor):
    pairs = sorted((p,j) for _,_,p,f,j,_ in rows if f==family)
    page = family+"Pages"
    get = family+"Found"
    lines.append(f"def {page} : List (List (Nat × {owner}.Ticket)) := [")
    groups = []
    for n in range(0,len(pairs),16):
        groups.append("["+",".join(f"({p},{owner}.q{j})" for p,j in pairs[n:n+16])+"]")
    lines.append(",\n".join(groups)+"]")
    lines += [
        f"theorem {get} : {page}.flatten = indexed {owner}.table := by rfl",
        f"def use{owner} (p : Nat) (x : {owner}.Ticket) (i j : Nat)",
        f"    (hit : {page}[i]?.bind (fun xs => xs[j]?) = some (p,x)) : Stamp :=",
        f"  .{constructor} p x (bucket (by rw [← {get}]; exact lookupPage hit))",
    ]
    return {j:f"use{owner} {p} {owner}.q{j} {i//16} {i%16} rfl"
            for i,(p,j) in enumerate(pairs)}


def render(rows, labels, sites, bits):
    check(len(rows)==len(labels)==len(sites)==11235 and len(bits)==4817,"site census")
    lines = ["import InnerCoverage","namespace NiuePay.InnerCoverage",
             "open InnerJoin InnerChain","set_option autoImplicit false",
             "set_option maxRecDepth 65536","set_option maxHeartbeats 64000000",
             "noncomputable section"]
    a,b = [sum(1<<i for i,bit in enumerate(bits) if bit[col]) for col in (0,1)]
    lines += ["def ver (i : Nat) : Bool × Bool :=",
              f"  ((0x{a:x} : Nat).testBit i,(0x{b:x} : Nat).testBit i)",
              "theorem valid : (List.range 4817).map ver = InnerPlain.verdicts := by rfl"]
    cells = {fam:tickets(lines,rows,fam,owner,tag) for fam,owner,tag in
             [("builtin","InnerBuiltin","builtin"),("replies","InnerReplies","reply")]}
    lines += ["def guardCell (x : InnerGuarded.Ticket) (i : Nat)",
              "    (hit : InnerGuarded.inventory[i]? = some x) : Stamp :=",
              "  .guarded x (List.mem_of_getElem? hit)"]
    ordered = []
    seen = Counter()
    for (k,i,p,f,j,_),label,(g,u) in zip(rows,labels,sites,strict=True):
        check(label[:2]==[k,i] and p==u and j==seen[f] and (f=="plain")==bits[p][g],
              "caller witness")
        seen[f] += 1
        if f=="plain":
            term = f".plain {str(g).lower()} {p}"
        elif f=="guarded":
            term = f"guardCell InnerGuarded.q{j} {j} rfl"
        else:
            term = cells[f][j]
        ordered.append(term)
    check(seen==dict(plain=10495,guarded=71,builtin=330,replies=339),"coverage partition")
    names = []
    for n in range(0,len(ordered),96):
        name = f"p{n}"
        names.append(name)
        lines.append(f"def {name} : List Stamp := ["+",".join(ordered[n:n+96])+"]")
    lines += ["def stamps := ["+",".join(names)+"].flatten",
              "theorem sameSlots : stamps.map slot = OrderedSites.rows := by rfl",
              "theorem sameMarks : stamps.map loc = List.zipWith mask stamps",
              "    (locations InnerJoin.inventory InnerPaths.inventory) := by rfl",
              "theorem checked : stamps.all (ready ver) = true := by decide +kernel",
              "theorem every (j : Fin 3909) (i : Fin (decoder j).count) :",
              "    Covered (decoder j) i.val (lookup (decoder j) i) (bodyAt j) :=",
              "  discharge ver stamps valid sameSlots sameMarks checked j i"]
    lines.extend("#print axioms "+key for key in
                 ["valid","builtinFound","repliesFound","sameSlots","sameMarks","checked","every"])
    return "\n".join(lines+["end","end NiuePay.InnerCoverage",""])


def generate(operands, joined, reply):
    _,raw = dims.pinned(joined,join.REPORT)
    _,bound = dims.pinned(reply,replies.REPORT)
    rows = json.loads(bound["partition.json"])
    labels,sites = [json.loads(raw[key+".json"]) for key in ("labels","sites")]
    bits = [(not gate and not bad,not bad) for gate,bad in plain.scan(operands,raw)]
    return {"InnerCoverage":(HERE/"InnerCoverage.lean").read_text(),
            "InnerCoverageRows":render(rows,labels,sites,bits)}

#!/usr/bin/env python3
"""Prove operand availability at every selected site with a closed program."""
from collections import Counter
import json
from pathlib import Path
import re

from open_operands import abi,check,dims,read
import execution_sites as sites
import inner_join as join
import operand_proofs as proof

REPORT = "3c34df7d91693938090bf9c30a50bebcbf5acb14a6fdd6ea89da574163080a8a"
FALSE = ["closed (.oracle \"missing\" 0 (.num 0) (.num 0) (.num 0) (.num 0) (.num 0)) = true",
         "simple Scalar.Corpus.shape22 = true",
         "simple Scalar.Corpus.shape109 = true",
         "closed (.ite (.num 1) (.num 0) (.num 0)) = false"]


def generate(bits):
    lines = ["import InnerPlain","namespace NiuePay.InnerPlain",
             "open OperandCorpus OperandMachine OperandSites InnerJoin",
             "set_option autoImplicit false","set_option maxRecDepth 65536",
             "set_option maxHeartbeats 32000000","noncomputable section"]
    pages = []
    for i in range(0,len(bits),96):
        name = "p"+str(i)
        pages.append(name)
        data = ",".join(f"({str(u).lower()},{str(v).lower()})" for u,v in bits[i:i+96])
        lines.append(f"def {name} : List (Bool × Bool) := [{data}]")
    lines.append("def verdicts := ["+",".join(pages)+"].flatten")
    lines.append("""theorem checked :
    programs.map (fun p => (plain false p,plain true p)) = verdicts := by rfl

theorem accepted : verdicts.countP Prod.snd = 4523 := by decide +kernel

def good (s : Site) : Prop :=
  ∃ a b, verdicts[s.index.val]? = some (a,b) ∧ (if s.gated then b else a) = true

theorem at_site (s : Site) (r : Registers) (yes : good s) : atCall s r := by
  obtain ⟨a,b,v,h⟩ := yes
  have bound : s.index.val < programs.length := by rw [size]; exact s.index.isLt
  rw [← checked,List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some] at v
  have both : (plain false s.program,plain true s.program) = (a,b) := Option.some.inj v
  apply free
  cases flag : s.gated <;> rw [flag] at h
  · exact (congrArg Prod.fst both).trans h
  · exact (congrArg Prod.snd both).trans h

theorem available (d : Decoder) (m : d ∈ inventory) (r : Registers) (l : Lengths)
    (i : Fin d.count) (hit : (InnerJoin.select d r l false).2 = .call i.val)
    (yes : good (lookup d i)) :
    (labels inventory)[d.offset+i.val]? = some (tag d i.val) ∧
    (InnerJoin.select d r l true).2 = .call i.val ∧
      ∃ vs, vs.length = (lookup d i).program.2.length ∧ ∀ c,
        evaluate (lookup d i) r (at_site _ _ yes) c = some (.invoke vs) :=
  InnerJoin.invoke d m r l i hit (at_site _ _ yes)

#print axioms checked
#print axioms accepted
#print axioms at_site
#print axioms available
end
end NiuePay.InnerPlain
""")
    return "\n".join(lines)


def scan(operands,raw):
    parents = {key:dims.pinned(operands/key,sites.PARENTS[key])[1]
               for key in ("closure","writes","scalar")}
    programs,locals_ = [json.loads(parents["closure"][k+".json"]) for k in ("programs","locations")]
    traces = json.loads(parents["writes"]["traces.json"])
    scalar = parents["scalar"]["ScalarCorpus.lean"]
    check(scalar==raw["ScalarCorpus.lean"],"scalar parent")
    guards = dict(re.findall(r"^def shape(\d+) : Shape := ⟨\.(\w+)",scalar.decode(),re.M))
    results = []
    for names,atoms in programs:
        refs = [int(a[1:]) for a in atoms if a[0]=="w"]+[locals_[int(p[1:])][2] for p in names]
        conditional = any(traces[t][0] for t in refs)
        checks = set()
        if any('"reply"' in json.dumps(traces[t]) for t in refs):
            checks.add("reply")
        for a in atoms:
            check(a[0] in "bdwsh","unknown formula")
            if a[0]=="h":
                checks.add("helper")
            if a[0]=="s":
                if a in ("s22","s109"):
                    checks.add("IT" if a=="s22" else "SIMD")
                if guards[a[1:]]!="any":
                    checks.add(guards[a[1:]])
        results.append((conditional,sorted(checks)))
    return results


def audit(operands,joined):
    report,raw = dims.pinned(joined,join.REPORT)
    check(report["model"]==abi.dec.MODEL and report["parents"]["sites"]==sites.REPORT,
          "incompatible join")
    results = scan(operands,raw)
    bits = [[not gated and not bad,not bad] for gated,bad in results]
    labels,rows = [json.loads(raw[name+".json"]) for name in ("labels","sites")]
    good,remaining = [],[]
    for n,((k,i,target),(flag,code)) in enumerate(zip(labels,rows,strict=True)):
        entry = [k,i,n,code]
        gated,bad = results[code]
        check(not gated or flag,"missing gate")
        if bits[code][flag]:
            good.append(entry)
        else:
            check(bad,"inconsistent flag")
            remaining.append([*entry,bad])
    check(len(bits)==4817 and len(good)==10495 and len(remaining)==740,"availability count")
    files = {k[:-5]:v.decode() for k,v in raw.items() if k.endswith(".lean")}
    files["InnerPlain"] = (proof.HERE/"InnerPlain.lean").read_text()
    files["InnerPlainRows"] = generate(bits)
    info = dict(model=abi.dec.MODEL,join=join.REPORT,available=len(good),remaining=len(remaining),
                programs=sum(v for u,v in bits),gated=sum(v and not u for u,v in bits),
                assumptions=Counter(k for *_,checks in remaining for k in checks))
    return files,dict(available=good,remaining=remaining,verdicts=bits),info


def main():
    cli = proof.parser(__doc__)
    for name in ("join","operands"):
        cli.add_argument("--"+name,type=Path,required=True)
    a = cli.parse_args()
    tree = a.packet/"inputs/new/arm-v9.4-a"
    for name,digest in abi.source.pin.arm(tree,"new")[0]["inputs"]:
        read(tree/name,12<<20,digest)
    read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    dims.pinned(a.root/"execution-dimensions",dims.REPORT)
    files,tables,info = audit(a.operands,a.join)
    proof.seal(a,REPORT,files,tables,info,"import InnerPlainRows\nopen NiuePay NiuePay.InnerPlain",FALSE)
    print("Discharged operand availability for 10,495 sites.")


if __name__=="__main__":
    main()

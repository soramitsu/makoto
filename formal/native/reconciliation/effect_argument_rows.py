"""Emit the ordered argument certificates from the authenticated program tables."""
import re
from open_operands import check


def safe(kind,key,source):
    head = f"def proof_{kind}_{key} : Witness .{kind} :=\n"
    tag,num = key[0],key[1:]
    if tag=="s":
        shape = "shape"+num
        match = re.search(rf"^def {shape} : Shape := ⟨[.]\w+, fun e allowed => number (.*) \(by decide\)⟩$",source,re.M)
        check(match,"unexpected scalar "+shape)
        term = match[1]
        code = f"""  ⟨.scalar Corpus.{shape},by
    intro x ok
    let e := OperandClosure.inputs x false
"""
        if "allowed" in term:
            code += f"    have allowed := (Scalar.domain e Corpus.{shape}.guard).mp ok\n"
        return head+code+f"    exact scalar .{kind} {term} (by decide) (by decide) (by decide)⟩"
    if tag=="w":
        return head+f"  ⟨.writes ExecutionWrites.t{num},trace _ rfl (by decide +kernel)⟩"
    if tag=="h":
        check(num=="7","helper is not unknownInt")
        return head+"  ⟨.helper ExecutionHelpers.rule7,fun _ _ => ⟨0,rfl,by decide,by decide⟩⟩"
    check(tag=="b" and num in ("44","205","236","251"),"base")
    stem = head+f"  ⟨.base a{num} rfl,by\n    intro x _\n"
    if num=="44":
        return stem+"    exact ⟨1,rfl,by decide,by decide⟩⟩"
    if num=="236":
        return stem+"""    let val := (ExecutionOperands.slice field64 x.frame.word).toNat
    have hi : val < 256 := (ExecutionOperands.slice field64 x.frame.word).isLt
    exact ⟨val,rfl,by change (0 : Int) ≤ val; omega,by change (val : Int) ≤ 65535; omega⟩⟩"""
    f,t,a,b = ("49",0,1,2) if num=="205" else ("84",1,128,64)
    return stem+f"""    let n := if decide ((ExecutionOperands.slice field{f} x.frame.word).toNat = {t}) = true
             then ({a}:Nat) else {b}
    refine ⟨n,rfl,?_,?_⟩ <;> unfold n <;> split <;> decide⟩"""


HEADER = """import EffectArguments
namespace NiuePay.ArgumentRows
open EffectArguments OperandPlan ExecutionOperands.Fixed Scalar
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
noncomputable section

structure Witness (k : Param) where
  f : Formula
  good : Safe k f
"""


def make(progs,requests,source):
    keys = [(name,progs[p][1][i]) for _,p,i,name in requests]
    lines = [HEADER]
    for kind,k in sorted(set(keys)):
        lines.append(safe(kind,k,source))
    lines.append("""
structure Claim where
  site : Nat
  program : Nat
  position : Nat
  param : Param
  proof : Witness param
""")
    rows = [f"⟨{n},{p},{i},.{name},proof_{name}_{k}⟩" for (n,p,i,name),(_,k)
            in zip(requests,keys,strict=True)]
    parts = []
    for first in range(0,len(rows),40):
        part = "batch"+str(first)
        parts.append(part)
        lines.append(f"def {part} : List Claim := ["+",\n".join(rows[first:first+40])+"]")
    lines.append("def claims := ["+",".join(parts)+"].flatten")
    for dest,ns,code,total,page in (("sitePages","OrderedSites","p",11235,96),
                                    ("programPages","OperandCorpus","g",4817,64)):
        parts = [f"{ns}.{code}{i}.zipIdx {i}" for i in range(0,total,page)]
        lines.append(f"def {dest} := ["+",".join(parts)+"]")
    lines.append("""
theorem count : claims.length = 721 := by rfl
#print axioms count
end
end NiuePay.ArgumentRows
""")
    return "\n".join(lines)

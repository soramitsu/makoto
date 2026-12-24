#!/usr/bin/env python3
"""Discharge total helper rules and exclude reserved immediate indices."""
from collections import Counter
import json
from pathlib import Path
import re

import execution_sites as sites
import inner_guarded as guarded
import operand_proofs as proof
from open_operands import abi,check,dims,read

REPORT = "93bb6c9079bb8803165cabfc29c985032966abd854acd58b0f4dd08408487e98"
FALSE = ["accepted .direct ExecutionHelpers.rule0 = true",
         "accepted .direct ExecutionHelpers.rule16 = true",
         "accepted .sve ExecutionHelpers.rule25 = true",
         "zero (.assembled (.literal 1 1 (by decide)) (by decide)) = true"]


def program(rows):
    lines = ["import InnerBuiltinPaths","namespace NiuePay.InnerBuiltin",
             "open OperandMachine OperandSites InnerPaths",
             "set_option autoImplicit false","set_option maxRecDepth 65536",
             "set_option maxHeartbeats 32000000","noncomputable section",
             """structure Ticket where
  decoder : String
  localIndex : Nat
  globalIndex : Nat
  gated : Bool
  mode : Mode
  code : Code
  path : matchesPath code.early mode
"""]
    buckets = [[] for _ in range(4817)]
    for i,(key,local,n,idx,mode,gated,start,guard) in enumerate(rows):
        check(re.fullmatch(r"\w+",key,re.ASCII),"decoder")
        early = f"(InnerPaths.chunk{start//32*32}[{start%32}]'(by decide))"
        chosen = "exact ⟨_,_,rfl⟩"
        witness = {"direct":"trivial","it":"trivial","fp":chosen,"sve":"exact ⟨_,_,_,rfl,_,_,rfl⟩",
                   "vmov":"exact ⟨_,_,_,rfl,_,_,rfl⟩",
                   "no15":("left; " if guard=="e766" else "right; ")+chosen}[mode]
        lines.append(f'def q{i} : Ticket := ⟨"{key}",{local},{n},{str(gated).lower()},.{mode},'
                     f'{early},by {witness}⟩')
        buckets[idx].append("q"+str(i))
    chunks = []
    for i in range(0,len(buckets),96):
        name = "p"+str(i)
        chunks.append(name)
        data = ",".join("["+",".join(c)+"]" for c in buckets[i:i+96])
        lines.append(f"def {name} : List (List Ticket) := [{data}]")
    lines.append("def table := ["+",".join(chunks)+"].flatten")
    lines.append("""def profile (b : List Ticket) : Profile := b.map (fun x => (x.gated,x.mode))
theorem count : table.flatten.length = 330 := by rfl
theorem certified : validRows OperandCorpus.programs (table.map profile) = true := by decide +kernel
def site (i : Fin 4817) (t : Ticket) : Site := ⟨t.gated,i⟩

theorem enough (i : Fin 4817) (b : List Ticket) (x : Ticket) (r : Registers)
    (found : table[i.val]? = some b) (member : x ∈ b) (ok : requires r x.mode) :
    atCall (site i x) r :=
  available _ certified _ (profile b) _ _ (by simp [site,found])
    (List.mem_map.mpr ⟨x,member,rfl⟩) ok

theorem from_path {σ : Type} (i : Fin 4817) (b : List Ticket) (x : Ticket)
    (found : table[i.val]? = some b) (member : x ∈ b) (r : Registers)
    (m : Machine σ) (s t : Store σ) (word : m.lengths.word = r.word.toNat)
    (ok : source m x.code.early s = .ok t) (entered : branch m r x.mode) :
    atCall (site i x) r :=
  enough i b x r found member (required m s t _ r word _ x.path ok entered)

#print axioms count
#print axioms certified
#print axioms enough
#print axioms from_path
end
end NiuePay.InnerBuiltin
""")
    return "\n".join(lines)


def audit(operands,prior,early):
    parent,raw = dims.pinned(prior,guarded.REPORT)
    files = {k[:-5]:v.decode() for k,v in raw.items() if k.endswith(".lean")}
    data = {}
    for kind in ("closure","helpers"):
        _,bundle = dims.pinned(operands/kind,(sites.PARENTS|sites.corpus.PINS)[kind])
        check(all(files[k[:-5]].encode()==v for k,v in bundle.items() if k.endswith(".lean")),
              "operand parent")
        data.update({k[:-5]:json.loads(v) for k,v in bundle.items() if k.endswith(".json")})
    _,joined = dims.pinned(operands/"sites",sites.REPORT)
    labels,table = [json.loads(joined[k+".json"]) for k in ("labels","sites")]
    order = {k:n for n,k in enumerate(data["calls"])}
    _,ed = dims.pinned(early,guarded.paths.REPORT)
    check(parent["model"]==abi.dec.MODEL and ed["PathRows.lean"]==files["PathRows"].encode(),
          "parent mismatch")
    events = json.loads(ed["events.json"])
    check(list(order)==list(events),"event order")
    guarded.verify_codes(files["PathRows"],events)
    rules = list(dict.fromkeys(data["rules"]))
    check(len(rules)==26 and all(f"def rule{i} : Rule := {s}\n" in files["HelperRows"]
                                 for i,s in enumerate(rules)),"rule mapping")
    records,remaining = [],[]
    for row in json.loads(raw["remaining.json"]):
        k,i,n,idx,needs = row
        if "reply" in needs:
            remaining.append(row)
            continue
        check("helper" in needs and labels[n][:2]==[k,i] and table[n][1]==idx and
              data["calls"][k][i]==idx,"site mismatch")
        codes = {int(a[1:]) for a in data["programs"][idx][1] if a[0]=="h"}
        check(codes and all(0<=c<len(rules) for c in codes),"missing helper")
        modes = {({0:"sve",25:"fp",12:"no15",13:"no15",16:"vmov",17:"vmov"}.get(c,"direct"))
                 for c in codes}
        check(len(modes)==1,"mixed guard")
        mode = "it" if "IT" in needs else modes.pop()
        start = order[k]
        gate,count,actions,_,_ = events[k]
        check(gate==table[n][0] and count==len(data["calls"][k]),"wrong call family")
        guard = ""
        if mode=="no15":
            guard = actions[0][2]
            check(guard in ("e1442","e766"),"wrong mode exclusion")
        records.append([k,i,n,idx,mode,table[n][0],start,guard])
    check(len(records)==330 and len(remaining)==339,"coverage")
    for name in ("InnerBuiltin","InnerBuiltinCells","InnerBuiltinPaths"):
        files[name] = (proof.HERE/(name+".lean")).read_text()
    files["InnerBuiltinRows"] = program(records)
    info = dict(model=abi.dec.MODEL,guarded=guarded.REPORT,sites=sites.REPORT,
                conditions=Counter(row[4] for row in records),remaining=len(remaining))
    return files,dict(covered=records,remaining=remaining),info



def main():
    cli = proof.parser(__doc__)
    for name in ("guarded","operands","paths"):
        cli.add_argument("--"+name,type=Path,required=True)
    a = cli.parse_args()
    tree = a.packet/"inputs/new/arm-v9.4-a"
    for name,digest in abi.source.pin.arm(tree,"new")[0]["inputs"]:
        read(tree/name,12<<20,digest)
    read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    dims.pinned(a.root/"execution-dimensions",dims.REPORT)
    files,tables,info = audit(a.operands,a.guarded,a.paths)
    proof.seal(a,REPORT,files,tables,info,"import InnerBuiltinRows\nopen NiuePay NiuePay.InnerBuiltin",FALSE)
    print("Verified helper availability at 330 additional sites, including 299 unconditional cases.")


if __name__=="__main__":
    main()

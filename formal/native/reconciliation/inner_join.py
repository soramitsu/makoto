#!/usr/bin/env python3
"""Link decoder selection to the ordered execution-site and operand proofs."""
from collections import Counter
import json
from pathlib import Path
import re
from types import SimpleNamespace

import execution_sites as sites
import inner_lengths as lens
import operand_proofs as proof
from open_operands import abi,check,dims

REPORT = "92ea1e99f4dc9ddd657024d4bc221f4b784040cad203dfd4c370177c188bb021"
FALSE = ["(11235 : Nat) < 11235",
         "contiguous 0 [] = true",
         "contiguous 0 [⟨\"d\",\"t\",.single ⟨1,by decide⟩ true⟩] = true",
         "contiguous 11234 [⟨\"d\",\"t\",.single ⟨11234,by decide⟩ true⟩] = false"]


def program(headers):
    lines = ["import InnerJoinIndex","namespace NiuePay.InnerJoin",
             "open OperandMachine","set_option autoImplicit false",
             "set_option maxHeartbeats 32000000","set_option maxRecDepth 65536",
             "noncomputable section"]
    pages = []
    for i in range(0,len(headers),64):
        name = "p"+str(i)
        pages.append(name)
        cells = []
        for key,target,offset,_,gated,code in headers[i:i+64]:
            check(all(re.fullmatch(r"\w+",v,re.ASCII) for v in (key,target)),"identifier")
            if code is None:
                family = f".single ⟨{offset},by decide⟩ {str(gated).lower()}"
            else:
                family = f".multiple (InnerLengths.proof{code} {offset} (by decide))"
            cells.append(f'  ⟨"{key}","{target}",{family}⟩')
        lines.append(f"def {name} : List Decoder := [\n"+",\n".join(cells)+"]")
    lines.append("def inventory : List Decoder := ["+",".join(pages)+"].flatten")
    lines.append("""theorem count : inventory.length = 3909 := by rfl
theorem volume : (labels inventory).length = 11235 := by rfl
theorem packed : contiguous 0 inventory = true := by decide +kernel
theorem sameGates : (labels inventory).map Label.gated = OrderedSites.rows.map Prod.fst := by rfl
theorem parentRows : inventory.filterMap child = InnerLengths.inventory := by rfl

theorem aligned (d : Decoder) (m : d ∈ inventory) : Aligned d :=
  gated_at inventory packed sameGates d m

theorem every (d : Decoder) (m : d ∈ inventory) (i : Fin d.count) (r : Registers)
    (valid : OperandSites.atCall (lookup d i) r) :
    (labels inventory)[d.offset+i.val]? = some (tag d i.val) ∧
      ∃ result, ∀ c, OperandSites.evaluate (lookup d i) r valid c = some result :=
  labeled inventory packed d m i r valid

theorem invoke (d : Decoder) (m : d ∈ inventory) (r : Registers) (l : Lengths)
    (i : Fin d.count) (hit : (select d r l false).2 = .call i.val)
    (valid : OperandSites.atCall (lookup d i) r) :
    (labels inventory)[d.offset+i.val]? = some (tag d i.val) ∧
    (select d r l true).2 = .call i.val ∧
      ∃ vs, vs.length = (lookup d i).program.2.length ∧
        ∀ c, OperandSites.evaluate (lookup d i) r valid c = some (.invoke vs) :=
  entered inventory packed sameGates d m r l i hit valid

#print axioms count
#print axioms volume
#print axioms packed
#print axioms sameGates
#print axioms parentRows
#print axioms aligned
#print axioms every
#print axioms invoke
end
end NiuePay.InnerJoin
""")
    return "\n".join(lines)


def bind(expected,labels,table,paths,arms,positions):
    headers = []
    seen = 0
    n = 0
    for k,want in sorted(expected.items()):
        offset = n
        count = len(want["calls"])
        target = want["target"]
        check(count>0 and n+count<=len(table),"bad decoder interval")
        gated = table[n][0]
        check(type(gated) is bool,"site flag")
        if count == 1:
            check(k not in paths,"single in multiple inventory")
            code = None
        else:
            check(k in paths,"missing selector")
            row = paths[k]
            check([row[x] for x in ("target","offset","count","gated","inventory_index")]
                  == [target,offset,count,gated,seen],"selector interval")
            seen += 1
            code = row["program"]
            check(type(code) is int and 0<=code<9,"selector program")
        headers.append([k,target,offset,count,gated,code])
        for i in range(count):
            check(labels[n]==[k,i,target] and table[n][0] is gated,"site label or gate")
            if count>1:
                j = n-(len(headers)-seen)
                guard = [g[:2] for g in row["guards"][i] if g[2]]
                check(positions[j]==[k,i] and arms[j]==[k,i,n,row["source_calls"][i],
                                                        row["c_calls"][i],guard],"arm mapping")
            n += 1
    check(len(headers)==3909 and seen==len(paths)==1769 and n==len(labels)==len(table)==11235
          and len(positions)==len(arms)==9095,"site count")
    return headers


def controls(expected,labels,table,paths,arms,positions):
    """Mutate the first multi-way interval and its relation to the singletons."""
    results = []
    key = labels[0][0]
    row = paths[key]
    for why,changes in (
        ("decoder",dict(labels=[["wrong",*labels[0][1:]]]+labels[1:])),
        ("ordinal",dict(labels=[labels[1],*labels[1:]])),
        ("target",dict(labels=[[*labels[0][:-1],"wrong"],*labels[1:]])),
        ("gate",dict(table=[[not table[0][0],table[0][1]],*table[1:]])),
        ("mixed_gate",dict(table=[table[0],[not table[1][0],table[1][1]],*table[2:]])),
        ("duplicate",dict(labels=[*labels,labels[-1]])),
        ("truncated",dict(table=table[:-1])),
        ("offset",dict(paths=paths|{key:dict(row,offset=1)})),
        ("program",dict(paths=paths|{key:dict(row,program=9)})),
        ("width",dict(paths=paths|{key:dict(row,count=1)})),
        ("position",dict(positions=[positions[1],*positions[1:]])),
        ("mapping",dict(arms=[[*arms[0][:4],arms[1][4],arms[0][5]],*arms[1:]])),
    ):
        data = dict(labels=labels,table=table,paths=paths,arms=arms,positions=positions)
        try:
            bind(expected,**(data|changes))
        except ValueError:
            results.append(why)
        else:
            raise ValueError("accepted mutation "+why)
    return results


def audit(packet,arm,root,operands,lengths):
    """Rebuild both input projections and require identical qualified payloads."""
    s,sd = dims.pinned(operands/"sites",sites.REPORT)
    l,ld = dims.pinned(lengths,lens.REPORT)
    check(s["model"]==l["model"]==abi.dec.MODEL and l["sites"]==sites.REPORT and
          s["signatures"]==l["signatures"]==abi.REPORT,"incompatible parents")
    _,sig = dims.pinned(arm/"compiler/execution-formals",abi.REPORT)
    raw = abi.documents(packet,arm/"compiler/fixed/arm-v9.4-a/c/armv9.c")
    check(raw.pop("report.json")==abi.source.pin.read(arm/"compiler/execution-formals/report.json",
                                                    1<<20,abi.REPORT) and raw==sig,"site projection")
    expected = json.loads(raw["sites.json"])
    sources = SimpleNamespace(arm=arm,**{k:operands/k for k in sites.PARENTS})
    parent,products,_ = sites.extract(sources)
    check({k+".lean":body.encode() for k,body in parent.items()} |
          {k+".json":proof.serialized(v) for k,v in products.items()} == sd,"operand projection")
    stats,extra,files = lens.audit(packet,arm,root,operands)
    recomputed = lens.result(stats,extra,files,l["logs"])
    check(recomputed.pop("report.json")==abi.source.pin.read(lengths/"report.json",1<<20,lens.REPORT)
          and recomputed==ld,"length projection")
    check(all(files[k]==parent[k] for k in files.keys()&parent.keys()),"unequal imported proofs")
    shapes = expected,products["labels"],products["sites"],extra["paths"],extra["arms"],extra["positions"]
    headers = bind(*shapes)
    files.update(parent)
    files["InnerJoin"] = (proof.HERE/"InnerJoin.lean").read_text()
    files["InnerJoinIndex"] = (proof.HERE/"InnerJoinIndex.lean").read_text()
    files["InnerJoinRows"] = program(headers)
    source = sum(len(a) for e in expected.values() for a,*_ in e["calls"])
    emitted = sum(len(b) for e in expected.values() for _,b,*_ in e["calls"])
    check(source==74418 and emitted==74449,"positions")
    info = dict(model=abi.dec.MODEL,parents=dict(sites=sites.REPORT,lengths=lens.REPORT),
                signatures=abi.REPORT,controls=controls(*shapes),calls=len(products["labels"]),
                decoders=len(headers),sites_by_size=Counter(h[3] for h in headers),
                gated_decoders=sum(h[4] for h in headers),gated_calls=sum(h[4]*h[3] for h in headers),
                source_slots=source,c_slots=emitted)
    return files,dict(headers=headers,labels=products["labels"],sites=products["sites"]),info


def main():
    cli = proof.parser(__doc__)
    for name in ("operands","lengths"):
        cli.add_argument("--"+name,type=Path,required=True)
    a = cli.parse_args()
    files,tables,info = audit(a.packet,a.arm,a.root,a.operands,a.lengths)
    proof.seal(a,REPORT,files,tables,info,"import InnerJoinRows\nopen NiuePay.InnerJoin",FALSE)
    print("Joined 3,909 decoders to 11,235 execution sites.")


if __name__=="__main__":
    main()

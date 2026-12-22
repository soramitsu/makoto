#!/usr/bin/env python3
"""Supply immediate, IT and SIMD operand guards from early path success."""
from collections import Counter
import json
from pathlib import Path
import re

from open_operands import abi,check,dims,read
import inner_paths as paths
import inner_plain as plain
import operand_proofs as proof

REPORT = "079db51db68fb6fcda094443e6b8d717f0263f4176ae9692374d2e54533860e5"
FALSE = ["matchScalar .imm5 Scalar.Corpus.shape22 = true",
         "matchScalar .it Scalar.Corpus.shape109 = true",
         "matchScalar .simd Scalar.Corpus.shape22 = true"]
FIRST = {"immh":"e2426","imm3H":"e1320","imm5":"e2290","simd":"e1792"}


def program(records):
    lines = ["import InnerGuarded","namespace NiuePay.InnerGuarded",
             "set_option autoImplicit false","set_option maxRecDepth 65536",
             "set_option maxHeartbeats 32000000","noncomputable section"]
    refs = []
    for index,(key,local,_,program,tag,gated,start) in enumerate(records):
        check(re.fullmatch(r"\w+",key,re.ASCII),"decoder name")
        name = "q"+str(index)
        refs.append(name)
        early = f"(InnerPaths.chunk{start//32*32}[{start%32}]'(by decide))"
        witness = {"it":"trivial","simd":"exact ⟨_,rfl⟩"}.get(tag,"exact ⟨_,_,rfl⟩")
        site = f"⟨{str(gated).lower()},⟨{program},by decide⟩⟩"
        lines.append(f'def {name} : Ticket := ⟨"{key}",{local},.{tag},{site},{early},'
                     f'by decide +kernel,by {witness}⟩')
    lines.append("def inventory : List Ticket := ["+",".join(refs)+"]")
    lines.append("""theorem count : inventory.length = 71 := by rfl
#print axioms count
end
end NiuePay.InnerGuarded
""")
    return "\n".join(lines)


def verify_codes(source,events):
    def action(op,*args):
        if op=="error":
            return ".raise (.error "+" ".join(map(json.dumps,args))+")"
        if op=="failed":
            return ".raise (.failed "+json.dumps(args[0])+")"
        if op=="compatible":
            return ".compatible "+args[0]
        if op=="helper":
            return ".helper "+json.dumps(args[0])+" "+str(args[1])
        check(op=="require","unknown event")
        return ".require "+args[0]+" "+json.dumps(args[1])
    cells = []
    for _,_,actions,checks,_ in events.values():
        early = ",".join("⟨"+q+","+action(*a)+"⟩" for _,_,q,a in actions)
        final = ",".join(f"⟨{i},{q},{json.dumps(where)}⟩" for i,q,where in checks)
        cells.append(f"⟨[{early}],[{final}]⟩")
    for i in range(0,len(cells),32):
        chunk = f"def chunk{i} : List Code := [\n"+",\n".join(cells[i:i+32])+"]"
        check(source.count(chunk)==1,"event row order")

def audit(joined,closed,early):
    j,jd = dims.pinned(joined,plain.join.REPORT)
    p,pd = dims.pinned(closed,plain.REPORT)
    _,ed = dims.pinned(early,paths.REPORT)
    check(j["model"]==p["model"]==abi.dec.MODEL and p["join"]==plain.join.REPORT,"parents")
    files = {}
    for bundle in [jd,pd,ed]:
        for name,body in bundle.items():
            if name.endswith(".lean"):
                check(files.setdefault(name[:-5],body.decode())==body.decode(),"conflicting module")
    labels,sites,headers = [json.loads(jd[k+".json"]) for k in ("labels","sites","headers")]
    events = json.loads(ed["events.json"])
    offsets = {row[0]:n for n,row in enumerate(headers)}
    check(list(events)==list(offsets),"path order")
    verify_codes(files["PathRows"],events)
    records,remaining = [],[]
    for row in json.loads(pd["remaining.json"]):
        k,i,n,idx,checks = row
        tag = checks[0]
        if len(checks)!=1 or tag in ("reply","helper"):
            remaining.append(row)
            continue
        if tag in ("SIMD","IT"):
            tag = tag.lower()
        pos = offsets[k]
        gate,count,actions,_,_ = events[k]
        check(labels[n][:2]==[k,i] and sites[n]==[gate,idx] and headers[pos][2:5]==[n-i,count,gate],
              "site index")
        if tag!="it":
            check(actions[0][2]==FIRST[tag] and actions[0][3][0]=="error","leading rejection")
        if tag=="simd":
            check(len(actions)==2 and actions[1][2:]==["e32",["helper","AdvSIMDExpandImm",1]],
                  "normal vector return")
        records.append([k,i,n,idx,tag,gate,pos])
    check(len(records)==71 and len(remaining)==669,"guard coverage")
    files["InnerGuarded"] = (proof.HERE/"InnerGuarded.lean").read_text()
    files["InnerGuardedRows"] = program(records)
    info = dict(model=abi.dec.MODEL,parents=dict(join=plain.join.REPORT,plain=plain.REPORT,
                paths=paths.REPORT),guards=Counter(row[4] for row in records),remaining=len(remaining))
    return files,dict(guards=records,remaining=remaining),info



def main():
    cli = proof.parser(__doc__)
    for name in ("join","plain","paths"):
        cli.add_argument("--"+name,type=Path,required=True)
    a = cli.parse_args()
    tree = a.packet/"inputs/new/arm-v9.4-a"
    for name,digest in abi.source.pin.arm(tree,"new")[0]["inputs"]:
        read(tree/name,12<<20,digest)
    read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    dims.pinned(a.root/"execution-dimensions",dims.REPORT)
    files,tables,info = audit(a.join,a.plain,a.paths)
    proof.seal(a,REPORT,files,tables,info,"import InnerGuardedRows\nopen NiuePay NiuePay.InnerGuarded",FALSE)
    print("Verified 71 additional guarded sites under their machine requirements.")


if __name__=="__main__":
    main()

#!/usr/bin/env python3
"""Prove the DUPQ and XAR operand domains on arbitrary reached calls."""
import argparse
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

import effect_extension as parent
from open_operands import base,check,dims,read
import operand_proofs as proof

REPORT = "1e74cfb077ef0d4261026391fe32a04f213221c4b70a801dd0f2deeef3582d92"
MODULES = ("RemainingSupport","RemainingComputed","RemainingSpecial",
           "RemainingAll","RemainingLegal","RemainingLengths")
IMPORTS = """import RemainingLengths
open NiuePay.RemainingSupport NiuePay.RemainingComputed NiuePay.RemainingLegal"""
FALSE = ["segKey 1048576 = 0","segKey 2097152 = 1","rotKey 4194304 = 0",
         "rotKey 2097152 = 1","rotKey 524288 = 0","angle (rep (rotWord 15)) = 2",
         "angle (rep (rotWord 127)) = 0",
         "uses turnFields (.field ⟨21,1,by decide,by decide⟩) = true"]


def locations(text):
    cols = []
    for line in text.splitlines():
        if not line.startswith("def chunk"):
            continue
        head,body = line.split(" := [")
        check(head.startswith(f"def chunk{len(cols)} : ") and body.endswith("]"),"chunk order")
        items = re.findall(r'none|some ⟨[^⟩]+⟩',body[:-1])
        check(",".join(items)==body[:-1],"malformed binding list")
        cols.extend(items)
    check(len(cols)==11235,"binding count")
    selected = []
    for target,first,program,count,key in (("DUPQ_Z_Zi__",1161,696,5,4),
                                           ("XAR_Z_ZZI__",8867,3999,20,20)):
        dec,exe = "zdecode_"+target,"zexecute_"+target
        for i in range(count):
            check(cols[first+i]==f'some ⟨"{dec}",{i},target{key},{program+i}⟩',"selector index")
            selected.append([first+i,dec,i,exe,program+i,5])
    return selected


def load(a):
    info,bundle = dims.pinned(a.extension,parent.REPORT)
    files = {k[:-5]:b.decode() for k,b in bundle.items() if k.endswith(".lean")}
    check(len(files)==98 and proof.validate(files,info["logs"])==725,"extension archive")
    rows = files["RemainingEffectRows"]
    selected = locations(rows)
    for old,new in (("target4,696","target4,697"),("target20,4018","target20,4017"),
                    ("chunk0 :","chunk1 :")):
        check(old in rows,"missing control")
        try:
            locations(rows.replace(old,new,1))
        except ValueError:
            continue
        raise ValueError("accepted changed location "+old)
    for name in MODULES:
        files[name] = (proof.HERE/(name+".lean")).read_text()
    return files,selected,info["logs"]


def finish(a,files,selected,logs):
    data = {k+".lean":s.encode() for k,s in files.items()}
    data["calls.json"] = proof.serialized(selected)
    info = dict(parent=parent.REPORT,targets=2,locations_checked=3,calls=len(selected),positions=sum(r[5] for r in selected),
                logs=logs,audited=proof.validate(files,logs),negative=FALSE,
                files={k:proof.digest(v) for k,v in data.items()})
    data["report.json"] = proof.serialized(info)
    identity = proof.digest(data["report.json"])
    print("DUPQ and XAR selectors",identity,len(files),"modules",info["audited"],"declarations")
    check(identity==REPORT,"selector report")
    if a.archive:
        check(set(p.name for p in a.archive.iterdir())==data.keys(),"archive inventory")
        for k,v in data.items():
            check(read(a.archive/k,16<<20)==v,"changed "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--extension",type=Path,required=True)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,5),default=2)
    dest = p.add_mutually_exclusive_group(required=True)
    dest.add_argument("--out",type=Path)
    dest.add_argument("--archive",type=Path)
    a = p.parse_args()
    check(bool(a.out)==bool(a.lean_bin),"use --lean-bin with --out")
    files,selected,_ = load(a)
    if a.archive:
        logs = json.loads(read(a.archive/"report.json",1<<20,REPORT))["logs"]
    else:
        with TemporaryDirectory() as tmp:
            root,lean = Path(tmp)/"proof",a.lean_bin.resolve()
            logs = base.dispatch_audit.replay(files,root,lean,a.jobs)
            proof.reject(root,lean,IMPORTS,FALSE)
    finish(a,files,selected,logs)


if __name__=="__main__":
    main()

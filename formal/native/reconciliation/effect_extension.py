#!/usr/bin/env python3
"""Discharge the extension decoder size guard on the ordered caller inventory."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import effect_remaining as parent
from open_operands import base,check,dims,read
import operand_proofs as proof

REPORT = "1d01eda6e298fabb2486379ce48af97a90f429374e91e628bf5a967f78ec5bc4"
IMPORTS = """import RemainingExtension
open NiuePay.RemainingExtension"""
FALSE = ['threshold "zdecode_UXTH_Z_P_Z__" = 1',
         'threshold "zdecode_SXTW_Z_P_Z__" = 2',
         'threshold "zdecode_SXTH_Z_P_Z__" = 3',
         'threshold "zdecode_UXTW_Z_P_Z__" = 4',
         'groups.length = 5']


def load(a):
    info,bundle = dims.pinned(a.remaining,parent.REPORT)
    files = {k[:-5]:b.decode() for k,b in bundle.items() if k.endswith(".lean")}
    check(len(files)==97 and proof.validate(files,info["logs"])==717,"remaining archive")
    names = {r["target"] for r in json.loads(bundle["rows.json"]) if r["source"]=="extend"}
    selected = [r for r in json.loads(bundle["calls.json"]) if r[3] in names]
    check(len(names)==4 and len(selected)==20 and all(r[6]==7 and r[7] for r in selected)
          and len({r[4] for r in selected})==20,"extension scope")
    files["RemainingExtension"] = (proof.HERE/"RemainingExtension.lean").read_text()
    return files,selected,info["logs"]


def finish(a,files,selected,logs):
    data = {k+".lean":s.encode() for k,s in files.items()}
    data["calls.json"] = proof.serialized(selected)
    info = dict(parent=parent.REPORT,targets=4,calls=len(selected),positions=sum(r[6] for r in selected),
                logs=logs,audited=proof.validate(files,logs),negative=FALSE,
                files={k:proof.digest(v) for k,v in data.items()})
    data["report.json"] = proof.serialized(info)
    identity = proof.digest(data["report.json"])
    print("Extension size",identity,len(files),"modules",info["audited"],"declarations")
    check(identity==REPORT,"extension report")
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
    p.add_argument("--remaining",type=Path,required=True)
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

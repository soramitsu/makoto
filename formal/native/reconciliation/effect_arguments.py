#!/usr/bin/env python3
"""Prove integer bounds at the selected narrowed argument positions."""
import argparse
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

import effect_selectors as parent
import effect_argument_rows as rows
from open_operands import base,check,dims,read
import operand_proofs as proof

REPORT = "21ab04472b6ef6ee07cdf73ee9e521d117ba7139b1d0075f29a4d9eff97c3f04"
FORMALS = "f44ffef0752532c36b7da62f66cce1683263017efc2f37196ff89aa771c73ae6"
MODULES = ("EffectArguments","ArgumentRows","EffectArgumentIndex","EffectArgumentBounds")
IMPORTS = """import EffectArgumentBounds
open NiuePay.EffectArguments"""
FALSE = ["lower .datasize = 0","upper .datasize = 2049",
         "upper .elements = 65536","lower .position = -1",
         "limited (.num (-1)) = true","limited (.num 65536) = true",
         "lower .regs = 1","upper .pairs = 65534"]


def programs(text):
    codes = {}
    for ref,kind,index in re.findall(
            r"^def (u\d+) : Formula := [.]([a-z]+) (?:a|Scalar.Corpus.shape|ExecutionWrites.t|ExecutionHelpers.rule)(\d+)",
            text,re.M):
        codes[ref] = kind[0]+index
    entries = re.findall(r"^  \(\[[^]]*\],\[([^\]]*)\]\)",text,re.M)
    check(len(entries)==4817,"unexpected operand program count")
    return [([], [codes.get(e,"other") for e in fields.split(",")]) for fields in entries]


def requests(raw,files):
    check(proof.digest(raw)==FORMALS,"different narrowing request list")
    req = json.loads(raw)
    check(len(req)==721 and len({tuple(q[:3]) for q in req})==721 and
          len({q[0] for q in req})==662 and len({q[1] for q in req})==216,"request inventory")
    ps = programs(files["OperandCorpus"])
    check(len({ps[p][1][i] for _,p,i,_ in req})==38,"formula count")
    return req,rows.make(ps,req,files["ScalarCorpus"])


def load(a):
    info,bundle = dims.pinned(a.selectors,parent.REPORT)
    files = {k[:-5]:b.decode() for k,b in bundle.items() if k.endswith(".lean")}
    check(len(files)==104 and proof.validate(files,info["logs"])==759,"selectors archive")
    raw = read(a.ranges/"formals.json",1<<20,FORMALS)
    selected,generated = requests(raw,files)
    for i in range(4):
        altered = json.loads(raw)
        altered[0][i] = altered[0][i]+1 if i<3 else "datasize"
        try:
            requests(proof.serialized(altered),files)
        except ValueError:
            continue
        raise ValueError("accepted changed argument request")
    for name in MODULES:
        files[name] = generated if name=="ArgumentRows" else (proof.HERE/(name+".lean")).read_text()
    return files,selected,info["logs"]


def finish(a,files,selected,logs):
    data = {k+".lean":s.encode() for k,s in files.items()}
    data["formals.json"] = read(a.ranges/"formals.json",1<<20,FORMALS)
    info = dict(parent=parent.REPORT,inputs=FORMALS,locations_checked=4,calls=662,programs=216,formulas=38,positions=len(selected),
                logs=logs,audited=proof.validate(files,logs),negative=FALSE,
                files={k:proof.digest(v) for k,v in data.items()})
    data["report.json"] = proof.serialized(info)
    identity = proof.digest(data["report.json"])
    print("Integer argument bounds",identity,len(files),"modules",info["audited"],"declarations")
    check(identity==REPORT,"argument report")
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
    p.add_argument("--selectors",type=Path,required=True)
    p.add_argument("--ranges",type=Path,required=True)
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

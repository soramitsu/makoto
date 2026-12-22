"""Replay the new operand proofs and authenticate their exact inputs."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from open_operands import check, read, base
from scalar_guards import digest

HERE = Path(__file__).resolve().parent


def parser(doc):
    p = argparse.ArgumentParser(description=doc)
    for name in ("packet","arm","root"):
        p.add_argument("--"+name,type=Path,required=True)
    dest = p.add_mutually_exclusive_group(required=True)
    dest.add_argument("--archive",type=Path)
    dest.add_argument("--out",type=Path)
    p.add_argument("--lean-bin",type=Path)
    return p


def serialized(value):
    return (json.dumps(value,sort_keys=True,separators=(",",":"))+"\n").encode()


def validate(files,logs):
    check(logs.keys() == files.keys(),"proof module inventory")
    claims = 0
    for name,raw in files.items():
        names = re.findall(r"^#print axioms (\w+)$",raw,re.M)
        ns = re.findall(r"^namespace ([\w.]+)$",raw,re.M)
        check(names and len(ns) == 1,"unaudited module "+name)
        for claim,line in zip(names,logs[name].splitlines(),strict=True):
            pre = re.escape("'"+ns[0]+"."+claim+"' ")
            m = re.fullmatch(pre+r"(?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",line)
            check(m and (not m[1] or set(m[1].split(", ")) <=
                  {"propext","Quot.sound","Classical.choice"}),"dependency "+line)
            claims += 1
    return claims


def reject(root,lean,imports,controls):
    source = imports.strip().splitlines()
    expected = set()
    for claim in controls:
        check("\n" not in claim,"multi-line control")
        source.append("example : "+claim+" := by decide")
        expected.add(len(source))
    (root/"False.lean").write_text("\n".join(source)+"\n")
    r = subprocess.run([lean/"lean","-j1","False.lean"],cwd=root,text=True,
                       env=dict(os.environ,LEAN_PATH=str(root),LEAN_NUM_THREADS="1"),
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    errors = re.findall(r"^False[.]lean:(\d+):\d+: error[^\n]*(?:\n(?!False[.]lean:).*)*",r.stdout,re.M)
    check(r.returncode and sorted(map(int,errors)) == sorted(expected) and
          r.stdout.count("\nis false\n") == len(expected),
          "unexpected negative replay\n"+r.stdout[:1500])


def seal(args,pin,files,tables,report,imports,controls,blobs=None):
    check(bool(args.lean_bin) == bool(args.out),"use --lean-bin with --out")
    if args.archive:
        logs = json.loads(read(args.archive/"report.json",1<<20,pin))["logs"]
    else:
        with TemporaryDirectory() as tmp:
            root,lean = Path(tmp).resolve()/"proof",args.lean_bin.resolve()
            logs = base.dispatch_audit.replay(files,root,lean,1)
            reject(root,lean,imports,controls)
    data = {k+".json":serialized(v) for k,v in tables.items()}
    data.update({name+".lean":s.encode() for name,s in files.items()})
    if blobs:
        check(not data.keys() & blobs.keys(),"duplicate filename")
        data.update(blobs)
    report.update(logs=logs,audited=validate(files,logs),negative=controls,
                  files={k:digest(v) for k,v in data.items()})
    data["report.json"] = serialized(report)
    identity = digest(data["report.json"])
    print("Report",identity,report["audited"],"declarations",flush=True)
    check(identity == pin,"different proof report")
    if args.archive:
        check(set(p.name for p in args.archive.iterdir()) == data.keys(),"archive inventory")
        for k,v in data.items():
            check(read(args.archive/k,16<<20) == v,"changed "+k)
    else:
        args.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (args.out/k).write_bytes(v)

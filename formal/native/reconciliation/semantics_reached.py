"""Replay a joint dependency closure and challenge the reached-call proof."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import semantics_abi as abi
from operand_proofs import check, read, digest, HERE, serialized, validate

REPORT = "d5274ced48c5b8d48ee993d53de96ea3eedca73849db95003d6858895c828716"
NAME = "SemanticsReached"
# Check the affected proof, not merely an arbitrary downstream failure.
MUTATIONS = (
    ("preservedBytes", "Allowed (occupied d) w) ∧ safe", "Allowed [] w) ∧ safe"),
    ("resumed", ".inl ops,true => ops", ".inl ops,false => ops"),
    ("recover", "kinds[le32 d.exception h]?", "kinds[le32 (d.exception+1) h]?"),
    ("permitted", "machine d (d.init t) = t", "machine d (d.init t) = machine d (d.init t)"),
    ("paired", "a.regs ok true = some (.invoke args)", "a.regs ok true = some (.invoke [])"),
)


def module():
    return read(HERE/(NAME+".lean"),1<<20).decode()


def reject(work,lean):
    original = module()
    for theorem,left,right in MUTATIONS:
        check(original.count(left)==1,"missing control for "+theorem)
        text = original.replace(left,right)
        pos = text.index("theorem "+theorem+" ")
        start = text.count("\n",0,pos)+1
        stop = text.count("\n",0,text.index("\n\n",pos))+1
        (work/"Changed.lean").write_text(text)
        failed = subprocess.run([lean/"lean","-j1","-s131072","Changed.lean"],cwd=work,
            env=dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1"),
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        errors = re.findall(r"^Changed[.]lean:(\d+):\d+: error",failed.stdout,re.M)
        check(failed.returncode==1 and errors and start<=int(errors[0])<=stop,
              "wrong proof failure "+theorem+"\n"+failed.stdout[:1300])
        print("Rejected altered premise or behavior in",theorem,flush=True)


def compare(root,packet,arm,prior,logs):
    abi.check_logs(root,{k:v for k,v in logs.items() if k!=NAME})
    modules,expected,generated,_ = abi.link.decode.inputs(packet,arm,prior)
    parents,previous,pins,_ = abi.link.parents(root,prior)
    check(pins=={k:digest(v.encode()) for k,v in modules.items()} and
          all(parents.get(k)==v for k,v in generated.items()),"mismatched kernel inputs")
    expected.update(previous)
    for name,h in (("link",abi.link.REPORT),("pending",abi.pending.REPORT),("abi",abi.REPORT)):
        logged = json.loads(read(root/name/"report.json",2<<20,h))["logs"]
        check(expected.keys().isdisjoint(logged),"overlapping proof reports")
        expected.update(logged)
    check(len(logs)==293 and logs==expected|{NAME:logs[NAME]},"cold replay differs from components")
    audited = validate({NAME:module()},{NAME:logs[NAME]})
    check(audited==12,"unexpected number of new proof checks")
    return serialized(dict(modules=len(logs),logs=logs,mutations=MUTATIONS,
                           source=digest(module().encode()),audited=audited,abi=abi.REPORT))


def verify(folder,root,packet,arm,prior):
    raw = read(folder/"report.json",4<<20,REPORT)
    logs = json.loads(raw)["logs"]
    check(compare(root,packet,arm,prior,logs)==raw,"changed joint proof report")
    print("Matched 293 cold replay records, including 12 reached-call claims.",flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("semantics","integrated","packet","arm"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=3)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = p.parse_args()
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    inputs = a.semantics,a.packet,a.arm,a.integrated
    if a.archive:
        verify(a.archive,*inputs)
        return
    lean = a.lean_bin.resolve()
    (parents,_,_,_),added,_,_ = abi.link.inputs(a.semantics,a.integrated)
    old,_,_,_ = abi.link.decode.inputs(a.packet,a.arm,a.integrated)
    modules = old|parents|added|{n:read(HERE/(n+".lean"),1<<20).decode()
                               for n in ("SemanticsPending","SemanticsABI",NAME)}
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()/"proof"
        logs = abi.link.audit.replay(modules,work,lean,a.jobs)
        raw = compare(*inputs,logs)
        check(digest(raw)==REPORT,"changed proof transcript")
        abi.proof.reject(work,lean,abi.IMPORTS,abi.FALSE)
        reject(work,lean)
    a.out.mkdir(parents=True,exist_ok=False)
    (a.out/"report.json").write_bytes(raw)
    print("Checked all 293 modules and rejected seven false claims and five changed proofs.")


if __name__=="__main__":
    main()

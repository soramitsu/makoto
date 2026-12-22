"""Recheck the repaired C wrapper trees and all decoders in a single Lean environment."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import dispatch_audit as audit
import top_variant_archive as variant
import dispatch_pending as pending

check, read, digest = audit.check, audit.pin.read, audit.digest
HERE = Path(__file__).resolve().parent
NEW = ("TopRelation","DispatchRelation","TopComposition","DispatchPending")
EXTRA = NEW + ("PendingCases",)
LIVE = ("RuntimeWidth","RuntimeClasses","RuntimeEmission","TopVariant")
PIN = "e89e25ba6c81f84e4509a2e2fe9e7295ee0e148b0b9c93cc21f882edb8a9b74a"


def modules(dispatch, wrappers, fixed, stopped):
    stock=json.loads(read(dispatch/"report.json",2<<20,audit.REPORT))
    proof=json.loads(read(wrappers/"report.json",2<<20,variant.REPORT))
    measured=json.loads(fixed.read_bytes())
    check(proof["model"]==measured["model"]==variant.v.FIXED,"different repaired models")
    check(measured["dispatch"]==stock["dispatch"] and len(measured["modules"])==67,
          "different dispatch comparison")
    files={k:read(dispatch/(k+".lean"),8<<20,sha).decode() for k,sha in stock["modules"].items()}
    for name,pin in measured["modules"].items():
        check(digest(files[name].encode())==pin,"different emission "+name)
    common = [*variant.v.MODULES,"TopDepth"]
    for name in common+list(LIVE):
        key=name+".lean"
        raw=read(wrappers/key,4<<20,proof["files"][key]).decode()
        check(files.setdefault(name,raw)==raw,"different wrapper source "+name)
    for name in NEW:
        files[name]=(HERE/(name+".lean")).read_text()
    observations=json.loads(read(stopped/"report.json",1<<20,pending.PIN))
    check(observations["escaped"]["model"]==proof["model"],"different fault model")
    files["PendingCases"]=read(stopped/"PendingCases.lean",1<<20,observations["proof"]).decode()
    check(len(files)==87,"wrong closure")
    identity=dict(pending=pending.PIN,wrapper=variant.REPORT,dispatch=audit.REPORT,model=proof["model"],
                  selection=digest(fixed.read_bytes()),modules={k:digest(v.encode()) for k,v in files.items()})
    return files,identity


def validate(files,identity,results):
    base={k:v for k,v in files.items() if k not in EXTRA+LIVE}
    count=audit.verified(base,{k:results[k] for k in base})
    check(count==82 and results.keys()==files.keys(),"wrong base results")
    claims={}
    for module in EXTRA:
        expected=re.findall(r"^#print axioms ([\w.]+)$",files[module],re.M)
        lines=results[module].strip().splitlines()
        check(len(lines)==len(expected),"missing dependency audit "+module)
        for name,line in zip(expected,lines,strict=True):
            namespace="Pending" if module=="PendingCases" else "Relation"
            prefix="'NiuePay.TopControl."+namespace+"."+name+"' "
            check(line.startswith(prefix),"wrong conclusion "+name)
            ax=line[len(prefix):]
            if ax=="does not depend on any axioms":
                deps=[]
            else:
                m=re.fullmatch(r"depends on axioms: \[([^]]+)\]",ax)
                check(m and set(m[1].split(", "))<={"propext","Quot.sound","Classical.choice"},
                      "unexpected assumption "+name)
                deps=m[1].split(", ")
            check(name not in claims,"duplicate conclusion")
            claims[name]=deps
    check(len(claims)==42,"unexpected result count")
    return dict(inputs=identity,base=count,claims=claims,outputs=results)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("dispatch","wrappers","selection","pending"):
        p.add_argument("--"+key,type=Path,required=True)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--jobs",type=int,choices=(1,2,3,4),default=2)
    args=p.parse_args()
    files,identity=modules(args.dispatch,args.wrappers,args.selection,args.pending)
    if args.archive:
        raw=read(args.archive/"report.json",2<<20,PIN)
        record=json.loads(raw)
        check(validate(files,identity,record["outputs"])==record,"changed linked proof inputs")
        print("Matched 87 sources and 42 additional conclusions. No Lean execution.")
        return
    check(args.lean_bin,"supply --lean-bin")
    with TemporaryDirectory(prefix="dispatch-linked-") as scratch:
        logs=audit.replay(files,Path(scratch).resolve()/"proof",args.lean_bin.resolve(),args.jobs)
    raw=(json.dumps(validate(files,identity,logs),indent=2,sort_keys=True)+"\n").encode()
    args.out.mkdir()
    (args.out/"report.json").write_bytes(raw)
    print("Cold replay passed.",digest(raw))


if __name__=="__main__":
    main()

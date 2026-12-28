#!/usr/bin/env python3
"""Check the integration between full dispatch and the projected retail trajectory."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import branch_replay
import dispatch_audit as audit
import dispatch_proof
import trajectory

pin, check, digest = audit.pin, audit.check, audit.digest
BINDINGS = "b416c483c5bf68ddc92130f0b8b872c1e3910c4ab6e10fb72a5a740f481e4096"
RESULTS = ("inventory","link","requests","effects","trajectory","everyStep","retail")


def integration(base, files, packet):
    check(base["SailFields"] == files["SailFields"], "changed field semantics")
    support = trajectory.closure(files,"DispatchProgram")
    check(base.keys() & support.keys() == {"SailFields"}, "unexpected duplicate module")
    raw = pin.read(packet/"arm64/replay/observations.json", 2 << 20, BINDINGS)
    bindings = json.loads(raw)["bindings"]["decoder"]
    tables,_,_ = audit.dispatch_source.read(packet/"inputs/new/arm-v9.4-a")
    interface = dispatch_proof.handlers(tables,base["BodyFunctions"],bindings)
    extra = {"DispatchHandlers":interface,
             "DispatchRetail":pin.read(audit.HERE/"DispatchRetail.lean",1 << 20).decode()}
    # Confirm that a tag mismatch in either layer breaks the static bridge.
    for side in ("source","generated"):
        token = "=> "+side+"6 xs"
        altered = base["BodyFunctions"].replace(token, "=> "+side+"7 xs")
        try:
            dispatch_proof.handlers(tables,altered,bindings)
        except ValueError:
            continue
        raise ValueError("accepted mismatched "+side+" body tag")
    try:
        dispatch_proof.handlers(tables,base["BodyFunctions"],{**bindings,"6":bindings["7"]})
    except ValueError:
        pass
    else:
        raise ValueError("accepted changed decoder symbol")
    return support,extra


def inputs(bundle,packet,dispatch):
    prior = trajectory.closure(branch_replay.inputs(bundle)[1],"BodyTrajectory")
    report = json.loads(pin.read(dispatch/"report.json", 1 << 20, audit.REPORT))
    files = {k:pin.read(dispatch/(k+".lean"),2 << 20,h).decode() for k,h in report["modules"].items()}
    return prior,*integration(prior,files,packet)


def warm(base,support,extra,lean,work,objects):
    for deps,folder in zip((base,support),objects,strict=True):
        for name,text in deps.items():
            check((folder/(name+".lean")).read_text() == text, "changed dependency "+name)
            obj = (folder/(name+".olean")).resolve(strict=True)
            if not (work/obj.name).exists():
                (work/obj.name).symlink_to(obj)
    env = dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1")
    reports = {}
    for name,source in extra.items():
        (work/(name+".lean")).write_text(source)
        log = ""
        for command in ([lean/"lean","-j1","-s131072","-DwarningAsError=true",
                         "-o",name+".olean",name+".lean"],[lean/"leanchecker",name]):
            log += subprocess.check_output(command,cwd=work,env=env,text=True,stderr=subprocess.STDOUT)
        reports[name] = log
    return reports


def record(base,support,extra,logs,trusted):
    deps = base | support
    check(trusted in (0,len(deps)) and type(trusted) is int, "unknown object count")
    expected = "".join(f"'NiuePay.FullRetail.{name}' depends on axioms: "+
                       ("[propext]" if name == "inventory" else "[propext, Classical.choice, Quot.sound]")+
                       "\n" for name in RESULTS)
    check(logs == {"DispatchHandlers":"","DispatchRetail":expected},"retail proof assumptions")
    return dict(sources={name:digest(code.encode()) for name,code in (deps|extra).items()},
                trusted=trusted, reports=logs, handlers=62, sites=971, steps=20_069_979, bindings=BINDINGS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("bundle","packet","dispatch"):
        parser.add_argument("--"+name,required=True,type=Path)
    parser.add_argument("--lean-bin",type=Path)
    parser.add_argument("--trusted",type=Path,nargs=2,metavar=("PRIOR","DISPATCH"))
    parser.add_argument("--jobs",type=int,default=2)
    dest = parser.add_mutually_exclusive_group(required=True)
    dest.add_argument("--archive",type=Path)
    dest.add_argument("--out",type=Path)
    args = parser.parse_args()
    base,support,extra = inputs(args.bundle,args.packet,args.dispatch)
    deps = base | support
    if args.out:
        lean = args.lean_bin.resolve(strict=True)
        check(subprocess.check_output([lean/"lean","--version"],text=True).startswith(
            "Lean (version 4.30.0,"), "requires Lean 4.30.0")
        with TemporaryDirectory(prefix="retail-decode-") as tmp:
            work = Path(tmp).resolve()
            if args.trusted:
                logs = warm(base,support,extra,lean,work,args.trusted)
            else:
                all_logs = trajectory.replay(deps|extra,work/"lean",lean,args.jobs,stack=262144,progress=None)
                logs = {k:all_logs[k] for k in extra}
        report = record(base,support,extra,logs,len(deps) if args.trusted else 0)
        args.out.mkdir()
        for key,src in extra.items():
            (args.out/(key+".lean")).write_text(src)
        (args.out/"report.json").write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
        print("Replayed Lean and leanchecker.")
    else:
        old = json.loads(pin.read(args.archive/"report.json",1 << 20))
        for k,s in extra.items():
            check(pin.read(args.archive/(k+".lean"),1 << 20).decode() == s, "altered "+k)
        report = record(base,support,extra,old["reports"],old["trusted"])
        check(old == report, "changed integration data")
        print("Recomputed sources and checked earlier conclusions. No kernel run.")
    print(len(report["sources"]),"modules,",report["trusted"],"trusted parent objects,",
          report["sites"],"sites,",report["steps"],"retired instructions.")


if __name__ == "__main__":
    main()

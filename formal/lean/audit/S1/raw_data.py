"""Reproduce the checked data execution and the projected drop differential."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess

import raw_semantics as control

rust, machine, check, digest = control.rust, control.machine, control.check, control.digest
HERE, ROOT = rust.HERE, rust.ROOT
MODULES = ["Data" + name for name in "Tree Store Ops Balance Conserve Run Suffix Bridge".split()]
TARGETS = ["Makoto.S1.Raw.Data." + name for name in """
livePhysical reading visible updated hole intact loaded dropped indexed move truth
setCount patchCount atPlace assignCount dropCount movedCount constantClean operandCount operandsCount
bindOk mustOk pureOk reqOk numFree binaryFree computed branchCount actionCount effectCount conservesInventory
composed admitted last cons checkedStep correct assigned fetching simulation noOwners initialInventory initialDistinct sound""".split()]
AUDIT = machine.scalar.verified.theorem_audit(MODULES,TARGETS,["DataBridge"])
VM = "DataVM.lean"
PIN = "469c7e720397991bc8aee8b087f27f03b49f8791a1b0318c881bd6978ddd4513"


def inputs():
    return dict(lean=machine.digests(sources()),audit=digest(AUDIT.encode()),
                exercise=digest((HERE/VM).read_bytes()),harness=digest((HERE/"raw_data.rs").read_bytes()),
                parent=control.PIN,production=control.inputs())


def sources():
    return {name:(HERE/(name+".lean")).read_text() for name in MODULES}


def parent(folder):
    raw = (folder/"report.json").read_bytes()
    check(digest(raw) == control.PIN,"different control report")
    obs = folder/"observed"
    captures = rust.artifacts((obs/"rust.txt").read_text(),obs)
    check(captures == files(obs),"different control observations")
    report = json.loads(raw)
    control.validate(report,control.inputs(folder/"exec.rs"),control.coverage(captures))
    return report,captures


def files(folder):
    return {p.name:p.read_bytes() for p in folder.iterdir()}


def generate(work, key, source):
    tree = work/(key+"-source")
    rust.prepare(tree)
    if key == "control":
        captures = work/"observed"
        return rust.artifacts(rust.observe(tree,captures),captures)
    shutil.copyfile(source,tree/rust.EXEC)
    shutil.copyfile(HERE/"raw_data.rs",tree/"crates/makoto-interp/examples/raw_data.rs")
    output = work/key
    output.mkdir()
    env = dict(os.environ,CARGO_TARGET_DIR=str(tree/"target"))
    subprocess.run(["cargo","run","-q","--locked","--offline","-p","makoto-interp",
                    "--example","raw_data","--",str(output)],cwd=tree,env=env,check=True)
    return files(output)


def observations(work,previous):
    with ThreadPoolExecutor(max_workers=2) as pool:
        old = pool.submit(generate,work,"previous",previous)
        new = pool.submit(generate,work,"actual",ROOT/rust.EXEC)
        raw = pool.submit(generate,work,"control",None)
        return old.result(),new.result(),raw.result()


def measure(old, new):
    expected = {"fields","whole","countdown","stale","missing","overwrite","double","unproven"}
    check(old.keys() == new.keys() == {name+ext for name in expected for ext in (".json",".runs")},
          "missing or extra cases")
    kinds, lines, stale, ticks = Counter(), [], 0, 0
    for name in sorted(expected):
        key, core = name+".runs", name+".json"
        check(old[core] == new[core] == rust.canonical(json.loads(new[core])),"changed Core")
        fid, prior = json.loads(old[key])
        index, current = json.loads(new[key])
        check(fid == index and current,"changed function")
        positive, faults, bad = 0, 0, 0
        for (inputs,kind,result,steps,issues),before in zip(current,prior,strict=True):
            check(before[:4] == [inputs,kind,result,steps] and not issues,"changed execution")
            if name == "fields" and kind == "byte":
                check(before[4] == ["local #3 still holds heap storage at `Return` (missing `Drop`)"],
                      "missing baseline diagnostic")
                stale += 1
            else:
                check(not before[4],"unexpected prior diagnostic")
            kinds[kind] += 1
            ticks += steps
            if kind == "byte":
                positive += 1
            elif kind == "invalid":
                bad += 1
            else:
                check(kind in ("bounds","overflow"),"unknown result")
                faults += 1
        owners = positive*3 if name in ("fields","whole") else 0
        controls = 2*(positive+faults) + (4 if positive else 0) + owners//3
        earlier = {"unproven":5,"missing":4}.get(name,0)
        lines.append(f"{name} {positive} returns {faults} faults {bad} invalid inputs "
                     f"{earlier} earlier faults {owners} owners {controls} controls")
    check(dict(kinds) == dict(byte=27,overflow=12,bounds=5,invalid=68) and stale == 8,
          "wrong case mix")
    return dict(kinds=kinds,fixed=stale,ticks=ticks,ordered=lines,
                previous={k:digest(v) for k,v in old.items()},
                actual={k:digest(v) for k,v in new.items()})


def validate(data,info,prior,stats):
    check(data["inputs"] == info and data["coverage"] == stats,"different sources or observations")
    check(set(data["proof"]) == set(MODULES),"missing leanchecker output")
    check(data["control"] == prior["controls"],"different control behavior")
    check(data["results"] == stats["ordered"],"different execution results")
    check(len(data["audit"]) == 1 and data["audit"][0].startswith("Audited "),"assumption audit")
    print("Matched 27 returns, 17 faults,",stats["ticks"],"ticks, 68 invalid inputs,"
          " 116 controls and eight corrected conformance reports.")


def rerun(work,checked,jobs,base,prior,captures,info):
    work.mkdir()
    lean = work/"lean"
    lean.mkdir()
    with ThreadPoolExecutor(max_workers=1) as pool:
        collecting = pool.submit(observations,work,base/"exec.rs")
        if checked:
            machine.load_dependencies(lean,[checked],control.sources())
        else:
            check(machine.replay(lean,control.sources(),jobs) == prior["proof"],
                  "different parent proof")
        proof = machine.replay(lean,sources(),jobs)
        audit = machine.execute(lean,["--stdin"],AUDIT)
        print(*audit,flush=True)
        old,new,raw = collecting.result()
    check(raw == captures,"changed raw control positions")
    for key,content in raw.items():
        (work/"observed"/key).write_bytes(content)
    for filename in (VM,control.VM):
        (lean/filename).write_bytes((HERE/filename).read_bytes())
    checked_raw = machine.execute(lean,["--run",control.VM,str(work/"observed")])
    results = machine.execute(lean,["--run",VM,str(work/"actual")])
    print(*results,sep="\n",flush=True)
    stats = measure(old,new)
    data = dict(inputs=info,proof=proof,audit=audit,coverage=stats,results=results,control=checked_raw)
    validate(data,info,prior,stats)
    check(inputs() == info,"inputs changed during replay")
    raw = machine.scalar.canonical(data)
    (work/"report.json").write_bytes(raw)
    print(digest(raw),flush=True)
    check(digest(raw) == PIN,"different data execution report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--work",type=Path)
    mode.add_argument("--archive",type=Path)
    parser.add_argument("--parent",type=Path,help="pinned pre-repair control packet")
    parser.add_argument("--jobs",type=int,default=1,choices=(1,2))
    parser.add_argument("--checked",type=Path,help="reuse local parent Lean modules")
    args = parser.parse_args()
    folder = (args.archive or args.work).resolve()
    base = (args.parent or folder.with_name("core")).resolve()
    prior,captures = parent(base)
    info = inputs()
    if args.archive:
        raw = (folder/"report.json").read_bytes()
        check(digest(raw) == PIN,"wrong report digest")
        validate(json.loads(raw),info,prior,measure(files(folder/"previous"),files(folder/"actual")))
        print("No Rust or Lean execution.")
        return
    rerun(folder,args.checked,args.jobs,base,prior,captures,info)


if __name__ == "__main__":
    main()

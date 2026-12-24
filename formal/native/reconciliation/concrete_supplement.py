"""Run the same independent terminal check for the 483 prior family targets."""
import argparse
from collections import Counter
import csv
import io
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import concrete_arguments as types
import concrete_replay as audit
from concrete_replay import abi, check, read, trace, initial, memory, cases, policy, digest, serialized

PIN = "51ad63a35145c56f4ffa1b0dfc6ae71a5a62d012a94355035d894b5c182b9fb3"


def generate(a):
    model,runtime,_,_ = policy.inputs(a.packet,a.arm)
    rows = list(csv.DictReader(io.StringIO(read(a.joint/"targets.csv",2<<20,audit.PRIOR).decode())))
    keys = sorted(r["generated_c_function"] for r in rows if r["family_packet"]!="projection only")
    sigs = json.loads(read(a.arm/"compiler/execution-formals/signatures.json",32<<20,audit.FORMALS))
    programs = json.loads(read(a.effects/"values/targets.json",64<<20,audit.PROGRAMS))
    count = {r["generated_c_function"] for r in rows if r["family_packet"]=="count"}
    check(len(keys)==len(set(keys))==483 and len(count)==64 and set(keys)-programs.keys()==count,
          "wrong complement")
    # NZCV is in the unconditional bank dump. The earlier count family
    # has no additional effect-program register projection.
    prog = {k:programs.get(k,[]) for k in keys}
    schema = trace.Schema(model[:model.index(b"unit zexecute_")].decode(),policy.source(a.packet)[1])
    schema.show("struct zFPSR_Type","zFPSR")
    index = abi.census.index(model)
    bodies = {k:model[index[k]].decode() for k in keys}
    driver = trace.direct(schema,prog,sigs,bodies,model[:model.index(b"unit zexecute_")].decode())
    primary = [cases.make(i,sigs[k],prog[k]) for i,k in enumerate(keys)]
    inputs = b"".join(cases.encode(case) for case in primary+[[i,m|4,*rest] for i,m,*rest in primary])
    report = json.loads(read(a.replay/"report.json",1<<20,audit.REPORT))
    seeds = read(a.replay/"seeds.txt",1<<20,report["files"]["seeds.txt"])
    return keys,model,runtime,driver,inputs,seeds


def typed(a,direct):
    code,counts = types.calls(a.packet,a.arm,direct,483)
    first = b"execute_ABS_Z_P_Z__(128,"
    check(code.count(first)==1,"wrong first signature")
    variants = {"calls.sail":code,"vector-length.sail":code.replace(first,b"execute_ABS_Z_P_Z__(192,")}
    if a.out:
        counts["rejected"] = types.run(a.packet,a.switch,a.z3,variants)
    else:
        counts["rejected"] = json.loads(read(a.archive/"report.json",1<<20,PIN))["abi"]["rejected"]
    return code,counts


def native(work,a,model,runtime,driver,inputs):
    obj = policy.verify_folder(a.build,model,runtime)
    exe = policy.build.link(work,a.gmp,driver,obj,runtime,policy=True)
    run = subprocess.run([exe,"bank.log"],input=inputs,cwd=work,capture_output=True,timeout=600,check=True)
    check(not run.stdout and not run.stderr,"native diagnostics")
    direct = read(work/"bank.log",32<<20)
    c = memory.capture(work,a,model,runtime,driver,inputs,direct,483)
    return direct,c


def assemble(a,keys,driver,inputs,seeds,direct,c,verdicts,traffic):
    calls,abi_stats = typed(a,direct)
    totals,outcomes = Counter(),Counter()
    check(c==traffic,"different supplemental memory effects")
    lines = direct.decode().splitlines()
    check(len(lines)==1932,"direct corpus")
    log = []
    for i,(key,row) in enumerate(zip(keys*2,verdicts.decode().splitlines(),strict=True)):
        left,right = lines[2*i:2*i+2]
        pre = f"{i%483} 0 {trace.name(key)} "
        check(left.startswith(pre) and right==left.replace(" 0 execute_"," 1 execute_",1) and
              left.endswith(" status 0"),"supplemental identity")
        tag = audit.OUTCOMES[left.split(" end ")[1].split()[0]]
        n,steps,inner,reads,writes,result = row.split()
        check(int(n)==i and int(steps)>0 and tag==result,"Sail execution "+key)
        outcomes[tag] += 1
        nums = list(map(int,[steps,inner,reads,writes]))
        totals.update(dict(zip(("steps","calls","reads","writes"),nums,strict=True)))
        log.append([key,i//483,*nums,result])
    data = {"cases.bin":inputs,"direct.log":direct,"calls.sail":calls,"c-memory.txt":c,
            "sail-memory.txt":traffic,"independent.txt":verdicts,"inventory.json":serialized(log)}
    report = dict(driver=digest(driver),seeds=digest(seeds),model=policy.MODEL,object=policy.OBJECT,
                  abi=abi_stats,targets=len(keys),counts=dict(totals),outcomes=dict(outcomes),
                  bank=digest(initial.requests(direct,inputs)),plugin=digest(audit.plugin()),
                  memory=memory.validate(c,483),files={k:digest(v) for k,v in data.items()})
    data["report.json"] = serialized(report)
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("packet","arm","joint","effects","replay","build","gmp","switch","z3","memo"):
        p.add_argument("--"+k,type=Path,required=k in ("packet","arm","joint","effects","replay"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    a = p.parse_args()
    keys,model,runtime,driver,inputs,seeds = generate(a)
    if a.out:
        check(all((a.build,a.gmp,a.switch,a.z3)),"supply --build --gmp --switch --z3")
        with TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()
            direct,c = native(work,a,model,runtime,driver,inputs)
            bank = initial.requests(direct,inputs)
            empty,v,r = audit.sail_run(a.packet,work,a.switch,a.z3,a.memo,b"",b"",seeds,bank)
            check(not empty,"unexpected helper replay")
    else:
        m = json.loads(read(a.archive/"report.json",1<<20,PIN))
        direct,c,v,r = (read(a.archive/k,32<<20,m["files"][k])
                        for k in ("direct.log","c-memory.txt","independent.txt","sail-memory.txt"))
    data = assemble(a,keys,driver,inputs,seeds,direct,c,v,r)
    measured = digest(data["report.json"])
    print("483 additional targets, 966 independent executions",measured,flush=True)
    check(measured==PIN,"supplemental execution drift")
    if a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,value in data.items():
            (a.out/k).write_bytes(value)
    else:
        check(set(p.name for p in a.archive.iterdir())==data.keys(),"inventory")
        for k,value in data.items():
            check(read(a.archive/k,32<<20)==value,"changed "+k)


if __name__=="__main__":
    main()


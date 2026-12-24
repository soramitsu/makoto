"""Authenticate the concrete execution packet and replay its portable checks."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import concrete_replay as traces
import integrated_archive as joint

HERE = Path(__file__).resolve().parent
dispatch,read,check = joint.dispatch,joint.read,joint.check
PARENT = "ae5882d3f090ba3301fc90e34799ea8f47171790c77c808ae1386f337626c29b"


def sources(root,prior):
    old = json.loads(read(prior/"sources.json",1<<20))
    new = json.loads(read(root/"sources.json",1<<20))
    check(new["base_commit"]==old["base_commit"],"different source revision")
    previous,current = old["source_files"],new["source_files"]
    task = "docs/native-proof-tasks.md"
    read(root/"integrated-task-list.md",2<<20,previous[task])
    check(previous.keys()<=current.keys() and
          all(current[k]==v for k,v in previous.items() if k!=task),"changed parent source")
    print("Matched",len(previous),"earlier sources with",len(current)-len(previous),
          "additional files and the revised task list.",flush=True)


def inventory(root,prior):
    rows = list(csv.reader(StringIO(read(prior/"targets.csv",2<<20,traces.PRIOR).decode())))
    scalar = set(json.loads(read(root/"scalar/targets.json",4<<20)))
    vector = set(json.loads(read(root/"vector/targets.json",1<<20)))
    check(len(scalar)==127 and len(vector)==174 and scalar.isdisjoint(vector),"family overlap")
    records = json.loads(read(root/"replay/inventory.json",2<<20))
    cases = {(r[0],r[1]):r[2:] for r in records}
    expected = {r[3] for r in rows[1:] if r[0]=="projection only"}
    check(len(records)==len(cases)==4180 and cases.keys()=={(k,m) for k in expected for m in (0,1)}
          and (scalar|vector)<=expected,"concrete inventory")
    all_logs = []
    for name in ("replay","supplement"):
        data = read(root/name/"independent.txt",1<<20).decode().splitlines()
        symbols = sorted(r[3] for r in rows[1:] if (r[3] in expected)==(name=="replay"))
        check(len(data)==2*len(symbols)+(6 if name=="replay" else 0),"independent log length")
        for i,k in enumerate(symbols*2):
            ordinal,steps,calls,_,_,outcome = data[i].split()
            check(int(ordinal)==i,"independent log order")
            all_logs.append(((k,i//len(symbols)),(outcome,int(steps),int(calls))))
    independent = dict(all_logs)
    check(len(independent)==5146,"independent inventory")
    rows[0] += ["supplement","primary_outcome","secondary_outcome","helper_replay_calls",
                "independent_steps","independent_calls"]
    for row in rows[1:]:
        key = row[3]
        (a,x,m),(b,y,n) = independent[key,0],independent[key,1]
        if key in expected:
            row[0] = "concrete"
            l,r = cases[key,0],cases[key,1]
            check([l[4],r[4]]==[a,b],"outcome mismatch")
            row += ["integer" if key in scalar else "vector" if key in vector else "",
                    a,b,l[1]+r[1],x+y,m+n]
        else:
            row += ["",a,b,"",x+y,m+n]
    check(len(rows)==2574 and len({r[3] for r in rows[1:]})==2573,"duplicate execution target")
    buf = StringIO()
    csv.writer(buf,lineterminator="\n").writerows(rows)
    return buf.getvalue().encode()


def checks(root,prior,effects,inner,retry,model,packet,jobs):
    base = ["--packet",packet,"--arm",model/"arm64"]
    shared = base+["--effects",effects]

    def replay(tool,dest,*args):
        dispatch.run(HERE/("concrete_"+tool+".py"),*args,"--archive",root/dest)

    def execution():
        replay("interaction","interaction")
        replay("replay","replay",*shared,"--joint",prior)
        replay("ram","ram","--memory",root/"replay/c-memory.txt")
        replay("supplement","supplement",*shared,"--joint",prior,"--replay",root/"replay")
        replay("arguments","arguments",*base,"--replay",root/"replay")
        check(read(root/"targets.csv",2<<20)==inventory(root,prior),"changed coverage")
        read(root/"z3_problems",8<<20,traces.MEMO)

    def integers():
        replay("scalar","scalar",*shared,"--integrated",prior)

    def vectors():
        replay("vector","vector",*base)
        replay("vector_bits","vector-bits",*base,"--vector",root/"vector")
        replay("vector_decode","vector-decode",*base,"--vector",root/"vector","--bits",root/"vector-bits")

    def core():
        common = ["--bundle",packet/"s1","--parent",inner/"s1","--loans",effects/"s1",
                  "--boxes",effects/"boxes","--agreement",effects/"agreement",
                  "--integrated",prior/"core","--dispatch",model/"s1"]
        dispatch.run(joint.S1/"aggregate.py",*common,"--archive",root/"core")
        dispatch.run(joint.S1/"counter.py",*common,"--aggregates",root/"core",
                     "--recognized",retry/"recognized-release","--archive",root/"core-counters")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(f) for f in (execution,vectors,integers,core)]
        for task in tasks:
            task.result()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    p.add_argument("--jobs",type=int,choices=(1,2,3,4),default=1)
    a = p.parse_args()
    root = a.folder.resolve()
    dispatch.base.verify_files(root)
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        prior = dispatch.unpack(root/"integrated.zip",PARENT,tmp)
        sources(root,prior)
        effects = dispatch.unpack(prior/"effects.zip",joint.EFFECTS,tmp)
        inner = dispatch.unpack(effects/"inner.zip",joint.parent.INNER,tmp)
        operands = dispatch.unpack(inner/"operands.zip",joint.parent.parent.OPERANDS,tmp)
        retry = dispatch.unpack(operands/"retry.zip",joint.parent.parent.parent.RETRY,tmp)
        model = dispatch.unpack(retry/"dispatch.zip",joint.parent.parent.parent.parent.DISPATCH,tmp)
        packet = dispatch.unpack(model/"base.zip",dispatch.SAIL,tmp)
        checks(root,prior,effects,inner,retry,model,packet,a.jobs)
    print("Matched the concrete executions, supplemental proofs and Core evidence.")


if __name__=="__main__":
    main()


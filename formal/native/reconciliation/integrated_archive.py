"""Verify the integrated Arm evidence and the S1 checker archive without running saved code."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import effect_archive as parent
import integrated_float

HERE = Path(__file__).resolve().parent
S1,dispatch,read,check = parent.S1,parent.dispatch,parent.read,parent.check
EFFECTS = "ab811476c9ba7cfaa47ef7a2dc78a7ffdb578a825e42b2feb1803ef00b2417c3"


def sources(root,prior):
    old = json.loads(read(prior/"sources.json",1<<20))
    new = json.loads(read(root/"sources.json",1<<20))
    check(new["base_commit"] == old["base_commit"],"different source revision")
    previous,current = old["source_files"],new["source_files"]
    task = "docs/native-proof-tasks.md"
    read(root/"effects-task-list.md",2<<20,previous[task])
    check(previous.keys() <= current.keys() and
          all(current[k] == v for k,v in previous.items() if k != task),"changed parent source")
    print("Matched",len(previous),"earlier sources with",len(current)-len(previous),
          "added files and the revised task list.",flush=True)


def inventory(effects):
    rows = list(csv.reader(StringIO(read(effects/"targets.csv",2<<20).decode())))
    selected, = (row for row in rows[1:] if row[3]==integrated_float.TARGET)
    check(selected[0]=="projection only" and selected[4:8]==["14","56","448","448"],"FP counts")
    selected[0] = "float"
    remaining = [row for row in rows[1:] if row[0]=="projection only"]
    check(len(rows)==2574 and len(remaining)==2090 and sum(int(r[5]) for r in remaining)==8802,
          "coverage")
    buf = StringIO()
    csv.writer(buf,lineterminator="\n").writerows(rows)
    return buf.getvalue().encode()


def checks(root,effects,inner,model,packet,jobs,records):
    base = ["--packet",packet,"--arm",model/"arm64"]
    shared = base+["--effects",effects]
    both = shared+["--inner",inner]

    def replay(tool,dest,*args):
        dispatch.run(HERE/("integrated_"+tool+".py"),*args,"--archive",root/dest)

    def bodies():
        replay("correspondence","correspondence",*both)
        replay("lookup","lookup",*shared)

    def builds():
        replay("build","build",*base)
        replay("policy","policy",*base)
        replay("constraints","constraints",*base)

    def memory():
        replay("proof","proof",*shared)
        replay("memory","memory",*shared)

    def trials():
        replay("trials","trials",*both)
        replay("policy_trials","policy-trials",*both)

    def floating():
        replay("float","float",*shared)
        replay("float_trials","float-trials",*base)

    def reports():
        args = ["--records",records] if records else []
        replay("observations","retail","--packet",packet)
        replay("runner","runner","--packet",packet,*args)
        check(read(root/"targets.csv",2<<20)==inventory(effects),"changed coverage")

    def core():
        common = ["--bundle",packet/"s1","--archive",root/"core"]
        dispatch.run(S1/"combined.py",*common,"--parent",inner/"s1","--loans",effects/"s1",
                     "--boxes",effects/"boxes","--agreement",effects/"agreement")
        dispatch.run(S1/"combined_census.py",*common,"--dispatch",model/"s1")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(f) for f in (bodies,trials,floating,memory,builds,core,reports)]
        for task in tasks:
            task.result()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    p.add_argument("--jobs",type=int,choices=(1,2,3,4),default=1)
    p.add_argument("--records",type=Path,help="optional directory with the two full recordings")
    a = p.parse_args()
    root = a.folder.resolve()
    dispatch.base.verify_files(root)
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        effects = dispatch.unpack(root/"effects.zip",EFFECTS,tmp)
        sources(root,effects)
        inner = dispatch.unpack(effects/"inner.zip",parent.INNER,tmp)
        operands = dispatch.unpack(inner/"operands.zip",parent.parent.OPERANDS,tmp)
        prior = dispatch.unpack(operands/"retry.zip",parent.parent.parent.RETRY,tmp)
        model = dispatch.unpack(prior/"dispatch.zip",parent.parent.parent.parent.DISPATCH,tmp)
        packet = dispatch.unpack(model/"base.zip",dispatch.SAIL,tmp)
        checks(root,effects,inner,model,packet,a.jobs,a.records)
    print("Reconstructed both build reports, proof evidence, observations and Core census.")


if __name__=="__main__":
    main()

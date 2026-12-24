"""Portable checks for the register, RAM, decoded atomic and unified S1 packet."""
import argparse
from collections import Counter,defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
from io import StringIO
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import concrete_archive as parent
import closure_execution as execution

HERE = Path(__file__).resolve().parent
dispatch,read,check,joint = parent.dispatch,parent.read,parent.check,parent.joint
CONCRETE = "3f93483da34ad3a55a107863cd37ac456e3baef3c1b0950191fea1a6ddec3654"


def sources(root,previous):
    old = json.loads(read(previous/"sources.json",1<<20))
    new = json.loads(read(root/"sources.json",1<<20))
    check(new["base_commit"]==old["base_commit"],"different base revision")
    old,new = old["source_files"],new["source_files"]
    task = "docs/native-proof-tasks.md"
    read(root/"concrete-task-list.md",2<<20,old[task])
    check(old.keys()<=new.keys() and len(old)==1408 and all(
        new[k]==v for k,v in old.items() if k!=task),"changed previous audit sources")
    print("Matched",len(old),"prior sources with",len(new)-len(old),
          "new files and the revised task list.",flush=True)


def inventory(root,previous):
    """Carry forward every original site and count observations by actual entry."""
    states = root/"execution"
    report = json.loads(read(states/"report.json",1<<20,execution.REPORT))
    def rows(k):
        return read(states/k,8<<20,report["files"][k]).decode().splitlines()
    entries = list(csv.reader(StringIO(read(previous/"targets.csv",2<<20).decode())))
    original = []
    for sub in ("replay","supplement"):
        original.extend(map(execution.state.events,read(previous/sub/"c-memory.txt",2<<20).decode().splitlines()))
    observed = defaultdict(list)
    different = Counter()
    for i,(bank,ram,token) in enumerate(zip(rows("bank.txt"),rows("memory.txt"),
                                            rows("verdicts.txt")[:-8],strict=True)):
        num,_,phase,k,*_ = bank.split()
        v,steps,_,_,_,tag = token.split()
        check(int(num)==i and num==v and int(phase)==(i>=5146 and i%2==1),"instruction order")
        events = execution.state.events(ram)
        if i<5146:
            old = original[i]
            if [(op,p) for op,p,_ in old]!=[(op,p) for op,p,_ in events]:
                check(events and all(e[0]=="R" for e in events) and len(old)==2*len(events) and
                      [("R",p,0) for _,p,_ in events]==old[:len(events)] and
                      all(e[0]=="W" for e in old[len(events):]),"unexpected memory change")
                different[k] += len(events)
        observed[k].append((i,tag,int(steps),bank.count(" reg "),events))
    check(len(original)==5146 and len(observed)==2573 and len(entries)==2574 and
          sorted(different.values())==[16,32,32],"observation count")
    entries[0].extend(["full_bank_calls","paired_calls","full_bank_comparisons","changed_registers",
                       "full_bank_steps","ram_reads","ram_writes","single_writes_suppressed"])
    for row in entries[1:]:
        key = row[2]
        calls = observed.pop(key)
        check([tag for i,tag,*_ in calls if i<5146]==row[14:16],"different terminal outcome "+key)
        counts = Counter(op for *_,events in calls for op,_,_ in events)
        row.extend([len(calls),len(calls)-2,1391*len(calls),sum(c[3] for c in calls),
                    sum(c[2] for c in calls),counts["R"],counts["W"],different[key]])
    check(not observed and sum(int(r[21]) for r in entries[1:])==report["comparisons"],
          "incomplete inventory")
    buf = StringIO()
    csv.writer(buf,lineterminator="\n").writerows(entries)
    return buf.getvalue().encode()


def checks(root,tmp,previous,prior,effects,inner,retry,model,packet,jobs):
    base = ["--packet",packet,"--arm",model/"arm64"]
    common = base+["--effects",effects]
    def replay(tool,folder,*args):
        dispatch.run(HERE/("closure_"+tool+".py"),*args,"--archive",root/folder)

    def registers():
        replay("execution","execution",*common,"--concrete",previous)
        check(read(root/"targets.csv",2<<20)==inventory(root,previous),"target inventory")

    def storage():
        replay("storage","storage",*base,"--execution",root/"execution")
        replay("atomic","atomic",*common,"--execution",root/"execution")
        replay("atomic_proof","atomic-proof",*base)

    def vectors():
        replay("vector","vector",*base,"--concrete",previous)

    def core():
        args = ["--bundle",packet/"s1","--parent",inner/"s1","--loans",effects/"s1",
                "--boxes",effects/"boxes","--agreement",effects/"agreement",
                "--integrated",prior/"core","--dispatch",model/"s1","--aggregates",previous/"core",
                "--recognized",retry/"recognized-release","--counters",previous/"core-counters"]
        dispatch.run(joint.S1/"counter_goals.py",*args,"--archive",root/"core-goals")
        temp = tmp/"qualification-closure-20261222"
        shutil.copytree(root/"core-goals",temp/"core-goals")
        dispatch.run(joint.S1/"counter_matrices.py","--services",tmp,"--archive",root/"core-matrices")
        dispatch.run(joint.S1/"unified.py",*args,"--goals",root/"core-goals",
                     "--matrices",root/"core-matrices","--archive",root/"core-unified")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(f) for f in (registers,storage,vectors,core)]
        for task in tasks:
            task.result()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    p.add_argument("--jobs",type=int,choices=(1,2,3,4),default=1)
    args = p.parse_args()
    root = args.folder.resolve()
    dispatch.base.verify_files(root)
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        previous = dispatch.unpack(root/"concrete.zip",CONCRETE,tmp)
        sources(root,previous)
        prior = dispatch.unpack(previous/"integrated.zip",parent.PARENT,tmp)
        parent.sources(previous,prior)
        effects = dispatch.unpack(prior/"effects.zip",joint.EFFECTS,tmp)
        inner = dispatch.unpack(effects/"inner.zip",joint.parent.INNER,tmp)
        operands = dispatch.unpack(inner/"operands.zip",joint.parent.parent.OPERANDS,tmp)
        retry = dispatch.unpack(operands/"retry.zip",joint.parent.parent.parent.RETRY,tmp)
        model = dispatch.unpack(retry/"dispatch.zip",joint.parent.parent.parent.parent.DISPATCH,tmp)
        packet = dispatch.unpack(model/"base.zip",dispatch.SAIL,tmp)
        parent.checks(previous,prior,effects,inner,retry,model,packet,args.jobs)
        checks(root,tmp,previous,prior,effects,inner,retry,model,packet,args.jobs)
    print("Matched full register banks, RAM, atomic and vector results and all 37 S1 packages.")


if __name__=="__main__":
    main()

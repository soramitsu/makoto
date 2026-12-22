"""Offline check of the decoder entry and complete counter receipt evidence."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import retry_archive as parent

HERE = Path(__file__).resolve().parent
S1,dispatch,read,check = parent.S1,parent.dispatch,parent.read,parent.check
RETRY = "d00ba5eeff7e656c840847ed19015a34d2d0f63cc2961bdbcdd44475f555435a"


def sources(root,prior):
    old = json.loads(read(prior/"sources.json",1<<20))
    new = json.loads(read(root/"sources.json",1<<20))
    check(new["base_commit"] == old["base_commit"],"different source revision")
    previous = old["source_files"]
    current = new["source_files"]
    task = "docs/native-proof-tasks.md"
    read(root/"retry-task-list.md",2<<20,previous[task])
    check(previous.keys() <= current.keys() and
          all(current[k] == v for k,v in previous.items() if k != task),"changed parent source")
    print("Matched",len(previous),"earlier sources, with",len(current)-len(previous),
          "added files and the revised task list.",flush=True)


def arm_checks(root,prior,model,packet):
    common = ("--packet",packet,"--arm",model/"arm64","--root",prior)
    def verify(k,*deps):
        tool = {"trials":"scalar_trials.py","arithmetic":"execution_write_arithmetic.py"}.get(
            k,"execution_"+k+".py")
        params = [arg for name in deps for arg in ("--"+name,root/name)]
        dispatch.run(HERE/tool,*common,*params,"--archive",root/k)
    for k in ("scalar","writes","helpers","trials"):
        verify(k)
    for k in ("condition","carry","replies"):
        verify(k,"writes")
    verify("arithmetic","writes","replies")
    verify("closure","scalar","writes","helpers")
    verify("entry","closure","condition","scalar","writes","carry","replies")
    verify("sites","entry","closure","condition","scalar","writes")


def s1_checks(root,prior,model,packet):
    common = ("--bundle",packet/"s1","--dispatch",model/"s1",
              "--loops",prior/"recognized-loops","--release",prior/"recognized-release",
              "--combined",prior/"recognized-combined","--step",prior/"recognized-step")
    dispatch.run(S1/"loan_caller.py",*common,"--archive",root/"caller")
    dispatch.run(S1/"loan_caller_borrow.py",*common,"--caller",root/"caller",
                 "--archive",root/"borrower")
    dispatch.run(S1/"loan_caller_main.py",*common,"--caller",root/"caller",
                 "--borrower",root/"borrower","--archive",root/"main")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    p.add_argument("--jobs",type=int,choices=(1,2),default=1)
    args = p.parse_args()
    root = args.folder.resolve()
    parent.base.verify_files(root)
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        prior = dispatch.unpack(root/"retry.zip",RETRY,tmp)
        sources(root,prior)
        model = dispatch.unpack(prior/"dispatch.zip",parent.DISPATCH,tmp)
        packet = dispatch.unpack(model/"base.zip",dispatch.SAIL,tmp)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tasks = [pool.submit(f,root,prior,model,packet) for f in (arm_checks,s1_checks)]
            for task in tasks:
                task.result()
    print("Reconstructed entry and receipt evidence. Lean and native executables were not run.")


if __name__ == "__main__":
    main()

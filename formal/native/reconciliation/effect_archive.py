"""Replay execution programs, runtime repairs and formal Core ownership evidence."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import inner_archive as parent

HERE = Path(__file__).resolve().parent
S1,dispatch,read,check = parent.S1,parent.dispatch,parent.read,parent.check
INNER = "69d8cdc5c2af4bf0f7f5ea4345f34278ad18fb5614bca5eb1949c4bcfb3b113c"


def sources(root,prior):
    old = json.loads(read(prior/"sources.json",1<<20))
    new = json.loads(read(root/"sources.json",1<<20))
    check(new["base_commit"] == old["base_commit"],"different source revision")
    previous = old["source_files"]
    current = new["source_files"]
    task = "docs/native-proof-tasks.md"
    read(root/"inner-task-list.md",2<<20,previous[task])
    check(previous.keys() <= current.keys() and
          all(current[k] == v for k,v in previous.items() if k != task),"changed parent source")
    print("Matched",len(previous),"earlier sources, with",len(current)-len(previous),
          "added files and the revised task list.",flush=True)


def checks(root,inner,operands,prior,model,packet,jobs):
    base = ["--packet",packet,"--arm",model/"arm64"]
    def replay(tool,dest,*options):
        dispatch.run(HERE/("effect_"+tool+".py"),*options,"--archive",root/dest)

    def bodies():
        inputs = base+["--inner",inner]
        replay("graph","graph",*inputs)
        replay("values","values",*inputs,"--graph",root/"graph")
        replay("bindings","bindings","--arm",model/"arm64","--values",root/"values")
        replay("mops","mops",*inputs,"--values",root/"values")
        replay("runtime","runtime",*inputs,"--values",root/"values")
        replay("widths","widths",*inputs,"--values",root/"values","--runtime",root/"runtime")
        replay("ranges","ranges",*inputs,"--values",root/"values","--runtime",root/"runtime")
        replay("conversion_trials","conversions","--packet",packet,"--ranges",root/"ranges")
        replay("execution","execution","--inner",inner,"--values",root/"values")
        replay("lookup","lookup","--inner",inner,"--values",root/"values","--execution",root/"execution")
        replay("search","search",*inputs)

    def specialists():
        inputs = base+["--root",prior,"--operands",operands,"--inner",inner]
        for k in ("a32","vector"):
            replay(k,k,*inputs)
        replay("vector_trials","vector-native",*base,"--vector",root/"vector")
        for k in ("predicate","remaining"):
            replay(k,k,*inputs,"--vector",root/"vector")
        replay("extension","extension","--remaining",root/"remaining")
        replay("selectors","selectors","--extension",root/"extension")
        replay("arguments","arguments","--selectors",root/"selectors","--ranges",root/"ranges")

    def soundness():
        args = ["--bundle",packet/"s1","--parent",inner/"s1"]
        dispatch.run(S1/"open_loans.py",*args,"--archive",root/"s1")
        dispatch.run(S1/"open_boxes.py",*args,"--loans",root/"s1","--archive",root/"boxes")
        dispatch.run(S1/"box_agreement.py",*args,"--loans",root/"s1","--boxes",root/"boxes",
                     "--archive",root/"agreement")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(f) for f in (bodies,specialists,soundness)]
        for task in tasks:
            task.result()
    from effect_inventory import inventory
    check(read(root/"targets.csv",2<<20)==inventory(root,inner,model/"arm64"),"changed coverage")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    p.add_argument("--jobs",type=int,choices=(1,2),default=1)
    args = p.parse_args()
    root = args.folder.resolve()
    dispatch.base.verify_files(root)
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        inner = dispatch.unpack(root/"inner.zip",INNER,tmp)
        sources(root,inner)
        operands = dispatch.unpack(inner/"operands.zip",parent.OPERANDS,tmp)
        prior = dispatch.unpack(operands/"retry.zip",parent.parent.RETRY,tmp)
        model = dispatch.unpack(prior/"dispatch.zip",parent.parent.parent.DISPATCH,tmp)
        packet = dispatch.unpack(model/"base.zip",dispatch.SAIL,tmp)
        checks(root,inner,operands,prior,model,packet,args.jobs)
    print("Reconstructed the execution, native trial and Core ownership evidence.")


if __name__=="__main__":
    main()

"""Replay repaired decoder paths, selected execution effects, and scalar Core evidence."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import operand_archive as parent

HERE = Path(__file__).resolve().parent
S1,dispatch,read,check = parent.S1,parent.dispatch,parent.read,parent.check
OPERANDS = "21736caf4b07bb03c07a35d1edbd05001fdc3a71486c90759924b85ad307e031"


def sources(root,prior):
    old = json.loads(read(prior/"sources.json",1<<20))
    new = json.loads(read(root/"sources.json",1<<20))
    check(new["base_commit"] == old["base_commit"],"different source revision")
    previous = old["source_files"]
    current = new["source_files"]
    task = "docs/native-proof-tasks.md"
    read(root/"operands-task-list.md",2<<20,previous[task])
    check(previous.keys() <= current.keys() and
          all(current[k] == v for k,v in previous.items() if k != task),"changed parent source")
    print("Matched",len(previous),"earlier sources, with",len(current)-len(previous),
          "added files and the revised task list.",flush=True)


def checks(root,operands,prior,model,packet,jobs):
    base = ("--packet",packet,"--arm",model/"arm64","--root",prior)
    def verify(name,*deps):
        cmd = [] if name in ("chain","realized","invocation","completion") else list(base)
        for dep in deps:
            cmd.extend(["--"+dep,operands if dep=="operands" else root/dep])
        dispatch.run(HERE/("inner_"+name+".py"),*cmd,"--archive",root/name)

    def early():
        verify("paths","operands","lengths","returns")
        verify("observe","paths")
        verify("join","operands","lengths")
        verify("plain","operands","join")
        verify("guarded","join","plain","paths")
        verify("builtin","operands","guarded","paths")
        verify("replies","operands","guarded","paths","builtin","plain")
        verify("primitive","operands","paths","guarded","builtin","replies")
        verify("requests","operands","paths","observe","lengths","returns")
        verify("system","operands","requests")

    def execution():
        dispatch.run(S1/"open_core.py","--bundle",packet/"s1","--archive",root/"s1")
        for k in ("lengths","returns","effects"):
            verify(k,"operands")
        verify("flow","operands","paths")
        verify("enable","operands","effects")
        verify("chain","join","effects","paths","returns")
        dispatch.run(HERE/"inner_selected.py","--packet",packet,"--chain",root/"chain",
                     "--observe",root/"observe","--enable",root/"enable","--archive",root/"selected")
        verify("masks","operands","paths","requests")
        verify("expand","operands","paths","requests","guarded")

    # All inputs are immutable. Each child checks the digest of each parent it reads.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(f) for f in (early,execution)]
        for task in tasks:
            task.result()
    verify("realized","chain","expand","masks","system")
    verify("invocation","operands","realized","primitive","join","replies")
    verify("completion","invocation","join","returns")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    p.add_argument("--jobs",type=int,choices=(1,2),default=1)
    args = p.parse_args()
    root = args.folder.resolve()
    dispatch.base.verify_files(root)
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        operands = dispatch.unpack(root/"operands.zip",OPERANDS,tmp)
        sources(root,operands)
        prior = dispatch.unpack(operands/"retry.zip",parent.RETRY,tmp)
        model = dispatch.unpack(prior/"dispatch.zip",parent.parent.DISPATCH,tmp)
        packet = dispatch.unpack(model/"base.zip",dispatch.SAIL,tmp)
        checks(root,operands,prior,model,packet,args.jobs)
    print("Reconstructed the inner paths, effects and scalar Core audit from archived data.")


if __name__ == "__main__":
    main()

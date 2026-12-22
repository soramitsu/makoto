"""Read the Arm and private-counter extension packet offline."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import dispatch_archive as dispatch

HERE = Path(__file__).resolve().parent
S1 = dispatch.S1
base, read, check = dispatch.base, dispatch.read, dispatch.check
DISPATCH = "05c6ebf3fec324db218aa0a118445d0dff4ed3e18a1cfa494a0cd2d6d6466f6d"


def compare_sources(root, parent):
    old = json.loads(read(parent/"sources.json",1<<20))
    new = json.loads(read(root/"sources.json",1<<20))
    check(old["base_commit"] == new["base_commit"], "different source revision")
    previous = old["source_files"]
    names = set(new["source_files"])
    task = "docs/native-proof-tasks.md"
    read(root/"dispatch-task-list.md",2<<20,previous[task])
    check(set(previous) <= names and
          all(new["source_files"][k] == h for k,h in previous.items() if k != task),
          "changed parent source")
    print("Matched",len(previous),"parent sources including the earlier task list.",
          len(names-set(previous)),"additional sources.",flush=True)


def arm_checks(root, packet, arm):
    common = ("--packet",packet,"--arm",arm)
    dispatch.run(HERE/"barrier_effects.py",*common,"--archive",root/"barrier")
    dispatch.run(HERE/"flag_effects.py",*common,"--archive",root/"flag-effects")
    dispatch.run(HERE/"register_access.py",*common,"--archive",root/"registers")
    dispatch.run(HERE/"execution_operands.py","--packet",packet,
                 "--model",arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",
                 "--archive",root/"execution-operands")
    dispatch.run(HERE/"execution_dimensions.py",*common,"--operands",root/"execution-operands",
                 "--archive",root/"execution-dimensions")
    dispatch.run(HERE/"feature_bank.py",*common,"--flags",root/"flag-effects",
                 "--dimensions",root/"execution-dimensions","--archive",root/"feature-bank")
    dispatch.run(HERE/"feature_trials.py",*common,"--archive",root/"feature-trials")


def s1_checks(root, packet, previous):
    common = ("--bundle",packet/"s1","--dispatch",previous/"s1")
    for tool, key in (("loan_recognize_replay","replay"),("loan_loops","loops"),
                      ("loan_recognize_release","release")):
        dispatch.run(S1/(tool+".py"),*common,"--archive",root/("recognized-"+key))
    dispatch.run(S1/"loan_loops_receipt.py",*common,
                 "--loops",root/"recognized-loops","--release",root/"recognized-release",
                 "--archive",root/"recognized-combined")
    dispatch.run(S1/"loan_step.py",*common,
                 "--loops",root/"recognized-loops","--release",root/"recognized-release",
                 "--combined",root/"recognized-combined","--archive",root/"recognized-step")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("--jobs",type=int,choices=(1,2),default=1)
    args = parser.parse_args()
    root = args.folder.resolve()
    base.verify_files(root)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        parent = dispatch.unpack(root/"dispatch.zip",DISPATCH,work)
        compare_sources(root,parent)
        packet = dispatch.unpack(parent/"base.zip",dispatch.SAIL,work)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            arm = pool.submit(arm_checks,root,packet,parent/"arm64")
            s1 = pool.submit(s1_checks,root,packet,parent)
            arm.result()
            s1.result()
    print("Matched the additional evidence. The archived tools and Lean were not executed.")


if __name__ == "__main__":
    main()

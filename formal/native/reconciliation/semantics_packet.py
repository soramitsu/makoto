"""Authenticate the control, choices, runtime and Core evidence without executing archived code."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import closure_packet as parent
from operand_proofs import check, digest, read

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
dispatch,joint = parent.dispatch,parent.joint
CLOSURE = "68058d41c43b7b870200b90913d72d57c6abf00af4166f2e508191c5b01cae3c"
REGRESSION = "bb04cc8f53fc821a9884f9e34422f59a8ee29ef76816bd1affa5ea1db99b7abb"
REVIEW = "30f47dd85c6610b4cfd6b5d74c994f6206a04807710290ed03c67af693c81f3f"
EXEC = "crates/makoto-interp/src/exec.rs"


def sources(root,before):
    old = json.loads(read(before/"sources.json",1<<20))
    new = json.loads(read(root/"sources.json",1<<20))
    check(old["base_commit"]==new["base_commit"],"base revision")
    old,new = old["source_files"],new["source_files"]
    task = "docs/native-proof-tasks.md"
    read(root/"closure-task-list.md",2<<20,old[task])
    check(len(old)==1456 and old.keys()<=new.keys() and EXEC not in old and EXEC in new
          and all(new[k]==v for k,v in old.items() if k!=task),"changed parent sources")
    print("Matched all",len(old),"previous sources with the saved task list.",flush=True)


def frozen(folder,expected):
    hashes = {str(k.relative_to(folder)):digest(read(k,4<<20))
              for k in sorted(folder.rglob("*")) if k.is_file()}
    check(digest(json.dumps(hashes,sort_keys=True).encode())==expected,"changed release input")


def regressions(root):
    r = root/"regression"
    frozen(r,REGRESSION)
    frozen(root/"loop","b81382c0d10f7cdd4ac330d2837cd7f5f50e921b92e0e18b5e51bcafa437e79c")
    native = joint.S1.parent/"NativeProof"
    dispatch.run(native/"loop_cut.py")
    dispatch.run(native/"loop_initialization.py","--archive",root/"loop/masks")
    check(read(root/"loop/loop.log",1<<20).count(b"Mutation rejected by LoopCut:")==41,
          "loop control count")
    frozen(root/"drop-review",REVIEW)
    old = dict(json.loads(read(r/"previous_sources.json",1<<20)))
    new = dict(json.loads(read(r/"toolchain_sources.json",1<<20)))
    check(len(old)==671 and old.keys()==new.keys() and {k for k in old if old[k]!=new[k]}=={EXEC},
          "unexpected toolchain difference")
    read(root/"core/exec.rs",1<<20,old[EXEC])
    read(ROOT/EXEC,1<<20,new[EXEC])
    inputs = {}
    for row in read(r/"inputs.sha256",1<<20).decode().splitlines():
        h,path = row.split("  ",1)
        name = Path(path)
        check(not name.is_absolute() and ".." not in name.parts and name not in inputs,"source path")
        if "__pycache__" in name.parts and name.suffix==".pyc":
            continue
        inputs[name] = h
        read(ROOT/name,32<<20,h)
    check(len(inputs)==1449,"frozen source count")
    check(read(r/"before.sha256",1024)==read(r/"after.sha256",1024),"changed test compiler")
    check(read(r/"post_repair.py",1<<20)==read(joint.S1/"cooperative_repair.py",1<<20),
          "post-repair observer")
    post = read(r/"post_repair.log",1<<20).decode()
    check("Matched 9363 " in post and digest(read(root/"tasks/lean.txt",1<<20)) in post,
          "different scheduler log")
    for file,count in (("native_proofs.log",38),("signed_norito.log",2)):
        check(f"test result: ok. {count} passed; 0 failed" in read(r/file,1<<20).decode(),
              "native regression")
    signed = json.loads(read(r/"signed-builds.json",1<<20))
    check([s["obligations"] for s in signed]==[2747,2804] and all(
        not s["assumptions"] and s["build"]==signed[0]["build"] for s in signed),"signed replay")
    def by_id(path):
        obj = json.loads(read(path,2<<20))
        rows = {v["id"]:v for v in obj["obligations"]}
        check(not obj["open"] and not obj["definition_admission_error"] and
              obj["profile"]=="makoto-linear/3" and
              len(rows)==len(obj["obligations"])==obj["replayed"] and
              all(v["replayed"] and v["open_reason"] is None for v in rows.values()),"open goal")
        return rows
    all_rows = {k.stem:by_id(k) for k in (r/"coverage").glob("*.json")}
    norito = all_rows.pop("norito")
    check(len(norito)==2804 and norito==by_id(r/"previous.json") and
          len(all_rows)==7 and sum(map(len,all_rows.values()))==317,"coverage regression")
    print("Checked the interpreter change, 40 native tests, 317 fixture and 2,804 Norito rows.",flush=True)


def checks(root,prior,model,packet,jobs):
    base = ["--packet",packet,"--arm",model/"arm64"]
    shared = base+["--integrated",prior]
    ir = ["--ir",root/"ir"]
    graph = ir+["--flow",root/"flow"]
    def verify(name,args):
        dispatch.run(HERE/("semantics_"+name+".py"),*args,"--archive",root/name)
    def core():
        for file,folder in (("raw_semantics","core"),("cooperative_tasks","tasks"),("raw_data","core-data"),
                            ("frame_replay","frames"),("data_prefix","prefix")):
            dispatch.run(joint.S1/(file+".py"),"--archive",root/folder)
        regressions(root)
    def decoder():
        verify("decode",shared)
        verify("choices",shared)
        verify("link",["--semantics",root,"--integrated",prior])
        verify("abi",shared+["--semantics",root])
        verify("reached",shared+["--semantics",root])
    def program():
        verify("ir",base)
        verify("flow",ir)
    def storage():
        verify("bits",base+graph)
        verify("pending",graph)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = [pool.submit(f) for f in (program,storage,decoder,core)]
        for f in futures:
            f.result()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    p.add_argument("--jobs",type=int,choices=(1,2,3,4),default=1)
    a = p.parse_args()
    root = a.folder.resolve()
    dispatch.base.verify_files(root)
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        before = dispatch.unpack(root/"closure.zip",CLOSURE,tmp/"parent")
        sources(root,before)
        previous = dispatch.unpack(before/"concrete.zip",parent.CONCRETE,tmp)
        parent.sources(before,previous)
        prior = dispatch.unpack(previous/"integrated.zip",parent.parent.PARENT,tmp)
        parent.parent.sources(previous,prior)
        effects = dispatch.unpack(prior/"effects.zip",joint.EFFECTS,tmp)
        inner = dispatch.unpack(effects/"inner.zip",joint.parent.INNER,tmp)
        operands = dispatch.unpack(inner/"operands.zip",joint.parent.parent.OPERANDS,tmp)
        retry = dispatch.unpack(operands/"retry.zip",joint.parent.parent.parent.RETRY,tmp)
        model = dispatch.unpack(retry/"dispatch.zip",joint.parent.parent.parent.parent.DISPATCH,tmp)
        packet = dispatch.unpack(model/"base.zip",dispatch.SAIL,tmp)
        parent.parent.checks(previous,prior,effects,inner,retry,model,packet,a.jobs)
        parent.checks(before,tmp,previous,prior,effects,inner,retry,model,packet,a.jobs)
        checks(root,prior,model,packet,a.jobs)
    print("Verified the recorded control, decoder, runtime, interpreter and Core checks. Assurance S0.")


if __name__=="__main__":
    main()

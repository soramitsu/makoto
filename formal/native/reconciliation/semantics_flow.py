"""Replay the checked control-flow analysis and its universal path theorems."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import semantics_ir as ir
import operand_proofs as proof
from operand_proofs import HERE, read, check, digest

REPORT = "ddcfb3743a13fc3447a3a067c015b8f0730b772e2e11328091b024fc236ca342"
MODULES = ["SemanticsFlow","SemanticsPaths","SemanticsUnwind","SemanticsFrames"]
IMPORTS = """import SemanticsFrames
open NiuePay.SemanticsFlow
def dec : Proc := ⟨2,2,true,false,true⟩
def clear : View := ⟨0,false⟩
def pending : View := ⟨3,true⟩
def ordinary : Proc := ⟨1,0,false,false,true⟩
def unsafeBody (ops : List Op) (x : Exit) := validate dec #[⟨0,0,ops,x⟩]
"""
CONTROLS = [
    "allowed dec clear (.use 0) = true",
    "allowed dec ⟨2,false⟩ (.use 0) = true",
    "allowed dec ⟨7,false⟩ (.use 2) = true",
    "allowed dec pending (.reset 1) = true",
    "allowed dec pending (.call ordinary) = true",
    "allowed dec pending .catchFlag = true",
    "allowed dec clear (.call dec) = true",
    "allowed dec clear (.call ⟨3,0,false,false,true⟩) = true",
    "allowed dec clear (.call ⟨1,0,false,false,false⟩) = true",
    "allowed ordinary clear .raise = true",
    "allowed ordinary clear (.call ⟨0,0,true,false,true⟩) = true",
    "unsafeBody [.raise,.work] .ret = true",
    "unsafeBody [.raise] .trap = true",
    "unsafeBody [.reset 1,.use 0] .ret = true",
    "unsafeBody [] (.jump [1]) = true",
    "unsafeBody [] (.jump []) = true",
    "validate dec #[⟨0,0,[.raise],.test 1 2⟩,⟨0,0,[.work],.ret⟩,⟨1,0,[],.ret⟩] = true",
    "validate dec #[⟨0,0,[.raise],.jump [1]⟩,⟨1,0,[],.jump [1]⟩] = true",
    "validate dec #[⟨0,0,[],.jump [1]⟩,⟨1,2,[.use 1],.ret⟩] = true",
    "validate dec #[⟨0,2,[.use 1],.ret⟩] = true",
]


def execute(lean,files,driver,table):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        env = dict(os.environ,LEAN_PATH=tmp,LEAN_NUM_THREADS="1")
        def run(*args):
            return subprocess.run([lean/"lean","-j1","-DwarningAsError=true",*args],
                                  cwd=root,env=env,check=True,stdout=subprocess.PIPE,text=True).stdout
        for k in MODULES[:2]:
            (root/(k+".lean")).write_text(files[k])
            run("-o",k+".olean",k+".lean")
        (root/"SemanticsCheck.lean").write_bytes(driver)
        return run("--run","SemanticsCheck.lean",table.resolve())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--ir",required=True,type=Path)
    p.add_argument("--lean-bin",type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = p.parse_args()
    stats = json.loads(read(a.ir/"report.json",1<<20,ir.REPORT))["stats"]
    table = a.ir/"flow.bin"
    read(table,32<<20,ir.FLOW)
    files = {k:read(HERE/(k+".lean"),1<<20).decode() for k in MODULES}
    driver = read(HERE/"SemanticsCheck.lean",1<<20)
    values = [stats["functions"]+stats["external"]]+[stats[k] for k in
              ("functions","blocks","events","resets","maxUnwind")]
    expected = " ".join(map(str,values))+"\n"
    if a.out:
        check(a.lean_bin,"missing --lean-bin")
        check(execute(a.lean_bin.resolve(),files,driver,table)==expected,"different flow check")
    print("Flow accepted",expected.strip(),flush=True)
    report = dict(parent=ir.REPORT,table=ir.FLOW,output=expected)
    proof.seal(a,REPORT,files,{},report,IMPORTS,CONTROLS,{"SemanticsCheck.lean":driver})


if __name__=="__main__":
    main()

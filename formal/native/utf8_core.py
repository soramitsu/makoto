"""Prove the Core SWAR block used by the signed UTF-8 scan equals eight UTF-8 lanes."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from core_expr import Terms, boolean, num
from core_source import Core, inputs
from core_binding import replay


HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "lean"


def obligation(core):
    fid = next(i for i,f in enumerate(core["fns"]) if f["name"]=={"module":"simdutf8","name":"utf8_block"})
    t=Terms()
    args,regs,dom=inputs(core,core["fns"][fid],t)
    source=Core(core,t)
    paths=source.run(fid,args,dom)
    returns,result=t.outcomes(paths,1)
    def byte(word,j):
        return t.bind(f"BitVec.extractLsb' {8*j} 8 {word.name}",8)
    def compare(b,op,n): return t.op(b,op,num(n,8))
    def implication(a,b): return t.either(t.no(a),b)
    history=[byte(regs[1],i) for i in (5,6,7)]
    # A previous block with an illegal final lead is rejected when that
    # block was processed. At stream entry the prior word is all zeros.
    prior_legal=compare(history[-1],"<=",0xf4)
    valid=boolean(True)
    for i in range(8):
        b=byte(regs[0],i)
        three,two,p=history[-3:]
        needed=t.either(compare(p,">=",0xc0),t.either(compare(two,">=",0xe0),compare(three,">=",0xf0)))
        continuation=t.both(compare(b,">=",0x80),compare(b,"<",0xc0))
        lane=t.both(t.op(needed,"==",continuation),
                    t.both(t.either(compare(b,"<",0xc0),compare(b,">=",0xc2)),compare(b,"<=",0xf4)))
        for special,op,limit in ((0xe0,">=",0xa0),(0xed,"<",0xa0),(0xf0,">=",0x90),(0xf4,"<",0x90)):
            lane=t.both(lane,implication(compare(p,"==",special),compare(b,op,limit)))
        valid=t.both(valid,lane)
        history.append(b)
    claim=t.both(t.no(source.unfinished),t.both(returns,implication(prior_legal,t.op(t.truth(result),"==",valid))))
    tactic="bv_decide (config := { binaryProofs := false, trimProofs := false, timeout := 120 })"
    return t.theorem("sourceBlockLanes",claim,tactic)


def check(core, directory):
    name="Utf8SourceBlock"
    file=directory/(name+".lean")
    file.write_text("import Std.Tactic.BVDecide\nimport Lean\nset_option maxRecDepth 65536\n"
                    "set_option maxHeartbeats 400000\nset_option linter.unusedVariables false\n"
                    +obligation(core)+(HERE/"core_axioms.lean.inc").read_text()+
                    "\nrun_cmd checkCoreAxioms `sourceBlockLanes true\n")
    prefix=Path(subprocess.check_output(["lake","env","lean","--print-prefix"],cwd=FORMAL,text=True).strip())
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(directory),str(FORMAL/".lake/build/lib/lean")]),MAKOTO_CORE_LRAT_DIR=str(directory),
             MAKOTO_CORE_CADICAL=str(prefix/"bin/cadical"))
    subprocess.run(["lake","build","--wfail","Makoto.Utf8Pairs"],cwd=FORMAL,check=True)
    path=directory/"audit/Norito/Utf8Machine.olean"
    path.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-o",str(path),"audit/Norito/Utf8Machine.lean"],
                   cwd=FORMAL,env=env,check=True)
    subprocess.run(["lake","env","leanchecker","audit.Norito.Utf8Machine"],cwd=FORMAL,env=env,check=True)
    subprocess.run(["lake","env","lean",f"-Dsat.solver={HERE/'core_lrat.sh'}","-DwarningAsError=true",
                    "-R",str(directory),"-o",str(directory/(name+".olean")),str(file)],cwd=FORMAL,env=env,check=True)
    subprocess.run(["lake","env","leanchecker",name],cwd=FORMAL,env=env,check=True)
    replay(directory/"problem.cnf",directory/"refutation.lrat")
    print("Lean and independent LRAT replay verified the Core SWAR block for all input word pairs "
          "whose preceding byte is at most F4, including all reachable accepted prefixes.")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("core",type=Path)
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    core=json.loads(args.core.read_bytes())
    if args.output:
        args.output.mkdir(exist_ok=True,parents=True)
        check(core,args.output.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="utf8-core-") as tmp:
            check(core,Path(tmp).resolve())

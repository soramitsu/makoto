"""Bind the 27 goals, certificates, Core program and statement proofs to the same release."""
import argparse
import json
import os
import subprocess
from pathlib import Path

import loan_nested_claims as claims

NS, rebase, machine = claims.NS, claims.rebase, claims.machine
nested, check = claims.nested, claims.check
PIN = "d2cef6ac89393d1b494ea2f3ed2a8e486e74735e4085dcb53425352b0a86306b"
# Untrusted computation hints. The kernel checks both sides of each cut.
OFUDA = (3586557454,2071828305,1095240912,552635212,579012953,4043436281,4114998955,2723385528)
LAST = (1395857950,1590797646,1469116251,615443281,2116795874,485014433,304668599,1375626264)


# Both statement payloads share the same initial 68 blocks.
GOAL_MID = (4033530460,3446541622,1249045578,33235684,2836573075,3112862301,1673485041,4138602834)


def specialize(code):
    """Use separate names for the two independently checked manifests."""
    return (code.replace(rebase.NS,NS).replace("import LoanRebase","import LoanNested")
            .replace("import LoanNestedChain","import LoanRebaseChain")
            .replace("import LoanNested\n","import LoanRebase\n"))


def modules(folder):
    doc=claims.obs.read(folder/"arith.ofuda")
    goals=claims.obs.read(folder/"inventory.json")["goals"]
    check(len(goals)==len(doc["obligations"])==27,"wrong manifest length")
    template=(nested.HERE/"LoanRebase.lean").read_text()
    reader=template[template.index("def receive "):template.index("inductive Site ")]
    reader=reader.replace("def receive ","def readNested ").replace("some 24","some 27")
    reader=reader.replace("rows.length = 24","rows.length = 27")
    ledger=rebase.ledger(doc).replace("receive","readNested")
    ledger=ledger.replace("def tree : J",reader+"def tree : J")
    bounds=(nested.HERE/"LoanRebaseBound.lean").read_text()
    bounds=(bounds.replace("i < 24","i < 27").replace("replicate 24 ","replicate 27 ")
            .replace("replicate 14 ","replicate 17 ").replace("receive m","readNested m"))
    goals_proof,_=rebase.tail_goals(doc,goals)
    for i in (18,19):
        name=f"Goal{i}"
        module="LoanRebase"+name
        code=goals_proof[module]
        start=code.index(f"theorem hash{name}")
        end=code.index(f"theorem checked{name}")
        split=rebase.link.split(name,"goal",goals[i-1]["digest"],68,halfway=GOAL_MID)
        goals_proof[module]=code[:start]+split+code[end:]
    cuts=[*rebase.CORE_MIDS[:2],LAST]
    result={**rebase.hashes(folder,ofuda_mid=OFUDA,core_mids=cuts),**rebase.tags(doc),
            **goals_proof,"LoanRebaseLedger":ledger,
            "LoanRebaseInputs":rebase.input_proofs(folder,goals),"LoanRebaseBound":bounds}
    return {key.replace("LoanRebase","LoanNested"):specialize(v) for key,v in result.items()}


def compose(bundle,combined,folder,observed):
    prior,core,_,_ = nested.inputs(bundle,combined,folder)
    support,new,_,_ = claims.project(bundle,folder,observed)
    base=machine.parents(bundle)
    base["LoanRebaseChain"]=(nested.HERE/"LoanRebaseChain.lean").read_text()
    for group in (prior,core,support):
        check(all(n not in base or base[n]==v for n,v in group.items()),"parent collision")
        base.update(group)
    more=modules(folder)
    sources={**new,**more}
    sources["LoanNestedFinal"]=(nested.HERE/"LoanNestedFinal.lean").read_text()
    check(not sources.keys() & base.keys(),"duplicate proof name")
    closure=machine.closure({**base,**sources},["LoanNestedFinal"])
    check(sources.keys()<=closure.keys(),"missing receipt proof")
    deps={k:v for k,v in closure.items() if k not in sources}
    names=[NS+"."+k for k in ["bound","readManifest","position","ofudaBytes","hashOfuda","hashCore",
                               "baseFromStatements","baseFromReceipts","named","recomputed",
                               "all_statements","same_core","closed_release","execution"]]
    names.extend(NS+".tag"+str(i) for i in range(1,28))
    names.extend(claims.weights.NS+".run"+str(i) for i in range(17,28))
    audit=machine.scalar.verified.theorem_audit(list(sources),names,["LoanNestedFinal"])
    return deps,sources,audit


ALTERED = [1,16,17,18,19,27]


def negative(tree):
    """Require a type error specifically at the application of the original proof."""
    raw=(nested.HERE/"LoanNestedFinal.lean").read_text()
    source=raw[raw.index("namespace "):raw.index("theorem all_statements")]
    header="import LoanNestedFinal\n"+source.replace("publishedNestedClaims","changedClaims")
    for pos in ALTERED:
        code=header.replace("  unless source.length",f'  let source := source.set {pos-1} ("same","False")\n  unless source.length')
        code += f"theorem changed : changedClaims := all_statements\nend {NS}\n"
        env=dict(os.environ,LEAN_PATH=str(tree),LEAN_NUM_THREADS="1")
        trial=subprocess.run(["lean","-j1","-s131072","-M6800","--stdin"],input=code,
                             text=True,cwd=tree,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        check(trial.returncode==1 and trial.stdout.count("error")==1 and
              "Type mismatch" in trial.stdout and "all_statements" in trial.stdout,
              "wrong alteration verdict "+trial.stdout[:400])
        print("Refused false claim",pos,flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("bundle","combined","nested","observed"):
        p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--trusted",type=Path,action="append",default=[])
    p.add_argument("--jobs",type=int,choices=(1,2),default=1)
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument("--work",type=Path)
    group.add_argument("--archive",type=Path)
    args=p.parse_args()
    deps,sources,audit=compose(args.bundle,args.combined,args.nested,args.observed)
    info=dict(deps=machine.digests(deps),new=machine.digests(sources),
              audit=claims.digest(audit.encode()),release=nested.ARCHIVE)
    if args.archive:
        raw=(args.archive/"report.json").read_bytes()
        check(claims.digest(raw)==PIN and json.loads(raw)["inputs"]==info and
              json.loads(raw)["refused"]==ALTERED,"wrong binding report")
        print("Matched 27 goal, evidence, manifest and execution proof inputs. No Lean execution.")
        return
    root=args.work.resolve()
    root.mkdir()
    if args.trusted:
        machine.load_dependencies(root,args.trusted,deps)
        print("Trusting",len(deps),"source-matched parent objects.",flush=True)
    else:
        machine.replay(root,deps,args.jobs)
    logs=machine.replay(root,sources,args.jobs)
    seal(root,info,logs,audit,len(deps) if args.trusted else 0)


def seal(root,info,logs,audit,trusted):
    checks=machine.execute(root,["--stdin"],audit)
    check(len(checks)==1 and checks[0].startswith("Audited "),"missing assumption audit")
    negative(root)
    raw=machine.scalar.canonical(dict(refused=ALTERED,inputs=info,logs=logs,assumptions=checks,trusted=trusted))
    (root/"report.json").write_bytes(raw)
    print(*checks,claims.digest(raw))


if __name__=="__main__":
    main()

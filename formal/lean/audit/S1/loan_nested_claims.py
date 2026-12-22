"""Derive the exact nested release propositions independently of the scalar search."""
import argparse
import gzip
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import loan_weights as weights
import loan_nested as nested

check, machine, digest = nested.check,nested.machine,nested.digest
obs, rebase = weights.obs,weights.rebase
NS = rebase.NS+".Second"
MATH = "Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.NestedReceipt"
PIN = "9f5384e37668fe5b0cacbbbd3185ae1afe6ea1eefd6f22cec931e74adc9f650b"


def direct(folder):
    nested.validate(folder)
    goals=json.loads((folder/"inventory.json").read_bytes())["goals"][16:]
    result="""import BorrowCertIndex1
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.NestedReceipt
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 65536
"""
    for i,goal in enumerate(goals,17):
        args=[*goal["binders"],*("h"+str(j+1) for j in range(len(goal["hyps"])))]
        flag = ""
        if i in range(18,26):
            flag="  rw [h14] at h15\n  simp at h15\n"
        result += f"""
def goal{i} : Prop := {goal['statement']}
theorem proves{i} : goal{i} := by
  unfold goal{i}
  intro {' '.join(args)}
{flag}  omega
"""
    result+="\ndef suffix := "+" ∧ ".join(f"goal{i}" for i in range(17,28))+"\n"
    result+="theorem arithmetic : suffix := ⟨"+",".join(f"proves{i}" for i in range(17,28))+"⟩\n"
    return result+"""
#print axioms arithmetic
end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.NestedReceipt
"""


def scalar(folder, doc, goals, data):
    text = weights.header("LoanWeightsSound","LoanNestedSuffix").replace("open "+rebase.NS,
                                                                       "open "+NS)
    text=text.replace(" Makoto.S1.CoreVC.Native.Example","")
    entries=[]
    for j,(goal,t,entry) in enumerate(zip(goals[16:],data,doc["obligations"][16:],strict=True),17):
        cert=dict(id=goal["id"],base=doc["base"],goal=goal["digest"])
        key=obs.identity.file_key(entry["evidence"])
        raw=(folder/"arith.evidence"/key).read_bytes()
        check(t["expected"]==dict(cert,profile="makoto-linear/3") and
              obs.canonical(dict(cert,weights=t["weights"],translation="direct",
                                 profile=obs.identity.PROFILE_4))==raw,"wrong evidence or observation")
        check(t["id"]==goal["id"] and t["digest"]==goal["digest"] and t["selector"]=="direct"
              and t["statement"]==goal["statement"] and
              t["definitions"]==(folder/"definitions.txt").read_text(),"wrong published goal")
        dag,=t["dags"]
        columns=len(goal["binders"])
        expected=[[k,c if type(c) is str else "List MakotoPkg.m_main.T_Pair"]
                  for k,c in zip(goal["binders"],goal["carriers"],strict=True)]
        actual=t["goal"]
        omitted={38,39,40} if j in (18,19) else set()
        check(actual["binders"]==expected and actual["statement"]==t["statement"]
              and t["statement"].endswith(actual["claim"])
              and len(actual["hyps"])==len(goal["hyps"])
              and all(h in t["statement"] for h in actual["hyps"])
              and dag["goal"]==actual and dag["branches"]==t["branches"]
              and dag["included"]==["∀" not in h and i not in omitted
                                    for i,h in enumerate(actual["hyps"],1)]
              and dag["columns"]==list(range(columns)),"wrong direct observation")
        signed=[]
        for matrix,ws,call in zip(t["branches"],t["weights"],t["calls"],strict=True):
            rows=[[obs.mixed.dag.integer(x) for x in r] for r in matrix]
            check(len(rows)==len(ws) and all(len(r)==columns+1 for r in rows) and
                  all(type(w) is int and 0<=w<2**63 for w in ws) and
                  obs.mixed.core.matrix(rows,ws)[0]==call,"wrong host call")
            signed.append(rows)
        host=", ".join(f".invoke {c['cells']} {c['weights']} {c['columns']}" for c in t["calls"])
        entries.append(dict(id=t["id"],columns=columns,rows=list(map(len,signed))))
        text+=f"""
def observed{j} : Signed := {signed}
def sent{j} : Prepared := some ({columns}, Prefix.concrete observed{j})
theorem host{j} : issued sent{j} scalar{j}.weights = some [{host}] := by decide +kernel
theorem run{j} : Makoto.S1.CoreVC.Native.ShortWire.verify 8192 sent{j} scalar{j}.weights = some () := by decide +kernel
"""
    return text+"end "+weights.NS+"\n", entries


def project(bundle,folder,observed):
    traces=weights.read(observed)
    rows,doc,report=rebase.compare(folder,bundle/"ownership",traces[:16],validator=nested.validate)
    goals=obs.read(folder/"inventory.json")["goals"]
    check(all(t["kernel"]==traces[0]["kernel"] for t in traces),"different kernel")
    lower,names=rebase.file_proofs(rows,doc)
    upper=rebase.suffix_files(folder,doc,goals,total=27)
    code,report["scalar"]=scalar(folder,doc,goals,traces[16:])
    report["observed"]=digest(observed.read_bytes())
    new={"LoanNestedFiles":lower.replace(rebase.NS,NS),
         "LoanNestedSuffix":upper.replace(rebase.NS,NS).replace("import LoanRebaseFiles",
                                                               "import LoanNestedFiles"),
         "LoanNestedClaims":direct(folder),
         "LoanNestedReplay":code}
    prior=machine.parents(bundle)
    extra={n:(nested.HERE/(n+".lean")).read_text() for n in
           ["LoanRebase","LoanWeights","LoanWeightsSound","LoanCounterGoals"]}
    all_sources={**prior,**extra,**new}
    closure=machine.closure(all_sources,new.keys())
    parents={k:v for k,v in closure.items() if k not in new}
    targets=[NS+"."+name for name in names+["encoded","decoded"]]+[MATH+".arithmetic"]
    targets+=[weights.NS+"."+name+str(i) for name in ["host","run"] for i in range(17,28)]
    audit=machine.scalar.verified.theorem_audit(list(new),targets,["LoanNestedReplay","LoanNestedClaims"])
    info=dict(production=report,prior=machine.digests(parents),modules=machine.digests(new),
              audit=digest(audit.encode()))
    return parents,new,audit,info


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("bundle","nested","observed"):
        p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--harness",type=Path)
    p.add_argument("--trusted",type=Path,action="append",default=[])
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    args=p.parse_args()
    if args.harness:
        check(args.out,"use a fresh output directory with the observer")
        folder=args.nested.resolve()
        tool=args.harness.resolve()
        traces=rebase.observe(folder,tool)+weights.observe(folder,tool)
        with args.observed.open("xb") as f:
            f.write(gzip.compress(obs.canonical(traces),mtime=0))
    parents,proofs,audit,info=project(args.bundle,args.nested,args.observed)
    if args.archive:
        raw=(args.archive/"report.json").read_bytes()
        check(digest(raw)==PIN and json.loads(raw)["inputs"]==info,"different receipt proofs")
        print("Matched 27 typed receipts, host calls and original claims. No Lean execution.")
        return
    with TemporaryDirectory(prefix="loan-claims-") as tmp:
        work=Path(tmp).resolve()
        if args.trusted:
            machine.load_dependencies(work,args.trusted,parents)
            print("Trusting",len(parents),"source-matched parent objects.",flush=True)
        else:
            machine.replay(work,parents,1)
        logs=machine.replay(work,proofs,1)
        checks=machine.execute(work,["--stdin"],audit)
        check(len(checks)==1 and checks[0].startswith("Audited "),"missing assumption audit")
    args.out.mkdir()
    raw=machine.scalar.canonical(dict(inputs=info,logs=logs,assumptions=checks,
                                     trusted=len(parents) if args.trusted else 0))
    (args.out/"report.json").write_bytes(raw)
    print(*checks,digest(raw))


if __name__=="__main__":
    main()

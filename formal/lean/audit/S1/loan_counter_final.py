"""Reconstruct the proof for both groups of a single 24-receipt release."""
import argparse
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import loan_counter_goals as claims
import loan_counter_literal as literal
import loan_counter_loop as loop
import loan_counter_rebase as rebase
import loan_weights as weights

counter, machine, check = weights.counter, weights.machine, weights.check
HERE = Path(__file__).resolve().parent
SEQUENCE = "Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined."
DIRECT = "Makoto.S1.Loans.Nested.Borrow.Joint.Combined."
LITERAL = "Makoto.S1.Bridge.LoanGoals.Literal."
LAST = ["LoanCounterLiteral","LoanCounterRelease","LoanCounterExecution","LoanCounterFinal"]
PIN = "ce59966b4c3cfd8e1010508383a620ff5d53ca94fdc305e2b27fdfa9e58b2036"


def dependency_check():
    """Check the execution proof independently of the old scalar release verdicts."""
    targets = [DIRECT+"from_files", SEQUENCE+"published"]
    required = [DIRECT+"from_files", SEQUENCE+"closed", SEQUENCE+"issued",
                weights.NS+".safe",weights.NS+".witness",LITERAL+"from_receipts"]
    required += [SEQUENCE+f"decoded{i}" for i in range(17,25)]
    excluded = ["Makoto.S1.CoreVC.Native.Example.CheckedMixed."+n for n in ("replayed","entire")]
    excluded += ["Makoto.S1.Bridge.LoanGoals.arithmetic",DIRECT+"count_result"]
    names = lambda keys: ", ".join("`"+k for k in keys)
    return """
set_option maxHeartbeats 150000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut seen : NameSet := {}
  let mut pending := #[TARGETS]
  repeat
    let some n := pending.back? | break
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some decl := env.find? n | throwError "missing declaration {n}"
    for dep in decl.getUsedConstantsAsSet do
      unless seen.contains dep do pending := pending.push dep
  for n in #[NEEDED] do
    unless seen.contains n do throwError "missing receipt dependency {n}"
  for n in #[FORBIDDEN] do
    if seen.contains n then throwError "unrelated release verdict {n}"
""".replace("TARGETS",names(targets)).replace("NEEDED",names(required)).replace("FORBIDDEN",names(excluded))


def projection(bundle, folder, first, last):
    counter.validate(folder)
    raw = machine.parents(bundle)
    selected = machine.closure(raw, ("CoreVCMixedCaller","BorrowCertLinked","AxiomCheck"))
    extra = machine.extension(selected,folder)[0]
    goals = claims.source(bundle,folder)[0]
    sub = dict(LoanCounterClaims=goals,LoanCounterGoals=(HERE/"LoanCounterGoals.lean").read_text())
    loans = rebase.extension(folder,bundle/"ownership",weights.read(first))[0]
    scalar = weights.extension(bundle,folder,weights.read(last))[0]
    direct = {n:(HERE/(n+".lean")).read_text() for n in loop.MODULES}
    final = {n:(HERE/(n+".lean")).read_text() for n in LAST[1:]}
    final[LAST[0]]=literal.generate(folder)
    merged = {}
    for group in (raw,extra,sub,loans,scalar,direct,final):
        check(not merged.keys() & group.keys(),"ambiguous module name")
        merged.update(group)
    all_modules = machine.closure(merged, [LAST[-1]])
    parents = {k:v for k,v in all_modules.items() if k not in final}
    required = [SEQUENCE+n for n in ("published","all_statements","verified","same_program")]
    required += [DIRECT+n for n in ("checked_program","from_files")]
    required += [LITERAL+"from_receipts",*(LITERAL+f"holds{n}" for n in range(17,25))]
    audit = machine.scalar.verified.theorem_audit(LAST,required,[LAST[-1]]) + dependency_check()
    return parents,final,audit


def negative(tree):
    """Check that a wrong text in either group fails when elaborated as the proof type."""
    for index in (0,15,16,23):
        bad = f"""import LoanCounterFinal
namespace {SEQUENCE[:-1]}
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
elab "differentInventory" : term => parsePublished (source.set {index} ("same","False"))
theorem changed : differentInventory := published
end {SEQUENCE[:-1]}
"""
        env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
        trial = subprocess.run(["lean","-j1","-s131072","-M6800","--stdin"],
                               cwd=tree,env=env,input=bad,text=True,stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
        check(trial.returncode == 1 and trial.stdout.count("error") == 1 and
              "Type mismatch" in trial.stdout and "published" in trial.stdout,
              "unexpected alteration result "+trial.stdout[:270])
    return [1,16,17,24]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("bundle","combined","rebase","weights"):
        p.add_argument("--"+key,required=True,type=Path)
    p.add_argument("--trusted",type=Path,action="append",default=[],
                   help="reuse previously checked dependencies with identical regenerated sources")
    p.add_argument("--jobs",type=int,choices=(1,2),default=1)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    args=p.parse_args()
    prior,final,audit = projection(args.bundle,args.combined,args.rebase,args.weights)
    info = dict(prior=machine.digests(prior),final=machine.digests(final),
                audit=counter.digest(audit.encode()),release=counter.ARCHIVE)
    if args.archive:
        raw = (args.archive/"report.json").read_bytes()
        check(counter.digest(raw)==PIN,"different combined proof report")
        check(json.loads(raw)["inputs"]==info and
              (args.archive/(LAST[0]+".lean")).read_text()==final[LAST[0]],"changed combined proof")
        print("Matched the combined proof and authenticated inputs. No Lean execution.")
        return
    with TemporaryDirectory(prefix="loan-final-") as tmp:
        work=Path(tmp).resolve()
        if args.trusted:
            machine.load_dependencies(work,args.trusted,prior)
            print("Trusting",len(prior),"source-matched parent objects.",flush=True)
        else:
            machine.replay(work,prior,args.jobs)
        logs=machine.replay(work,final,args.jobs)
        checks=machine.execute(work,["--stdin"],audit)
        check(len(checks)==1 and checks[0].startswith("Audited "),"missing assumption check")
        refused=negative(work)
    report=machine.scalar.canonical(dict(inputs=info,logs=logs,checks=checks,refused=refused,
                                  trusted=len(prior) if args.trusted else 0))
    args.out.mkdir()
    (args.out/"report.json").write_bytes(report)
    (args.out/(LAST[0]+".lean")).write_text(final[LAST[0]])
    print(*checks,counter.digest(report))


if __name__=="__main__":
    main()

"""Connect the pinned aggregate release's raw rule-2 terms to the Count proof."""
import argparse
import json
from pathlib import Path
import tempfile

import core_vc
import flow_terms
import loan_counter as counter
import loan_machine as machine

check = counter.require
HERE = Path(__file__).resolve().parent


def free(term):
    if not isinstance(term, list):
        return set()
    if term[0] == "var":
        check(len(term) == 2 and type(term[1]) is int and term[1] >= 0, "invalid variable")
        return {term[1]}
    return set().union(*(free(child) for child in term))


def expand(g):
    decls, slots, other = [], [], set()
    for i,(name,c) in enumerate(zip(g["binders"],g["carriers"],strict=True)):
        if isinstance(c,str):
            slots.append(i)
            sort = "some "+flow_terms.CARRIERS[c]
        else:
            check(c == ["list",["named","main","Pair"]], "unexpected aggregate carrier")
            sort = "none"
            other.add(i)
        decls.append(f"({flow_terms.quote(name)}, {sort})")
    hs = []
    for t in g["hyps"]:
        if free(t) & other:
            hs.append("none")
        else:
            hs.append("some "+core_vc.term(t,len(decls)))
    check(free(g["claim"]) <= set(slots), "claim needs aggregate semantics")
    claim = core_vc.term(g["claim"],len(decls))
    goal = [flow_terms.quote(g["id"]), flow_terms.quote(g["class"]),
            flow_terms.items(decls), flow_terms.items(hs), claim]
    return "(⟨"+", ".join(goal)+"⟩, "+str(slots)+")", len(hs)-hs.count("none"), hs.count("none")


def source(bundle, folder):
    counter.validate(folder)
    goals = json.loads((folder/"inventory.json").read_bytes())["goals"]
    first = json.loads((bundle/"ownership/s1/nested-indices/Index1.inventory.json").read_bytes())["goals"]
    check(len(first) == 16 and first == goals[:16], "changed borrower obligation")
    old = json.loads((bundle/"mixed/Count/inventory.json").read_bytes())["goals"]
    check(len(old) == 8, "unexpected scalar input")
    part, kept, omitted = zip(*(expand(g) for g in goals[16:]),strict=True)
    text = """import LoanCounterGoals
import CoreVCMixedAuthenticated

namespace Makoto.S1.Bridge.LoanGoals
open CoreVC.Native CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def originalGoals : List Goal := """+flow_terms.items(map(core_vc.goal, old))+"""

def combined : List (Expanded × List Nat) := [
  """+",\n  ".join(part)+"""]

theorem related : transfers observed.goals combined = true := by decide +kernel

theorem arithmetic : ∀ item ∈ combined, Valid item.1 :=
  sound related (all_valid (Verify.complete_list replayed).2)

theorem sameSource : observed.goals = originalGoals := by decide +kernel

def tamper (f : Expanded → Expanded) (p : List Nat → List Nat) :=
  match combined with
  | [] => []
  | (a,is)::rest => (f a,p is)::rest

theorem controls :
    transfers observed.goals (tamper (fun a => {a with claim := .truth false}) id) = false ∧
    transfers observed.goals (tamper (fun a => {a with hyps := a.hyps.tail}) id) = false ∧
    transfers observed.goals (tamper (fun a => {a with binders := a.binders.reverse}) id) = false ∧
    transfers observed.goals (tamper id (fun _ => [0,1,2])) = false ∧
    transfers observed.goals (tamper id (fun _ => [0,2,2])) = false ∧
    transfers observed.goals (tamper (fun a => {a with id := "other"}) id) = false ∧
    transfers observed.goals combined.reverse = false := by decide +kernel

#print axioms arithmetic
#print axioms related
#print axioms sameSource
#print axioms controls
end Makoto.S1.Bridge.LoanGoals
"""
    return text, dict(borrowed=len(first), arithmetic=len(old), retained=sum(kept),
                      dropped=sum(omitted), controls=7)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle",required=True,type=Path)
    p.add_argument("--combined",required=True,type=Path)
    p.add_argument("--trusted",action="append",default=[],type=Path,
                   help="reuse local objects only with identical dependency sources")
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--out",type=Path,required=True)
    args = p.parse_args()
    text, counts = source(args.bundle,args.combined)
    inputs = machine.closure(machine.parents(args.bundle), ["CoreVCMixedAuthenticated"])
    extra = {"LoanCounterGoals":(HERE/"LoanCounterGoals.lean").read_text(), "LoanCounterClaims":text}
    with tempfile.TemporaryDirectory(prefix="counter-claims-") as tmp:
        work = Path(tmp).resolve()
        if args.trusted:
            machine.load_dependencies(work,args.trusted,inputs)
            print(f"Trusting {len(inputs)} source-matched local objects.")
        logs = machine.replay(work,extra if args.trusted else {**inputs,**extra},args.jobs)
    results = {k:logs[k] for k in extra}
    lines = [row for rows in results.values() for row in rows]
    check(len(lines) == 6 and all(s.endswith("does not depend on any axioms") or "depends on axioms" in s and set(
        s.split("[",1)[-1].removesuffix("]").split(", ")) <= {"propext","Classical.choice","Quot.sound"}
        for s in lines), "unexpected assumptions")
    report = dict(**counts, trusted=len(inputs) if args.trusted else 0,
                  modules=machine.digests({**inputs,**extra}), reports=results)
    args.out.mkdir()
    (args.out/"LoanCounterClaims.lean").write_text(text)
    (args.out/"report.json").write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
    print(counts)


if __name__ == "__main__":
    main()

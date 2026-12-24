"""Use the observed nonzero rows to prove the published nested scalar statements."""
import argparse
import json
from pathlib import Path

import loan_nested_flow as flow
from loan_nested_binding import claims

check, machine, digest = flow.check, flow.machine, flow.digest
NS=claims.weights.NS+".Sparse"
# Each positive row is justified by one original premise number, a
# resolved Boolean guard (G), or one counterexample inequality (F).
ORIGINS={
    17:[[6,8,"F"],[6,8,"F"]],
    19:[["F",19,21,22]],
    21:[[12,"F"],[1,13,"G","F"]],
    22:[[13,19,21,22,24,26,"F"]]*2,
    24:[["F",19,21,22]],
    25:[[13,"G","F"],[11,13,"F"]],
    26:[[3,"F"],[1,"F"]],
}
FAIL={
    17:["x0_total + x0_left < x0_n","x0_total + x0_left > x0_n"],
    19:["x1_left ≤ x2_left"],
    21:["x1_total + 1 < 0","65535 < x1_total + 1"],
    22:["x2_total + x2_left < x0_n","x2_total + x2_left > x0_n"],
    24:["x1_left ≤ x2_left"],
    25:["x1_total < x0_n","x1_total > x0_n"],
    26:["x0_x - 1 < 0","255 < x0_x - 1"],
}
DIRECT={18:"exact h29",20:"rw [h14] at h15; exact of_decide_eq_true h15",
        23:"exact h29",27:"exact h7"}


def proof(i,trace):
    goal=trace["goal"]
    slots=goal["binders"]
    n=len(slots)
    args=" ".join(k for k,t in slots if t=="Int")
    assignment="["+",".join(k if t=="Int" else "0" for k,t in slots)+"]"
    rows,weights=[],[]
    for matrix,ws in zip(trace["branches"],trace["weights"],strict=True):
        rows.append([[int(x) for x in row] for row,w in zip(matrix,ws,strict=True) if w])
        weights.append([w for w in ws if w])
    text=f"""import LoanNestedSparse
import LoanNestedClaims
namespace {NS}
open NativeProof EvidenceReplay Makoto.S1.CoreVC.Native
open {claims.NS} {claims.MATH}
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 40000000

def support{i} : Signed := {rows}
def active{i} : List Weights := {weights}
theorem sent_again{i} :
    issued (some ({n},Prefix.concrete support{i})) active{i} = issued sent{i} scalar{i}.weights := by
  rw [host{i}]
  decide +kernel

theorem excludes{i} (xs : List Int) (count : xs.length = {n}) :
    TranslateRoots.Refutes xs (Prefix.concrete support{i}) :=
  refutes Makoto.S1.CoreVC.Native.Example.kernel run{i} sent_again{i} (by decide +kernel) xs count

"""
    steps=[]
    if i in DIRECT:
        check(rows==[[[-1]+n*[0]]] and weights==[[1]],"wrong constant precheck")
    else:
        check(len(rows)==len(ORIGINS[i]),"branch count")
        for j,(matrix,indices) in enumerate(zip(rows,ORIGINS[i],strict=True)):
            apply=[]
            for k,(row,origin) in enumerate(zip(matrix,indices,strict=True)):
                title=f"justifies{i}_{j}_{k}"
                if origin=="F":
                    premise,term=FAIL[i][j],"fail"
                elif origin=="G":
                    premise,term=("x1_left ≤ 0" if i==25 else "x1_left > 0"),"tested"
                else:
                    premise,term=goal["hyps"][origin-1],"h"+str(origin)
                check(all(t=="Int" or c==0 for (_,t),c in zip(slots,row[1:],strict=True)),
                      "non-scalar in active support")
                text+=f"""theorem {title} ({args} : Int) (evidence : {premise}) :
    0 ≤ value (Prefix.rowOf {row}) {assignment} := by
  simp [value,dot,Prefix.rowOf]
  omega

"""
                apply.append(f"({title} {args} {term})")
            tactic="Int.lt_of_not_ge" if i in (19,24) else "Int.le_of_not_gt"
            proofs="empty"
            for a in reversed(apply):
                proofs=f"cons {a} ({proofs})"
            membership="by exact List.mem_cons_self" if j==0 else "by exact List.mem_cons_of_mem _ List.mem_cons_self"
            steps.append(f"""  · apply {tactic}
    intro fail
    apply rejected (List.map Prefix.rowOf {matrix}) ({membership})
    exact {proofs}""")
    intro=" ".join([*(k for k,t in slots),*("h"+str(j+1) for j in range(len(goal["hyps"])))])
    text+=f"""theorem valid{i} : goal{i} := by
  unfold goal{i}
  intro {intro}
"""
    if i in DIRECT:
        text+="  "+DIRECT[i]+"\n"
    else:
        if i==21:
            text+="  rw [h14] at h15\n  have tested := of_decide_eq_true h15\n"
        if i==25:
            text+="  rw [h14] at h15\n  have tested : x1_left ≤ 0 := by simpa using h15\n"
        text+=f"  have rejected := excludes{i} {assignment} rfl\n"
        if i in (17,22,25):
            text+="  apply Int.le_antisymm\n"
            steps.reverse()
        elif i in (19,24):
            text+="  constructor\n  · exact h11.1\n"
        else:
            text+="  constructor\n"
        text+="\n".join(steps)+"\n"
    return text+f"""
#print axioms sent_again{i}
#print axioms excludes{i}
#print axioms valid{i}
end {NS}
"""


PIN = "44b2ce4bd3ca04479a01c09e1ac96fcc4b5ab55ae80d8b8690e67b439846af0c"


def walk(joined=False):
    """Check dependencies of the execution result before adjoining recorded receipts."""
    old=[claims.MATH+".proves"+str(i) for i in range(17,28)]
    old.extend([claims.MATH+".arithmetic",claims.NS+".execution",claims.NS+".closed_release",
                claims.nested.control.STRUCTURED+"Nested.nested_valid"])
    used=[NS+"."+k for k in ("refutes","passed","exact_suffix")]
    used.extend(NS+".valid"+str(i) for i in range(17,28))
    for i in ORIGINS:
        used.extend([NS+".sent_again"+str(i),claims.weights.NS+".run"+str(i)])
    used.extend([claims.nested.control.STRUCTURED+"Nested.Steps.iteration",
                 claims.nested.control.STRUCTURED+"Nested.Steps.substitution",
                 "NativeProof.MixedReceipt.accepted","NativeProof.DirectAffineGoal.accepted_refutes"])
    names=lambda entries:",".join("`"+entry for entry in entries)
    contracts=claims.nested.control.STRUCTURED+"Nested.Contracts."
    used.extend([contracts+"count_spec",contracts+"count_ensured",NS+".checked_execution"])
    if joined:
        used.extend(contracts+k for k in ["nested_post","helper_safe","step_spec","step_post",
                                         "helper_at_guard","back_edge","invariants"])
        used.append("Makoto.S1.Loans.Nested.Borrow.Lengths.Use.viaObligations")
        used.extend(claims.weights.NS+".run"+str(i) for i in DIRECT)
    return """import Lean
import LoanNestedPackage
open Lean
set_option maxHeartbeats 200000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let forbidden := #[FORBIDDEN]
  let needed := #[NEEDED]
  let mut found : NameSet := {}
  let mut queue := [`POST]
  let mut n := 0
  for _ in [:1000000] do
    let head :: rest := queue | break
    queue := rest
    if found.contains head then continue
    let some entry := env.find? head | throwError "absent declaration {head}"
    found := found.insert head
    n := n + 1
    for item in entry.getUsedConstantsAsSet do
      unless found.contains item do queue := item :: queue
  unless queue.isEmpty do throwError "dependency budget exhausted"
  for target in forbidden do
    unless env.contains target do throwError "missing control {target}"
    if found.contains target then throwError "forbidden alternative {target}"
  for target in needed do
    unless found.contains target do throwError "missing dependency {target}"
  logInfo m!"Visited {n} declarations. Required {needed.size}, excluded {forbidden.size}."
""".replace("`POST", "`"+contracts+("all_inputs" if joined else "nested_post")).replace("FORBIDDEN",names(old)).replace("NEEDED",names(used))


def compose(bundle,root):
    old,more,_=flow.proof_inputs(bundle,root)
    parents=old|more
    traces=claims.weights.read(root/"nested-observed.json.gz")
    inputs={f"LoanActive{i}":proof(i,traces[i-1]) for i in range(17,28)}
    for name in ("LoanNestedSparse","LoanNestedEvidence","LoanNestedContracts","LoanNestedPost","LoanNestedPackage"):
        inputs[name]=(machine.HERE/(name+".lean")).read_text()
    check(not inputs.keys() & parents.keys(),"shadowed source")
    linked=machine.closure(parents|inputs,["LoanNestedPackage"])
    check(linked==parents|inputs,"unaccounted input")
    goals=["refutes","passed","exact_suffix","checked_execution","verified",
           "wrong_column","wrong_sign","dropped_branch","changed_weight"]
    goals.extend(k+str(i) for i in range(17,28) for k in ("valid","sent_again","excludes"))
    names=[NS+"."+k for k in goals]
    names.extend(claims.nested.control.STRUCTURED+"Nested.Contracts."+k for k in
                 ("count_spec","plain_spec","step_spec","plain_step_spec","invariants",
                  "nested_post","plain_post","step_post","back_edge","helper_at_guard","all_inputs"))
    audit=machine.scalar.verified.theorem_audit(sorted(inputs),names,["LoanNestedPackage"])
    return parents,inputs,audit,[walk(),walk(True)]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle",type=Path,required=True)
    p.add_argument("--dispatch",type=Path,required=True)
    p.add_argument("--checked",type=Path,help="reuse the locally checked flow proof directory")
    p.add_argument("--jobs",type=int,choices=(1,2),default=1)
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument("--work",type=Path)
    group.add_argument("--archive",type=Path)
    opts=p.parse_args()
    prior,sources,audit,sweep=compose(opts.bundle.resolve(),opts.dispatch.resolve())
    print("Parent modules",len(prior),"additional",len(sources),flush=True)
    info=dict(prior=machine.digests(prior),extension=machine.digests(sources),
              audit=digest(audit.encode()),sweep=[digest(rule.encode()) for rule in sweep],release=flow.nested.ARCHIVE)
    if opts.archive:
        check(not opts.checked,"offline audit uses no objects")
        raw=(opts.archive/"report.json").read_bytes()
        check(digest(raw)==PIN and json.loads(raw)["inputs"]==info,"different evidence replay")
        print("Matched all 16 calls, sparse matrices and proof inputs. No Lean execution.")
        return
    tree=opts.work.resolve()
    tree.mkdir()
    if opts.checked:
        machine.load_dependencies(tree,[opts.checked],prior)
    else:
        machine.replay(tree,prior,opts.jobs)
    logs=machine.replay(tree,sources,opts.jobs)
    tests=machine.execute(tree,["--stdin"],audit)
    deps=[line for rule in sweep for line in machine.execute(tree,["--stdin"],rule)]
    check(len(tests)==1 and len(deps)==2 and tests[0].startswith("Audited ") and
          all(x.startswith("Visited ") for x in deps),"missing audit output")
    raw=flow.canonical(dict(inputs=info,reports=logs,axioms=tests,closure=deps))
    (tree/"report.json").write_bytes(raw)
    print(*tests,*deps,digest(raw))


if __name__=="__main__":
    main()

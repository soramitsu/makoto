import OpenLoansTransfer

/-! Totality, contracts and nested transfers hold uniformly, without
hypotheses about particular calls or witnesses. The unit entry is an
ordinary decoded procedure with no parameters and a real initial frame. -/
namespace Makoto.S1.Mutable.OpenLoans
open Bridge Emit Owned
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {ds : Table} {p : Schema.Program} {inv : Inventory}

def Main (p : Schema.Program) (ds : Table) :=
  ∃ i raw f, p.entry = some i ∧ p.fns[i]? = some raw ∧ ds[i]? = some (.proc f) ∧
    unit raw f = true ∧ Admitted ds i (initial []) ∧
    Terminates (program ds) (block i f) (initial []) ∧
    ∃ t v g, Run (program ds) (block i f) (initial []) t (.ret v) g ∧ g ∧ post f (initial []) t v

def Nested (ds : Table) :=
  ∀ root input, Admitted ds root input → ∀ id old, Stack ds root input id old →
    Admitted ds id old ∧
    ((id,old) = (root,input) ∨ Relation.TransGen (program ds).order.less (id,old) (root,input)) ∧
    ∀ f, ds[id]? = some (.proc f) → ∀ c s, At ds id f old c s →
      Ready ds id f old c s ∧ ∃ g, Transfer ds id f old c s g

structure Verified (p : Schema.Program) (ds : Table) : Prop where
  decoded : decode p = some ds
  rows : Rows p ds
  statements : Source p ds
  correct : Correct (program ds)
  main : Main p ds
  calls : Nested ds

theorem fromGoals (read : decode p = some ds)
    (matched : Matches ds inv) (valid : Valid inv.goals) : Verified p ds := by
  obtain ⟨_,rows,_,id,raw,f,e,pos,atFn,unit,pre,_⟩ := inspected read
  have lookup : (program ds).lookup id = function id f := by simp [program,atFn]
  have ok : Admitted ds id (initial []) := by rw [Admitted,lookup]; exact pre
  have checked := correct matched valid
  have run := checked.total id _ ok (total ds id)
  rw [lookup] at run
  refine ⟨read,rows,source rows,checked,⟨id,raw,f,e,pos,atFn,unit,ok,run⟩,?_⟩
  intro root s adm i t path
  exact ⟨entered matched valid adm path,descending matched valid adm path,
    fun _ found _ _ hit => transfer read matched valid adm path found hit⟩

theorem Verified.procedure (h : Verified p ds) {id : Nat} {f : Fn} {s : State}
    (found : ds[id]? = some (.proc f)) (ok : pre f.base s) :
    Terminates (program ds) (block id f) s ∧
    (∃ out v g, Run (program ds) (block id f) s out (.ret v) g ∧ g ∧ post f s out v) ∧
    ∀ out x g, Run (program ds) (block id f) s out x g →
      g ∧ (x = .cut ∨ ∃ v, x = .ret v ∧ post f s out v) := by
  have lookup : (program ds).lookup id = function id f := by simp [program,found]
  have adm : Admitted ds id s := by rw [Admitted,lookup]; exact ok
  have yes := h.correct.total id _ adm (total ds id)
  have all := h.correct.safe id _ adm
  rw [lookup] at yes all
  exact ⟨yes.1,yes.2,all⟩

theorem Verified.restore (h : Verified p ds) {id root : Nat} {f : Fn}
    {s input old : State} {c : Site} (adm : Admitted ds root input)
    (stack : Stack ds root input id old) (atFn : ds[id]? = some (.proc f))
    (path : At ds id f old c s) :
    ∃ t g out v, Runs ds id f (.atom c.step) s t .next ∧
      ds[c.callee]? = some (.proc g) ∧
      Runs ds c.callee g g.body (incoming c.args s) out (.ret v) ∧
      Returned c g s out v t ∧ Frame f old t := by
  obtain ⟨_,g,call⟩ := (h.calls root input adm id old stack).2.2 f atFn c s path
  obtain ⟨t,ran⟩ := call.call
  obtain ⟨out,v,⟨proof,child⟩,rfl⟩ := (call.exactReturn t).mp ran
  exact ⟨_,g,out,v,ran,call.target,⟨_,child⟩,(call.every out v proof child).2⟩

theorem Verified.original (h : Verified p ds) {id : Nat} {f : Fn} {c : Site} {old s : State}
    (found : ds[id]? = some (.proc f)) (hit : At ds id f old c s) :
    ∃ raw target, p.fns[id]? = some raw ∧ p.fns[c.callee]? = some target ∧
      Original raw c ∧ c.args.map Actual.mode = target.params.map Schema.Param.mode ∧
      p.entry ≠ some c.callee := by
  obtain ⟨raw,pos,_,_,all⟩ := h.statements _ _ found
  obtain ⟨diff,g,atG,_,allowed⟩ := linked h.decoded found (member hit)
  obtain ⟨target,index,_,params,_⟩ := h.statements _ _ atG
  exact ⟨raw,target,pos,index,all _ (member hit),(modes allowed).trans params,diff⟩

#print axioms Verified.original
#print axioms fromGoals
#print axioms Verified.procedure
#print axioms Verified.restore
end Makoto.S1.Mutable.OpenLoans

import CombinedBoundary

/-! Box arguments and loans cross a single call boundary. The source
    roots of moved boxes disappear before the result is installed.
    Exclusive roots are suspended and restored by the loan semantics. -/
namespace Makoto.S1.Linear.Combined
open Bridge Mutable
open Agreement (Agree mask)
open OpenBoxes (program)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

structure Boundary (ds : Linear.Table) (bs : Live) (j : Nat) (enter : State → State)
    (resume : State → State → Int → State) (u : Action) (s out : State) (v : Int)
    (l r : Makoto.S1.Frame) (child : Routine) : Prop where
  target : ds[j]? = some (.routine child)
  admitted : pre child.fn.base (enter s)
  agree : Agree bs (resume s out v) r
  evidence : ∃ id caller old, ∃ c : OpenLoans.Site, ∃ held dst,
    ds[id]? = some (.routine caller) ∧ bs = mask caller ∧ pre caller.fn.base old ∧
    c.callee = j ∧ enter = incoming c.args ∧ resume = outgoing c.args c.dst ∧
    OpenLoans.At (ds.map erase) id caller.fn old c s ∧
    OpenLoans.Transfer (ds.map erase) id caller.fn old c s child.fn ∧
    OpenLoans.Returned c child.fn s out v (resume s out v) ∧
    let moves := route bs c.args
    child.start = moves.map Prod.fst ∧
    u = .send (moves.map Prod.snd) dst ∧
    (moves.map Prod.snd).Nodup ∧
    (∀ k i, (k,i) ∈ moves → ∃ x, s i = some x ∧ l i = some (boxed x) ∧
      held i = none ∧ project child.start (enter s) k = some (boxed x)) ∧
    (∀ k i, (k,i) ∈ Owned.edits c.args → i ∉ bs ∧ k ∉ child.start) ∧
    (∀ i ∉ moves.map Prod.snd, held i = l i) ∧
    install held dst (boxed v) = some r

variable {ds : Linear.Table} {id : Nat} {caller : Routine} {old s out : State}
    {c : OpenLoans.Site} {v : Int} {h : Prop} {g : Fn} {u : Action}
    {l r : Makoto.S1.Frame}

theorem boundary (atFn : ds[id]? = some (.routine caller)) (adm : pre caller.fn.base old)
    (path : OpenLoans.At (ds.map erase) id caller.fn old c s)
    (loan : OpenLoans.Transfer (ds.map erase) id caller.fn old c s g)
    (cross : callEffect ds (mask caller) c.dst c.callee c.args u = true)
    (ran : Run (OpenBoxes.program ds) ((OpenBoxes.program ds).lookup c.callee).body
      (incoming c.args s) out (.ret v) h)
    (owner : applyAction l v u = some r) (agree : Agree (mask caller) s l) :
    ∃ child, Boundary ds (mask caller) c.callee (incoming c.args) (outgoing c.args c.dst)
      u s out v l r child := by
  obtain ⟨child,target,rfl⟩ := recover loan.target
  rw [OpenBoxes.lookup target] at ran
  obtain ⟨_,reply,_⟩ := loan.every out v h ran
  cases u with
  | drop | move => contradiction
  | send is dst =>
    simp only [callEffect,Bool.and_eq_true,beq_iff_eq] at cross
    obtain ⟨⟨⟨sep,landing⟩,wiring⟩,rfl⟩ := cross
    simp only [wired,target,beq_iff_eq] at wiring
    obtain ⟨⟨_,held⟩,sent,done⟩ := Option.bind_eq_some_iff.mp owner
    have remaining := (Agreement.taken agree sent).2
    obtain ⟨unique,moves,untouched⟩ := removed agree sent
    refine ⟨child,target,loan.admitted,restored remaining reply sep landing done,
      id,caller,old,c,held,dst,atFn,rfl,adm,rfl,rfl,rfl,path,loan,reply,wiring,rfl,
      unique,?_,?_,untouched,done⟩
    · intro k i m
      have a := (inRoute m).1
      have arg : k ∈ child.start := wiring.symm ▸ List.mem_map_of_mem (f := Prod.fst) m
      obtain ⟨owned,empty⟩ := moves i (List.mem_map_of_mem (f := Prod.snd) m)
      obtain ⟨_,x,eq,word⟩ := agree i _ owned
      refine ⟨x,word,owned.trans (congrArg some eq),empty,?_⟩
      simp [project,arg,loan.start,Bridge.actual,initial,argsOf,List.getElem?_map,a,
        Bridge.read,word]
    · intro k i edit
      refine ⟨by simpa using List.all_eq_true.mp sep (k,i) edit,?_⟩
      rw [wiring,List.mem_map]
      rintro ⟨⟨j,n⟩,m,rfl⟩
      have bound := (inRoute m).1
      rw [Owned.edit_iff.mp edit] at bound
      cases bound

#print axioms boundary
end Makoto.S1.Linear.Combined

import CombinedSync

/-! One theorem for an entire decoded mixed program. No nominated
    procedures, arguments, paths, recursion limits or loop bounds. -/
namespace Makoto.S1.Linear.Combined
open Bridge
open Agreement (mask)
open OpenBoxes (program lookup)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

variable {ds : Linear.Table} {id : Nat} {r : Routine} {s : State}
    {p : Schema.Program} {inv : Inventory}

def CompleteTrace (ds : Linear.Table) (id : Nat) (r : Routine)
    (s t : State) (v : Int) (g : Prop) (out : Frame) :=
  Trace ds (mask r) (Mutable.block id r.fn) r.plan
    s t (.ret v) g (project r.start s) out

structure Result (ds : Linear.Table) (id : Nat) (r : Routine) (s : State) : Prop where
  previous : Agreement.Result ds id r s
  existsReturn : ∃ t v g out, CompleteTrace ds id r s t v g out
  exactReturn : ∀ t v g,
    Run (program ds) (Mutable.block id r.fn) s t (.ret v) g ↔
    ∃ out, CompleteTrace ds id r s t v g out
  post : ∀ t v g out, CompleteTrace ds id r s t v g out →
    g ∧ Mutable.post r.fn s t v ∧ Walk r.plan (project r.start s) out (.ret ()) ∧
    ∀ i, out i = none

theorem result (accepted : Accepted p ds) (safe : Correct (program ds))
    (all : Global ds) (found : ds[id]? = some (.routine r)) (domain : pre r.fn.base s) :
    Result ds id r s := by
  have adm : ((program ds).lookup id).pre s := by rw [lookup found]; exact domain
  have yes := safe.total id _ adm (Mutable.total _ _)
  have every := safe.safe id _ adm
  obtain ⟨plan,owned,agree,shape⟩ := all _ _ _ found domain
  rw [lookup found] at yes every shape
  have exactness : ∀ t v g, Run (program ds) (Mutable.block id r.fn) s t (.ret v) g ↔
      ∃ out, CompleteTrace ds id r s t v g out := by
    intro t v g
    exact ⟨fun ran => synchronize all ran trivial shape rfl plan owned agree,
      fun ⟨_,trace⟩ => Trace.joint trace |>.payload⟩
  obtain ⟨total,t,v,g,ran,_⟩ := yes
  obtain ⟨m,sample⟩ := (exactness t v g).mp ran
  have base : OpenBoxes.Result ds id r s := by
    refine ⟨domain,(OpenBoxes.admitted accepted.paired found domain).2.1,owned,total,
      ⟨t,v,g,m,Trace.joint sample⟩,?_,?_⟩
    · intro u w h
      exact ⟨fun run => by
        obtain ⟨out,proof⟩ := (exactness u w h).mp run
        exact ⟨out,Trace.joint proof⟩,fun ⟨_,both⟩ => OpenBoxes.Joint.payload both⟩
    · intro u w h out both
      obtain ⟨valid,ok⟩ := every u _ h (OpenBoxes.Joint.payload both)
      obtain ⟨_,eq,post⟩ := ok.resolve_left (by simp)
      cases eq
      have owners : Walk r.plan (project r.start s) out (.ret ()) := OpenBoxes.Joint.owners both
      exact ⟨valid,post,owners,((Linear.drained plan owned owners).resolve_left (by simp)).2⟩
  have previous : Agreement.Result ds id r s := by
    refine ⟨base,agree,⟨t,v,g,m,Trace.together sample⟩,?_,
      fun u w h out pair => base.returns u w h out (Agreement.Together.joint pair)⟩
    intro u w h
    exact ⟨fun run => by
      obtain ⟨out,proof⟩ := (exactness u w h).mp run
      exact ⟨out,Trace.together proof⟩,fun ⟨_,pair⟩ => (Agreement.Together.joint pair).payload⟩
  exact ⟨previous,⟨t,v,g,m,sample⟩,exactness,
    fun u w h out trace => base.returns u w h out (Trace.joint trace)⟩

structure Verified (p : Schema.Program) (ds : Linear.Table) : Prop where
  interpreted : interpret p = some ds
  accepted : Accepted p ds
  source : Source p ds
  correct : Correct (program ds)
  main : Mutable.OpenLoans.Main p (ds.map erase)
  nested : Mutable.OpenLoans.Nested (ds.map erase)
  procedures : ∀ id r s, ds[id]? = some (.routine r) → pre r.fn.base s → Result ds id r s
  stacks : ∀ root input, Mutable.OpenLoans.Admitted (ds.map erase) root input →
    ∀ id old, Mutable.OpenLoans.Stack (ds.map erase) root input id old →
      ∀ r, ds[id]? = some (.routine r) → Result ds id r old

theorem fromGoals (read : interpret p = some ds)
    (matched : Mutable.Matches (ds.map erase) inv) (valid : Valid inv.goals) : Verified p ds := by
  have accepted := inspected read
  obtain ⟨id,raw,r,e,pos,atFn,unit,dom,_⟩ := accepted.main
  have adm : ((program ds).lookup id).pre (initial []) := by rw [lookup atFn]; exact dom
  have checked : Correct (program ds) := Mutable.correct matched valid
  have run := checked.total id _ adm (Mutable.total _ _)
  rw [lookup atFn] at run
  have all := globalProtection accepted matched valid
  refine ⟨read,accepted,source accepted.rows,checked,
    ⟨id,raw,r.fn,e,pos,OpenBoxes.pos atFn,unit,adm,run⟩,?_,
    fun _ _ _ found pre => result accepted checked all found pre,?_⟩
  · intro root s yes i t path
    exact ⟨Mutable.OpenLoans.entered matched valid yes path,
      Mutable.OpenLoans.descending matched valid yes path,
      fun _ found _ _ hit => transfer accepted matched valid yes path found hit⟩
  · intro root s yes i t path r hit
    have safe : ((program ds).lookup i).pre t := Mutable.OpenLoans.entered matched valid yes path
    rw [lookup hit] at safe
    exact result accepted checked all hit safe

#print axioms result
#print axioms fromGoals
end Makoto.S1.Linear.Combined

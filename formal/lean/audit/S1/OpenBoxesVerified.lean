import OpenBoxesLedger

/-! Completed observations lift to a single coupled derivation. Every
coupled completion erases to a payload execution and drains the owners. -/
namespace Makoto.S1.Linear.OpenBoxes
open Bridge
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

variable {ds : Linear.Table} {i : Nat} {r : Routine} {s t : State}
    {v : Int} {g : Prop} {m : Frame} {p : Schema.Program} {inv : Inventory}

def program (ds : Linear.Table) := Mutable.program (ds.map erase)

def Finish (ds : Linear.Table) (i : Nat) (r : Routine) (s t : State) (v : Int) (g : Prop)
    (m : Frame) := Joint (program ds) (Mutable.block i r.fn) r.plan
      s t (.ret v) g (project r.start s) m

structure Result (ds : Linear.Table) (i : Nat) (r : Routine) (s : State) : Prop where
  admitted : pre r.fn.base s
  initialized : Ready r.start s
  owned : Owns r.start (project r.start s)
  terminates : Terminates (program ds) (Mutable.block i r.fn) s
  existsReturn : ∃ t v g m, Finish ds i r s t v g m
  iffReturn : ∀ t v g, Run (program ds) (Mutable.block i r.fn) s t (.ret v) g ↔
    ∃ m, Finish ds i r s t v g m
  returns : ∀ t v g m, Finish ds i r s t v g m →
      g ∧ Mutable.post r.fn s t v ∧ Walk r.plan (project r.start s) m (.ret ()) ∧
      ∀ j, m j = none

theorem pos (atFn : ds[i]? = some (.routine r)) :
    (ds.map erase)[i]? = some (.proc r.fn) := by simp [List.getElem?_map,atFn,erase]

theorem lookup (atFn : ds[i]? = some (.routine r)) :
    (program ds).lookup i = Mutable.function i r.fn := by
  simp [program,Mutable.program,atFn,erase]

theorem result (read : interpret p = some ds) (ok : ds.all eligible = true)
    (good : Linear.Verified ds) (atFn : ds[i]? = some (.routine r)) (adm : pre r.fn.base s) :
    Result ds i r s := by
  obtain ⟨shape,ready,live⟩ := admitted ok atFn adm
  have domain : ((program ds).lookup i).pre s := by rw [lookup atFn]; exact adm
  have yes := good.payload.total i s domain (Mutable.total _ _)
  have all := good.payload.safe i s domain
  rw [show (Mutable.program (ds.map erase)).lookup i = Mutable.function i r.fn from lookup atFn]
    at yes all
  have exactness : ∀ t v g, Run (program ds) (Mutable.block i r.fn) s t (.ret v) g ↔
      ∃ m, Finish ds i r s t v g m := by
    intro t v g
    exact ⟨fun run => couple run trivial shape (Linear.checked read atFn) live,
      fun ⟨_,j⟩ => Joint.payload j⟩
  obtain ⟨total,t,v,g,run,_⟩ := yes
  refine ⟨adm,ready,live,total,⟨t,v,g,(exactness t v g).mp run⟩,exactness,?_⟩
  intro u w h out both
  obtain ⟨valid,safe⟩ := all u _ h (Joint.payload both)
  obtain ⟨_,eq,post⟩ := safe.resolve_left (by simp)
  cases eq
  have owners : Walk r.plan (project r.start s) out (.ret ()) := Joint.owners both
  have empty := ((good.owners atFn live owners).resolve_left (by simp)).2
  exact ⟨valid,post,owners,empty⟩

def Nested (ds : Linear.Table) :=
  ∀ root input, Mutable.OpenLoans.Admitted (ds.map erase) root input →
    ∀ id old, Mutable.OpenLoans.Stack (ds.map erase) root input id old →
      Mutable.OpenLoans.Admitted (ds.map erase) id old ∧
      ((id,old) = (root,input) ∨ Relation.TransGen (program ds).order.less (id,old) (root,input)) ∧
      ∀ r, ds[id]? = some (.routine r) → Result ds id r old

structure Verified (p : Schema.Program) (ds : Linear.Table) : Prop where
  interpreted : interpret p = some ds
  eligible : ds.all OpenBoxes.eligible = true
  checked : Linear.Verified ds
  procedures : ∀ i r s, ds[i]? = some (.routine r) → pre r.fn.base s → Result ds i r s
  stacks : Nested ds

theorem fromGoals (read : interpret p = some ds) (ok : ds.all eligible = true)
    (matched : Mutable.Matches (ds.map erase) inv) (valid : Valid inv.goals) :
    Verified p ds := by
  have safety : Linear.Verified ds :=
    ⟨Mutable.correct matched valid,fun site => drained (Linear.checked read site)⟩
  refine ⟨read,ok,safety,fun _ _ _ => result read ok safety,?_⟩
  intro root input adm id old path
  have child := Mutable.OpenLoans.entered matched valid adm path
  refine ⟨child,Mutable.OpenLoans.descending matched valid adm path,?_⟩
  intro r atFn
  apply result read ok safety atFn
  change ((program ds).lookup id).pre old at child
  rw [lookup atFn] at child
  exact child

#print axioms pos
#print axioms lookup
#print axioms result
#print axioms fromGoals
end Makoto.S1.Linear.OpenBoxes

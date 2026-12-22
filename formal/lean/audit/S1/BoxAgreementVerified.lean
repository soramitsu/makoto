import BoxAgreementMatch

/-! Agreement is attached to an entire derivation. The final empty
frame alone would not attest any of the intermediate slots. -/
namespace Makoto.S1.Linear.Agreement
open Bridge OpenBoxes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000


variable {p : Schema.Program} {ds : Linear.Table} {id : Nat} {r : Routine} {s : State}

def CompleteTrace (ds : Linear.Table) (id : Nat) (r : Routine)
    (s t : State) (v : Int) (g : Prop) (out : Frame) :=
  Together (mask r) (OpenBoxes.program ds) (Mutable.block id r.fn) r.plan
    s t (.ret v) g (project r.start s) out

structure Result (ds : Linear.Table) (id : Nat) (r : Routine) (s : State) : Prop where
  verified : OpenBoxes.Result ds id r s
  initialAgreement : Agree (mask r) s (project r.start s)
  existsReturn : ∃ t v g out, CompleteTrace ds id r s t v g out
  exactReturn : ∀ t v g,
    Run (OpenBoxes.program ds) (Mutable.block id r.fn) s t (.ret v) g ↔
    ∃ out, CompleteTrace ds id r s t v g out
  post : ∀ t v g out, CompleteTrace ds id r s t v g out →
    g ∧ Mutable.post r.fn s t v ∧ Walk r.plan (project r.start s) out (.ret ()) ∧
    ∀ i, out i = none

theorem lifting (read : interpret p = some ds) (allowed : ds.all item = true)
    (found : ds[id]? = some (.routine r)) (previous : OpenBoxes.Result ds id r s) :
    Result ds id r s := by
  have proof : validate (mask r) r.fn.body r.plan = true :=
    List.all_eq_true.mp allowed _ (List.mem_of_getElem? found)
  have start : Agree (mask r) s (project r.start s) :=
    initial_ok _ (fun _ mem => List.mem_append_left _ mem) _
  have exactReturn : ∀ t v g,
      Run (OpenBoxes.program ds) (Mutable.block id r.fn) s t (.ret v) g ↔
      ∃ out, CompleteTrace ds id r s t v g out := by
    intro t v g
    constructor
    · intro run
      exact synchronize run trivial (protectedBody id r.fn proof) trivial
        (Linear.checked read found) previous.owned start
    · rintro ⟨_,joint⟩
      exact (Together.joint joint).payload
  obtain ⟨t,v,g,_,sample⟩ := previous.existsReturn
  exact ⟨previous,start,⟨t,v,g,(exactReturn t v g).mp (Joint.payload sample)⟩,exactReturn,
    fun t v g out trace => previous.returns t v g out (Together.joint trace)⟩

structure Verified (p : Schema.Program) (ds : Linear.Table) : Prop where
  previous : OpenBoxes.Verified p ds
  protectedSlots : ds.all item = true
  procedures : ∀ id r s, ds[id]? = some (.routine r) → pre r.fn.base s → Result ds id r s
  stacks : ∀ root input, Mutable.OpenLoans.Admitted (ds.map erase) root input →
    ∀ id old, Mutable.OpenLoans.Stack (ds.map erase) root input id old →
      ∀ r, ds[id]? = some (.routine r) → Result ds id r old

theorem extension (prior : OpenBoxes.Verified p ds) (pass : ds.all item = true) :
    Verified p ds := by
  refine ⟨prior,pass,?_,?_⟩
  · intro id r s atFn domain
    exact lifting prior.interpreted pass atFn (prior.procedures id r s atFn domain)
  · intro root input adm id old path r atFn
    exact lifting prior.interpreted pass atFn ((prior.stacks root input adm id old path).2.2 r atFn)

#print axioms lifting
#print axioms extension
end Makoto.S1.Linear.Agreement

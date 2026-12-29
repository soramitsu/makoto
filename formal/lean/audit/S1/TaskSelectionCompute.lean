import TaskSelectionLocate

/-! Search succeeds on precisely the serialized launches accepted
    by the worker verifier. Its output is the least uniform bound. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
open Schema Raw.Full HostLive HostBox
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {obs : Obs} {bytes : List UInt8} {b : Raw.Budget}
    {fuel i n : Nat} {plan : TaskProgram.Plan}

variable {fallback : Nat} {test : Nat → Bool}

theorem complete : verify bytes obs b fuel test = true ↔
    ∃ p i fallback n, locate bytes obs b fuel test = some (p,i,fallback,n) := by
  constructor
  · intro ok
    obtain ⟨prog,read,good⟩ := (Option.any_eq_true ..).mp ok
    have launch := good
    unfold check at launch
    split at launch <;> try contradiction
    rename_i j fb entry
    obtain ⟨k,h,_⟩ := located read entry good
    exact ⟨_,_,_,_,h⟩
  · rintro ⟨prog,j,fb,k,h⟩
    simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at h
    obtain ⟨q,read,⟨x,y⟩,_,_,good,_⟩ := h
    split at good <;> try contradiction
    exact (Option.any_eq_true ..).mpr ⟨q,read,by assumption⟩

theorem computed (ok : locate bytes obs b fuel test = some (p,i,fallback,n)) :
    0 < n ∧ n ≤ fuel+7 ∧ minimum bytes obs b fuel test n = some (p,i,fallback) := by
  have h := ok
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at h
  obtain ⟨prog,read,⟨j,fb⟩,entry,_,good,_⟩ := h
  split at good <;> try contradiction
  obtain ⟨k,other,small⟩ := located (obs := obs) (test := test) (fuel := fuel) (b := b)
    read entry (by assumption)
  cases Option.some.inj (other.symm.trans ok)
  exact small

theorem uniform [DecidableEq (Payload obs)]
    (ok : locate bytes obs b fuel test = some (p,i,fallback,n)) :
    (∀ u, Raw.Represents bytes u ↔ u = p) ∧ TaskProgram.launch p = some (i,fallback) ∧
      (∃ f, p.fns[i]? = some f ∧ signature f = true) ∧ 0 < n ∧ n ≤ fuel+7 ∧
      let d := driver (request i b fuel) fallback obs
      let spec := invariant fallback (fun z => test z = true) obs
      Correct p d spec 0 .start ∧
      (∀ k, Tasks.Bound.finishes (machine p d) (spec.result 0) k (boot obs) ↔ n ≤ k) ∧
      (∀ v, Tasks.Reachable (machine p d) (granted obs) (.exit v) →
        ∃ z, v = .value z ∧ test z = true) := by
  obtain ⟨pos,hi,small⟩ := computed ok
  obtain ⟨canonical,entry,sig,rest⟩ := Budgeted.fromBytes small
  exact ⟨canonical,entry,sig,pos,hi,rest⟩

#print axioms complete
#print axioms computed
#print axioms uniform
end Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted

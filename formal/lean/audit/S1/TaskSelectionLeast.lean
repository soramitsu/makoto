import TaskSelectionMinimum

/-! Specialize the minimum to the value promised by the projected
    worker. Both machines are tied to the same bytes and return set. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork.Search
open Schema Raw.Full HostLive HostBox
open Tasks.Selection.Terminal
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {obs : Obs} {bytes : List UInt8} {b : Raw.Budget}
    {fuel i n : Nat} {plan : TaskProgram.Plan}


def inspect (bytes : List UInt8) (obs : Obs) (b : Raw.Budget) (fuel n : Nat) := do
  let p ← GateRaw.Release.decode bytes
  let plan ← TaskProgram.extract p
  let (_,i,_) ← Budgeted.minimum bytes obs b fuel (· == plan.value) n
  return (p,i,plan)

variable [DecidableEq (Payload obs)]

theorem fromBytes (ok : inspect bytes obs b fuel n = some (p,i,plan)) :
    (∀ u, Raw.Represents bytes u ↔ u = p) ∧ TaskProgram.extract p = some plan ∧
      TaskProgram.launch p = some (i,plan.fallback) ∧
      TaskProgram.Finishes p (fun v => v = plan.fallback ∨ v = plan.value) 11 ∧
      let d := driver (request i b fuel) plan.fallback obs
      let spec := invariant plan.fallback (· = plan.value) obs
      Correct p d spec 0 .start ∧
      (∀ k, Tasks.Bound.finishes (machine p d) (spec.result 0) k (boot obs) ↔ n ≤ k) ∧
      (∀ z, Tasks.Reachable (machine p d) (boot obs) (.exit (.value z)) ↔
        TaskProgram.Interprets p (.exit z)) ∧
      (∀ z, Tasks.Reachable (machine p d) (granted obs) (.exit (.value z)) → z = plan.value) := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨prog,read,model,ext,other,slot,fb,small,rfl,rfl,rfl⟩ := ok
  obtain ⟨identity,launch,_,_,least,_⟩ := Budgeted.fromBytes small
  have dec : Raw.decodeAll bytes = some prog := by
    simpa only [GateRaw.Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  cases (identity prog).mp ((Raw.uniqueAt dec prog).mpr rfl)
  have same := sameFallback ext launch
  subst fb
  have valid : check prog obs b fuel (· == model.value) = true := by
    simp only [Budgeted.minimum,read,launch,Option.bind_eq_bind,Option.bind_some] at small
    by_cases h : check prog obs b fuel (· == model.value) = true
    · exact h
    · simp [guard,h] at small
      contradiction
  have accepted : matchesPlan bytes obs b fuel = true := by
    simp [matchesPlan,read,ext,valid]
  obtain ⟨p',j,other,canonical,planEq,entry,done,rest⟩ := agreement accepted
  cases (canonical prog).mp ((Raw.uniqueAt dec prog).mpr rfl)
  cases Option.some.inj (planEq.symm.trans ext)
  cases Option.some.inj (entry.symm.trans launch)
  simp only [beq_iff_eq] at least
  exact ⟨canonical,ext,entry,done,rest.1,least,rest.2.2⟩

#print axioms fromBytes
end Makoto.S1.HostReserve.VC.Scheduled.Fork.Search

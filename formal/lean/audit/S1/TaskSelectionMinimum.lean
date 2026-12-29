import TaskSelectionLimits

/-! Interpret both the granted and the refused spawn in the parent
    obtained from the original bytes. No projected worker is required. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
open Schema Raw.Full HostLive HostBox
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {obs : Obs} {bytes : List UInt8} {b : Raw.Budget}
    {fuel i n : Nat} {plan : TaskProgram.Plan}

variable {fallback : Nat} {test : Nat → Bool}

variable [DecidableEq (Payload obs)]

theorem fromBytes (ok : minimum bytes obs b fuel test n = some (p,i,fallback)) :
    (∀ u, Raw.Represents bytes u ↔ u = p) ∧ TaskProgram.launch p = some (i,fallback) ∧
      (∃ f, p.fns[i]? = some f ∧ signature f = true) ∧
      let d := driver (request i b fuel) fallback obs
      let spec := invariant fallback (fun z => test z = true) obs
      Correct p d spec 0 .start ∧
      (∀ k, Tasks.Bound.finishes (machine p d) (spec.result 0) k (boot obs) ↔ n ≤ k) ∧
      (∀ v, Tasks.Reachable (machine p d) (granted obs) (.exit v) →
        ∃ z, v = .value z ∧ test z = true) := by
  cases n with
  | zero =>
    simp [minimum] at ok
  | succ n =>
    simp only [minimum,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.exists,Prod.mk.injEq,Calls.guarded,Bool.and_eq_true] at ok
    obtain ⟨prog,read,slot,fb,launch,_,checkOk,_,yes,bit,no,_,⟨rfl,neg⟩,rfl,rfl,rfl⟩ := ok
    cases bit <;> try contradiction
    have dec : Raw.decodeAll bytes = some prog := by
      simpa only [GateRaw.Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
    simp only [check,launch,Bool.and_eq_true] at checkOk
    have run := child checkOk.2
    exact ⟨Raw.uniqueAt dec,launch,(Option.any_eq_true ..).mp checkOk.1,
      (total run).1,exact yes no,fun _ => joined run⟩

#print axioms fromBytes
end Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted

import HostMixedShutdownBudgetLock
import HostWorkerSharedPrefix

/-! Start with the granted child and the activation produced by
    the worker interpreter. Subsequent local transitions need
    only the loop condition from the data interpreter. -/
namespace Makoto.S1.Raw.EchoBudget
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open HostLive.StaticFlow.CellStep
open Mutex.Accept.Continuous
open Raw.Full.Goal
variable {p : Schema.Program} {b : Budget} {t : Tokens}
    {q z w : Mutex.Start} {f g : Func} {decl : Out}
    {x y : Int} {body : EchoStart.Body} {c : Config Window} {a : Advice}

theorem advance (paid : Paid p b t (erase machine c))
    (guard : Within t (erase machine c) a) :
    let e := step machine p b a c
    Clear e.status ∧ (continuing e.status = true →
      Paid p b (t.after p (erase machine c) a) (erase machine e.state)) := by
  have out := paidStep paid guard
  rw [← simulation machine] at out
  exact out

theorem entered [Meaning] (ok : checked p = true)
    (issued : Duration.SharedEntry.Prefix p f g decl body worker x y z q w) :
    ∃ t, Paid p worker t (erase machine w.ctrl) := by
  have carried := issued.transferred.carried
  have initial := entry ok carried.boot
  have inside : Within {} (erase machine q.ctrl) {} := by
    obtain ⟨_,_,_,_,_,_,start,_⟩ := carried.controls
    rw [start]
    trivial
  have after := advance initial inside
  rw [carried.ran] at after
  exact ⟨_,after.2 rfl⟩

#print axioms advance
#print axioms entered
end Makoto.S1.Raw.EchoBudget

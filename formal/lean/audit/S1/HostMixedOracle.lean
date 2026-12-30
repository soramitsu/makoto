import HostMixedMatching
import HostTaskRoundAligned

/-! The package driver is selected independently of the allocation
    oracle. Varying the constructor oracle changes only a publication
    step, preserving each scheduler and lock rule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192


namespace Startup
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Mutex.Accept.Choices (Forced)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}

open Rounds
variable {worker b : Raw.Budget} {o u : Heap.Oracle} {rest : Mutex.Machine}

theorem changed (q : Mutex.Start) :
    (machine p b u rest).dispatch q = (machine p b o rest).dispatch q ∨
      ∃ x, wrapper p b q = some x ∧
        (machine p b u rest).dispatch q = .next (Constructor.result p b q x u) := by
  cases makeHere : make p b q with
  | some d => exact Or.inl (by simp [machine,driver,makeHere])
  | none =>
    cases wrap : wrapper p b q with
    | some x => exact Or.inr ⟨x,rfl,by simp [machine,driver,Constructor.fallback,makeHere,wrap]⟩
    | none => exact Or.inl (by simp [machine,driver,Constructor.fallback,makeHere,wrap])

theorem retarget (rules : Setup p worker (machine p b o rest)) :
    Setup p worker (machine p b u rest) := by
  refine ⟨?_,⟨?_,?_⟩,rules.wrap⟩
  · intro q
    rcases changed (p := p) (b := b) (u := u) (o := o) (rest := rest) q with same | ⟨x,_,step⟩
    · rw [same]; exact rules.cells q
    · rw [step]; exact ⟨trivial,trivial⟩
  · intro q
    rcases changed (p := p) (b := b) (u := u) (o := o) (rest := rest) q with same | ⟨x,_,step⟩
    · rw [same]; exact rules.pool.birth q
    · rw [step]; trivial
  · intro q held
    rcases changed (p := p) (b := b) (u := u) (o := o) (rest := rest) q with same | ⟨x,ok,step⟩
    · rw [same]; exact rules.pool.hold q held
    · rw [step]; exact held.wrapped ok

theorem slotDriver (rules : SlotDriver (machine p b o rest)) :
    SlotDriver (machine p b u rest) := by
  intro q live
  rcases changed (p := p) (b := b) (u := u) (o := o) (rest := rest) q with same | ⟨x,_,step⟩
  · rw [same]; exact rules q live
  · rw [step]; exact live.published x

abbrev rootRequest := HostReserve.VC.Package.Echo.Parent.request

def continuation (p : Schema.Program) (worker : Raw.Budget) :=
  Growth.connected p (service p rootRequest worker)

abbrev selectedRun (p : Schema.Program) (worker : Raw.Budget) (o : Heap.Oracle) :=
  Constructor.Echo.run p o (continuation p worker)

theorem rules (p : Schema.Program) (worker : Raw.Budget) (o : Heap.Oracle) :
    Setup p worker (selectedRun p worker o) ∧ SlotDriver (selectedRun p worker o) := by
  have slot : SlotDriver (scheduled p rootRequest worker) := fun _ live => live.scheduled
  exact ⟨retarget (u := o) (provisionSetup (p := p) (a := rootRequest) (worker := worker)),
    slotDriver (u := o) slot⟩

#print axioms changed
#print axioms retarget
#print axioms slotDriver
#print axioms rules
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript

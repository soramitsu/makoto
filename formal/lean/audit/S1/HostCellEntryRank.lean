import HostCellEntryCost

/-! The cost rule asks the caller for a decrease only at unhandled
    sites. The two parts of the constructor consume their own ticks.
    No scheduling order is fixed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Dispatch
namespace Rules

open HostReserve.VC (Input actual boot)

variable {input : HostReserve.VC.Input} {inv : Contract obs} {rest : Driver obs}
  {tags : WorkerTags}

variable {rates : Nat → Nat}

open Tasks.Bound (spends ranked finishes)

def Remaining (p : Schema.Program) (b : Raw.Budget) (inv : Contract obs)
    (rest : Driver obs) (rates : Nat → Nat) : Prop :=
  ∀ tag q, Separate q → inv.frame tag q → make p b q = none → wrapper p b q = none →
    ∀ o, spends (machine p b o rest) (price b rates) q (rest.dispatch q)

theorem rankedCalls (goals : Constructor.AllGoals inv p b rest)
    (cost : Remaining p b inv rest rates) :
    ranked (machine p b o rest) (spec inv p b) (price b rates) := by
  intro tag q valid
  refine ⟨Nat.succ_pos _,?_⟩
  obtain ⟨apart,ready|pending⟩ := valid
  · cases made : make p b q with
    | some d =>
      have act : (machine p b o rest).dispatch q =
          .newCell d.cell (registered p b q d) := by simp [machine,driver,made]
      rw [act]
      exact registerCost made
    | none =>
      have h := goals tag q apart ready o
      rw [Constructor.Goals,made] at h
      have act : (machine p b o rest).dispatch q = rest.dispatch q := by
        simp only [machine,driver,made,fallback,h.1]
      rw [act]
      exact cost tag q apart ready made h.1 o
  · obtain ⟨a,d,x,j,pos,made,pack,rfl,_⟩ := pending
    have ok := (scanned made pack pos).1
    simp only [machine,driver,exclusive (verified ok),fallback,ok,Tasks.Bound.spends]
    exact publishCost ok

#print axioms rankedCalls

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry

import HostMixedFuelCeiling

/-! A single run at the fuel ceiling covers every ordinary return.
    Reducing the caller clock can additionally cause an ordinary
    limit. An earlier constructor has its own exact tick comparison. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}

def ceiling (a : HostBox.Request obs) := recap a a.fuel

theorem ordinaryBound (p : Schema.Program) (a : HostBox.Request obs) :
    HostReserve.enter p a = HostReserve.enter p (ceiling a) ∨
    ∃ site ticks, HostReserve.enter p a = .rejected .limit site ticks := by
  simp only [HostReserve.enter,ceiling,recap]
  split
  · exact .inl rfl
  split <;> try exact .inl rfl
  rename_i f c slot begun
  split <;> try exact .inl rfl
  rename_i t args
  rcases Nat.le_total a.budget.steps a.fuel with short|long
  · exact StepBudget.compare (small := a.budget) (b := (ceiling a).budget)
      (eng := HostReserve.engine obs a.oracle) (f := f) (c := c)
      (p := p) (cur := Raw.machine) (n := a.fuel) (s := HostBox.start a f t) short rfl
  have start := initial (req := a) begun
  exact .inl (stable (small := (ceiling a).budget) (b := a.budget)
    (eng := HostReserve.engine obs a.oracle) (f := f) (z := c)
    (p := p) (cur := Raw.machine) (n := a.fuel) (s := HostBox.start a f t) long rfl
    (by rw [start,Nat.zero_add];exact Nat.le_refl _)).symm

theorem sameHandoff (ok : Dispatch.start p (ceiling req) = .handoff q)
    (room : q.ctrl.ticks < req.budget.steps) :
    Dispatch.start p req = .handoff q := by
  obtain ⟨f,c,t,arrived⟩ := Dispatch.handoff.mp ok
  exact Dispatch.handoff.mpr ⟨f,c,t,recapped (a := ceiling req) (m := req.budget.steps) arrived room⟩

theorem noHandoff (ok : Dispatch.start p (ceiling req) = .handoff q)
    (short : req.budget.steps ≤ q.ctrl.ticks) :
    ∃ site ticks, Dispatch.start p req = .ordinary (.rejected .limit site ticks) := by
  obtain ⟨_,_,_,arrived⟩ := Dispatch.handoff.mp ok
  obtain ⟨_,i,n,late⟩ := lateClock arrived short
  exact ⟨i,n,Dispatch.givenUp late (by simp)⟩


#print axioms ordinaryBound
#print axioms sameHandoff
#print axioms noHandoff
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling

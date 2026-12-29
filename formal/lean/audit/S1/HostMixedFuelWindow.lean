import HostMixedFuelOutside

/-! The scheduler never runs when the clock cuts off the ordinary
    prefix. Otherwise use the original clock on the exact node
    obtained at the fuel ceiling. No caller input is discarded. -/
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

variable {out : Entry.Transcript.Run obs} {d : Driver obs}
variable {a : HostReserve.VC.Input} {tape : Machine.Tape obs} {base : Drivers}

theorem ordinary (seen : Dispatch.start p (ceiling req) = .ordinary out)
    (ok : Runtime p req d (.ordinary out)) :
    Runtime p req d (Dispatch.start p req) := by
  have wide := (Dispatch.ordinary.mp seen).2
  rcases ordinaryBound p req with same|⟨_,_,limit⟩
  · have original := same.trans wide
    cases out with
    | success answer => rw [Dispatch.returned original];trivial
    | rejected why i tick =>
      change why = .limit at ok
      subst why
      rw [Dispatch.givenUp original (by simp)]
      rfl
  rw [Dispatch.givenUp limit (by simp)]
  rfl

theorem covers (active : Awake a)
    (ok : residual p base (Profiles.atStep a a.fuel) o tape
      (Dispatch.start p (ceiling (actual a o tape)))) :
    let req := actual a o tape
    Runtime p req (base obs a) (Dispatch.start p req) := by
  dsimp only
  cases got : Dispatch.start p (ceiling (actual a o tape)) with
  | ordinary out =>
    rw [got] at ok
    exact ordinary got (by cases out <;> exact ok)
  | handoff q =>
    rw [got] at ok
    by_cases pos : q.ctrl.ticks < a.budget.steps
    · rw [sameHandoff got pos]
      exact ok a.budget.steps active.2.2.2.1 pos
    obtain ⟨_,_,late⟩ := noHandoff got (Nat.le_of_not_lt pos)
    rw [late]
    rfl

theorem allClocks (dec : Raw.decodeAll bs = some p) :
    OutsideAtZero bs p base ↔ Tests bs p base := by
  refine ⟨necessary dec,?_⟩
  intro tests a active zero obs tape missed o
  have ok := tests (Profiles.atStep a a.fuel) (awakeAt active active.2.2.2.2)
    zero rfl obs tape (notAt missed a.fuel) o
  simp only [Dispatch.read,EchoLock.decodeExact,dec]
  exact covers active ok


#print axioms ordinary
#print axioms covers
#print axioms allClocks
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling

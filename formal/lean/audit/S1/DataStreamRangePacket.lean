import DataStreamBounds

/-! Apply the range rule to the same complete regenerated packet
    as the conditional-reader checker. Unknown formulas remain open.
    The packet and source bytes never change during discharge. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

def solves (rounds : Nat) (g : Ukehi.Claim) :=
  Control.proves g || match g with
    | .obligation r => accept rounds r
    | .example _ => false

def verify (bs : List UInt8) (rounds : Nat) : Option (Schema.Program × Packet) := do
  let (p,t) ← Control.inspect bs
  guard ((published t).all (solves rounds))
  return (p,t)

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {rounds : Nat}

theorem verified (ok : verify bs rounds = some (p,t)) :
    Control.inspect bs = some (p,t) ∧ Generated.AllGoals p t := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,guarded,List.all_eq_true] at ok
  obtain ⟨_,_,run,_,all,rfl,rfl⟩ := ok
  refine ⟨run,?_⟩
  intro m _ g mem
  letI : Meaning := m
  rcases Bool.or_eq_true_iff.mp (all _ mem) with old|numeric
  · exact Control.proof old
  cases g with
  | obligation r => exact valid numeric
  | «example» => contradiction

theorem certified (ok : verify bs rounds = some (p,t)) :
    (∀ r, Represents bs r ↔ r = p) ∧ generate p = some t ∧
    (∃ m, Follows p m) ∧ Generated.AllGoals p t ∧ Source.Packages p ∧
    ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨run,goals⟩ := verified ok
  obtain ⟨dec,_,gen,checks,_⟩ := Control.read run
  rw [Subset.readExact] at dec
  exact ⟨uniqueAt dec,gen,(Generated.table gen checks).1,goals,Control.packets run goals⟩

#print axioms verified
#print axioms certified
end Makoto.S1.Raw.Full.Calls.Series.Control.Ranges

import HostTypedQuotaSource
import HostTypedDriverRefusal

/-! Discharge regenerated questions before selecting a scheduler.
    Retain the exact unresolved task rows, including nonempty ones.
    No regular-body restriction is needed for a closed plan. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Deadlines
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {t : Packet} {bs : List UInt8}
    {ids : List Nat} {drivers : Drivers} {u : Ranked.LexRank.Groups.Scheme} {d n : Nat}

def audit (bs : List UInt8) (u : Ranked.LexRank.Groups.Scheme) (d n : Nat) :
    Option (Schema.Program × Packet × List Nat) := do
  let (p,t,ids) ← Groups.inspect bs u d
  guard ((published t).all (Groups.Replay.accepts p n))
  return (p,t,ids)

theorem inspected : audit bs u d n = some (p,t,ids) ↔
    Groups.inspect bs u d = some (p,t,ids) ∧ (published t).all (Groups.Replay.accepts p n) = true := by
  simp only [audit,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,pass,_,yes,rfl,rfl,rfl⟩
    exact ⟨pass,yes⟩
  exact fun ⟨pass,yes⟩ => ⟨_,_,_,pass,(),yes,rfl,rfl,rfl⟩

theorem checked (ok : audit bs u d n = some (p,t,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    Goal.Follows p (Ranked.LexRank.Groups.model p u) ∧ AllGoals p t ∧ Discharged.Valid p t ∧
    ∀ drivers, Pending p ids drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Deadline.Correct bs p drivers := by
  obtain ⟨pass,yes⟩ := inspected.mp ok
  have read := (Groups.inspected.mp pass).1
  obtain ⟨same,generated,model,valid,coverage⟩ := Groups.source read
  have goals : AllGoals p t := fun _ eqs _ mem =>
    Groups.Replay.valid eqs (List.all_eq_true.mp yes _ mem)
  refine ⟨same,generated,model,goals,valid.mp goals,fun drivers => ?_⟩
  have original := coverage goals drivers
  exact ⟨fun h => ⟨(original.mp h).1,groups read goals h⟩,
    fun h => original.mpr ⟨h.1,h.2.1⟩⟩

theorem closed (ok : audit bs u d n = some (p,t,[])) (drivers : Drivers) :
    Coverage.Deadline.Correct bs p drivers :=
  (((checked ok).2.2.2.2.2 drivers).mp (empty p drivers)).2

theorem extendsReplay (ok : Groups.Replay.verify bs u d n = some (p,t)) :
    audit bs u d n = some (p,t,[]) := by
  obtain ⟨pass,_,yes⟩ := Groups.Replay.verified.mp ok
  exact inspected.mpr ⟨pass,yes⟩

open Ranked.LexRank.Driver.Selection

theorem falseReturn (bad : decodeAll bs = some (Ranked.LexRank.Driver.Selection.program "0"))
    (u : Ranked.LexRank.Groups.Scheme) (d n : Nat) : audit bs u d n = none := by
  cases pass : audit bs u d n with
  | none => rfl
  | some triple =>
    obtain ⟨p,t,ids⟩ := triple
    have read := (Groups.accepted.mp (Groups.inspected.mp (inspected.mp pass).1).1).1
    rw [bad] at read
    obtain rfl := Option.some.inj read
    obtain ⟨_,gen,_,goals,_⟩ := checked pass
    rw [changed] at gen
    obtain rfl := Option.some.inj gen
    exact False.elim (counterexample.2 goals)

#print axioms inspected
#print axioms checked
#print axioms closed
#print axioms extendsReplay
#print axioms falseReturn
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Deadlines

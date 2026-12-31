import HostTypedBridgeSource
import HostTypedGuardedSource

/-! A concrete proof route for original emitted terms. The affine
    checker receives no summary axioms. Any specification use must
    succeed through the independent evaluator, or stay open. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout
open Schema Raw Full Raw.Full.Goal Machine.VC Sequence
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
open Ranked.LexRank.Symbolic

def answer (bs : List UInt8) (depth budget fuel n : Nat) := do
  let (p,t,ids) ← check bs depth budget fuel
  guard ((published t).all (Generated.Groups.Preconditions.accepts p [] n))
  return (p,t,ids)

variable {p : Schema.Program} {t : Packet} {bs : List UInt8} {ids : List Nat}
    {depth budget fuel n : Nat}

theorem proof (pass : (published t).all (Generated.Groups.Preconditions.accepts p [] n) = true) :
    Generated.AllGoals p t := by
  intro m eqs q mem
  letI : Meaning := m
  have noHints : ∀ call, Guarded.Law p [] m call := by
    intro c xs f g same fn row
    contradiction
  have ok := List.all_eq_true.mp pass q mem
  cases q with
  | obligation g =>
    intro ρ well facts
    exact Guarded.proved eqs noHints well facts ok
  | «example» a =>
    intro ρ
    exact Guarded.proved eqs noHints
      (by simp : ∀ v ∈ ([] : List Var), Fit p false v.ty (ρ v.name))
      (by simp : ∀ g ∈ ([] : List Term), g.holds p ρ) ok

theorem answered : answer bs depth budget fuel n = some (p,t,ids) ↔
    check bs depth budget fuel = some (p,t,ids) ∧
    (published t).all (Generated.Groups.Preconditions.accepts p [] n) = true := by
  simp only [answer,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,hit,_,pass,rfl,rfl,rfl⟩
    exact ⟨hit,pass⟩
  exact fun ⟨hit,pass⟩ => ⟨_,_,_,hit,(),pass,rfl,rfl,rfl⟩

theorem established (ok : answer bs depth budget fuel n = some (p,t,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧ Generated.AllGoals p t ∧
    (∀ drivers, Pending p ids drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers) := by
  obtain ⟨test,all⟩ := answered.mp ok
  obtain ⟨same,regen,model,_,bridge⟩ := source test
  exact ⟨same,regen,model,proof all,bridge (proof all)⟩

theorem execution (ok : answer bs depth budget fuel n = some (p,t,[])) (drivers : Drivers) :
    Coverage.Transcript.Certified bs p drivers :=
  correct (answered.mp ok).1 (proof (answered.mp ok).2) drivers

#print axioms proof
#print axioms answered
#print axioms established
#print axioms execution
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout

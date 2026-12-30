import HostFlowDynamicGeneratedReceipt
import DataRankedPhaseScan

/-! The model may come from the original checks or from a checked
    phase order. Keep the public goals, internal laws, declarations
    and task duties identical in either case. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Generated.Recursive
variable {p : Schema.Program} {t : Packet} {bs : List UInt8}
    {ids : List Nat} {drivers : Drivers}
    {u : Ranked.Phase.Schedule} {n : Nat}

def localChecks (p : Schema.Program) (t : Packet) (u : Ranked.Phase.Schedule) (n : Nat) :=
  (Laws.modeled p id || Ranked.Phase.check p u n) && (extra t).all (Laws.accepts p)

def check (bs : List UInt8) (u : Ranked.Phase.Schedule) (n : Nat) :
    Option (Schema.Program × Packet × List Nat) := do
  let p ← Goal.Subset.readCore bs
  let t ← generate p
  guard (localChecks p t u n)
  let ids ← remaining p
  return (p,t,ids)

theorem accepted : check bs u n = some (p,t,ids) ↔
    decodeAll bs = some p ∧ generate p = some t ∧
    localChecks p t u n = true ∧ remaining p = some ids := by
  simp only [check,Goal.Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Static.guarded]
  constructor
  · rintro ⟨_,dec,_,gen,_,checks,_,left,rfl,rfl,rfl⟩
    exact ⟨dec,gen,checks,left⟩
  exact fun ⟨dec,gen,checks,left⟩ => ⟨_,dec,_,gen,(),checks,_,left,rfl,rfl,rfl⟩

theorem original (ok : Generated.check bs = some (p,t,ids)) (u : Ranked.Phase.Schedule) (n : Nat) :
    check bs u n = some (p,t,ids) := by
  obtain ⟨dec,gen,checks,left⟩ := Generated.accepted.mp ok
  obtain ⟨existsModel,laws⟩ := Bool.and_eq_true_iff.mp checks
  exact accepted.mpr ⟨dec,gen,Bool.and_eq_true_iff.mpr
    ⟨Bool.or_eq_true_iff.mpr (.inl existsModel),laws⟩,left⟩

theorem recovered (ok : check bs u n = some (p,t,ids))
    (old : Generated.check bs = none) :
    Ranked.Controlled p (Ranked.Phase.order p u) := by
  obtain ⟨dec,gen,checks,left⟩ := accepted.mp ok
  obtain ⟨model,laws⟩ := Bool.and_eq_true_iff.mp checks
  rcases Bool.or_eq_true_iff.mp model with base | ranked
  · have good := Generated.accepted.mpr ⟨dec,gen,Bool.and_eq_true_iff.mpr ⟨base,laws⟩,left⟩
    rw [old] at good
    contradiction
  exact Ranked.Phase.controlled ranked

theorem model (checks : localChecks p t u n = true) :
    ∃ m, Raw.Full.Goal.Follows p m := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1 with base|ranked
  · exact Laws.existsMeaning base
  exact ⟨_,(Ranked.Phase.interpreted ranked).1⟩

theorem source (ok : check bs u n = some (p,t,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧
    (AllGoals p t ↔ Discharged.Valid p t) ∧
    (AllGoals p t → ∀ drivers, Pending p ids drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers) := by
  obtain ⟨dec,gen,checks,left⟩ := accepted.mp ok
  have laws := (Bool.and_eq_true_iff.mp checks).2
  have exactGoals : AllGoals p t ↔ Discharged.Valid p t := by
    constructor
    · intro all m eqs
      letI : Meaning := m
      exact Discharged.restore gen (all m eqs) fun g mem =>
        Laws.valid eqs (List.all_eq_true.mp laws g mem)
    intro ordered m eqs g mem
    letI : Meaning := m
    exact publicValid (ordered m eqs) mem
  refine ⟨Raw.uniqueAt dec,gen,model checks,exactGoals,?_⟩
  intro goals drivers
  rw [routes dec (model checks) (exactGoals.mp goals) left]
  exact ⟨fun all => ⟨all,Coverage.Transcript.correct dec all⟩,And.left⟩

theorem correct (ok : check bs u n = some (p,t,[])) (goals : AllGoals p t) (drivers : Drivers) :
    Coverage.Transcript.Certified bs p drivers :=
  (((source ok).2.2.2.2 goals drivers).mp (empty p drivers)).2

#print axioms accepted
#print axioms original
#print axioms recovered
#print axioms model
#print axioms source
#print axioms correct
end Generated.Recursive
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

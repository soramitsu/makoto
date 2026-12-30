import HostFlowDynamicRecursiveSearch
import DataRankedPhaseSynthesis

/-! The caller supplies two bounds and the Core bytes. Recover the
    same checked table as the explicit-plan rule. All call laws and
    residual task checks remain in force. -/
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

namespace Generated.Automatic
open Ranked.Phase.Synthesis (grid plan Eligible)
variable {p : Schema.Program} {t : Packet} {bs : List UInt8}
    {ids : List Nat} {drivers : Drivers}
    {v : Ranked.Plan} {a : Nat → Nat} {depth budget : Nat}

def localChecks (p : Schema.Program) (t : Packet) (depth budget : Nat) :=
  (Laws.modeled p id || (Ranked.Phase.Synthesis.discover p depth budget).isSome) && (extra t).all (Laws.accepts p)

def check (bs : List UInt8) (depth budget : Nat) :
    Option (Schema.Program × Packet × List Nat) := do
  let p ← Goal.Subset.readCore bs
  let t ← generate p
  guard (localChecks p t depth budget)
  let ids ← remaining p
  return (p,t,ids)

theorem accepted : check bs depth budget = some (p,t,ids) ↔
    decodeAll bs = some p ∧ generate p = some t ∧
    localChecks p t depth budget = true ∧ remaining p = some ids := by
  simp only [check,Goal.Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Static.guarded]
  constructor
  · rintro ⟨_,dec,_,gen,_,checks,_,left,rfl,rfl,rfl⟩
    exact ⟨dec,gen,checks,left⟩
  exact fun ⟨dec,gen,checks,left⟩ => ⟨_,dec,_,gen,(),checks,_,left,rfl,rfl,rfl⟩

theorem original (ok : Generated.check bs = some (p,t,ids)) (depth budget : Nat) :
    check bs depth budget = some (p,t,ids) := by
  obtain ⟨dec,gen,checks,left⟩ := Generated.accepted.mp ok
  obtain ⟨model,laws⟩ := Bool.and_eq_true_iff.mp checks
  exact accepted.mpr ⟨dec,gen,Bool.and_eq_true_iff.mpr
    ⟨Bool.or_eq_true_iff.mpr (.inl model),laws⟩,left⟩

theorem exactBound : check bs depth budget = some (p,t,ids) ↔
    Generated.check bs = some (p,t,ids) ∨
    ∃ j < min budget (Ranked.Phase.Synthesis.count (grid p)), Recursive.Search.check bs (plan (grid p) j) depth =
      some (p,t,ids) := by
  constructor
  · intro ok
    obtain ⟨dec,gen,test,left⟩ := accepted.mp ok
    obtain ⟨found,laws⟩ := Bool.and_eq_true_iff.mp test
    rcases Bool.or_eq_true_iff.mp found with old | new
    · exact .inl (Generated.accepted.mpr ⟨dec,gen,Bool.and_eq_true_iff.mpr ⟨old,laws⟩,left⟩)
    obtain ⟨j,bound,a,pass⟩ := Ranked.Phase.Synthesis.exactBudget.mp new
    exact .inr ⟨j,bound,Recursive.Search.exactSource.mpr ⟨a,Recursive.accepted.mpr
      ⟨dec,gen,Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (.inr pass),laws⟩,left⟩⟩⟩
  rintro (old | ⟨j,bound,ok⟩)
  · exact original old _ _
  obtain ⟨a,hit⟩ := Recursive.Search.exactSource.mp ok
  obtain ⟨dec,gen,test,left⟩ := Recursive.accepted.mp hit
  obtain ⟨found,laws⟩ := Bool.and_eq_true_iff.mp test
  refine accepted.mpr ⟨dec,gen,Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr ?_,laws⟩,left⟩
  exact (Bool.or_eq_true_iff.mp found).imp_right fun pass =>
    Ranked.Phase.Synthesis.exactBudget.mpr ⟨j,bound,a,pass⟩

theorem supplied (ok : Recursive.check bs ⟨v,a⟩ depth = some (p,t,ids))
    (eligible : Eligible p v) (enough : Ranked.Phase.Synthesis.count (grid p) ≤ budget) :
    check bs depth budget = some (p,t,ids) := by
  obtain ⟨j,bound,rfl⟩ := Ranked.Phase.Synthesis.represent eligible
  exact exactBound.mpr (.inr ⟨j,by omega,Recursive.Search.exactSource.mpr ⟨a,ok⟩⟩)

theorem source (ok : check bs depth budget = some (p,t,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧
    (AllGoals p t ↔ Discharged.Valid p t) ∧
    (AllGoals p t → ∀ drivers, Pending p ids drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers) := by
  rcases exactBound.mp ok with base | ⟨_,_,hit⟩
  · exact Generated.source base
  exact Recursive.source (Recursive.Search.equivalent.mp hit)

theorem correct (ok : check bs depth budget = some (p,t,[])) (goals : AllGoals p t) (drivers : Drivers) :
    Coverage.Transcript.Certified bs p drivers :=
  (((source ok).2.2.2.2 goals drivers).mp (empty p drivers)).2

#print axioms accepted
#print axioms original
#print axioms exactBound
#print axioms supplied
#print axioms source
#print axioms correct
end Generated.Automatic
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

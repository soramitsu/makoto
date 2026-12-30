import HostFlowDynamicDiscover
import HostMixedReceiptRegular

/-! Generate the complete table from Core alone. The premises below
    concern the generated claims under the decoded equations. There
    is no observer document, validator report or witness input. -/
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

namespace Generated
variable {p : Schema.Program} {t : Packet} {bs : List UInt8}
    {ids : List Nat} {drivers : Drivers}

def remaining (p : Schema.Program) : Option (List Nat) :=
  if Receipts.Regular.permits p then some [] else Plan.inspect p

def check (bs : List UInt8) : Option (Schema.Program × Packet × List Nat) := do
  let p ← Goal.Subset.readCore bs
  let t ← generate p
  guard (Receipts.Table.localChecks p t)
  let ids ← remaining p
  return (p,t,ids)

/-- All public obligations of the generated packet, for every
    interpretation satisfying the decoded specification equations. -/
def AllGoals (p : Schema.Program) (t : Packet) :=
  ∀ m, Raw.Full.Goal.Follows p m → ∀ g ∈ published t, @Claim.valid m p g

theorem accepted : check bs = some (p,t,ids) ↔
    decodeAll bs = some p ∧ generate p = some t ∧
    Receipts.Table.localChecks p t = true ∧ remaining p = some ids := by
  simp only [check,Goal.Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Static.guarded]
  constructor
  · rintro ⟨_,dec,_,gen,_,checks,_,left,rfl,rfl,rfl⟩
    exact ⟨dec,gen,checks,left⟩
  exact fun ⟨dec,gen,checks,left⟩ => ⟨_,dec,_,gen,(),checks,_,left,rfl,rfl,rfl⟩

theorem table (gen : generate p = some t) (checks : Receipts.Table.localChecks p t = true) :
    (∃ m, Raw.Full.Goal.Follows p m) ∧ (AllGoals p t ↔ Discharged.Valid p t) := by
  obtain ⟨model,laws⟩ := (Bool.and_eq_true ..).mp checks
  refine ⟨Laws.existsMeaning model,?_,?_⟩
  · intro goals m eqs
    letI : Meaning := m
    exact Discharged.restore gen (goals m eqs) fun g mem =>
      Laws.valid eqs (List.all_eq_true.mp laws g mem)
  intro valid m eqs g mem
  letI : Meaning := m
  exact publicValid (valid m eqs) mem

theorem routes (dec : decodeAll bs = some p)
    (model : ∃ m, Raw.Full.Goal.Follows p m) (valid : Discharged.Valid p t)
    (left : remaining p = some ids) :
    Pending p ids drivers ↔ Coverage.Transcript.Obligations p drivers := by
  constructor
  · intro rest
    unfold remaining at left
    split at left
    · rename_i plain
      obtain ⟨ready,decl,plans⟩ := Receipts.Regular.ready plain
      exact (Discharged.complete dec ⟨model,plans,decl,.inl ready⟩ valid drivers).2.2.1
    simp only [Plan.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Option.pure_def,Option.some.injEq] at left
    obtain ⟨_,groups,rfl⟩ := left
    refine ⟨model,?_⟩
    intro m eqs
    letI : Meaning := m
    exact ⟨(valid m eqs).declarations,(allRows eqs dec valid groups).mpr (rest m eqs)⟩
  rintro ⟨_,all⟩ m eqs cursor i _
  letI : Meaning := m
  exact Coverage.Transcript.rows.mp ((all m eqs).2 cursor) i

theorem source (ok : check bs = some (p,t,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧
    (AllGoals p t ↔ Discharged.Valid p t) ∧
    (AllGoals p t → ∀ drivers, Pending p ids drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers) := by
  obtain ⟨dec,gen,checks,left⟩ := accepted.mp ok
  obtain ⟨model,iff⟩ := table gen checks
  refine ⟨Raw.uniqueAt dec,gen,model,iff,?_⟩
  intro goals drivers
  rw [routes dec model (iff.mp goals) left]
  exact ⟨fun all => ⟨all,Coverage.Transcript.correct dec all⟩,And.left⟩

theorem correct (ok : check bs = some (p,t,[])) (goals : AllGoals p t) (drivers : Drivers) :
    Coverage.Transcript.Certified bs p drivers :=
  (((source ok).2.2.2.2 goals drivers).mp (empty p drivers)).2

#print axioms accepted
#print axioms table
#print axioms routes
#print axioms source
#print axioms correct
end Generated
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

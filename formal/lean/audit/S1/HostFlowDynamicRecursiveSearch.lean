import HostFlowDynamicRecursiveReceipt
import DataRankedPhaseInfer

/-! Derive the phases from the Core alone. Fix the levels, parameter
    choices and scan depth. For both source and receipt checks the
    implementation accepts exactly the tables obtainable from some
    assignment of phases. -/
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

namespace Generated.Recursive.Search
variable {p : Schema.Program} {t : Packet} {bs : List UInt8}
    {ids : List Nat} {drivers : Drivers}
    {v : Ranked.Plan} {n : Nat} {a : Nat → Nat}
open Ranked.Phase.Search (infer)
open NativeProof EvidenceReplay
variable {d : Document} {ls : List Line} {observer base : Bytes}
    {profile : String} {rows : List Bytes}

def flat : Ranked.Plan := ⟨fun _ => 0,fun _ => 0⟩

/-- Avoid running phase search when the original interpretation
    checker already supplies the model. -/
def test (p : Schema.Program) (t : Packet) (v : Ranked.Plan) (n : Nat) :=
  Receipts.Table.localChecks p t || localChecks p t (infer p v n) n

theorem tested : test p t v n = true ↔ localChecks p t (infer p v n) n = true := by
  simp only [test,Receipts.Table.localChecks,localChecks,Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨fun h => h.elim (fun ⟨m,l⟩ => ⟨.inl m,l⟩) id,Or.inr⟩

theorem obtained (ok : localChecks p t ⟨v,a⟩ n = true) : test p t v n = true := by
  obtain ⟨model,laws⟩ := Bool.and_eq_true_iff.mp ok
  exact tested.mpr (Bool.and_eq_true_iff.mpr
    ⟨Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp model).imp_right Ranked.Phase.Search.complete),laws⟩)

def check (bs : Bytes) (v : Ranked.Plan) (n : Nat) :
    Option (Schema.Program × Packet × List Nat) := do
  let p ← Goal.Subset.readCore bs
  let t ← generate p
  guard (test p t v n)
  let ids ← remaining p
  return (p,t,ids)

theorem equivalent : check bs v n = some (p,t,ids) ↔ Recursive.check bs (infer p v n) n = some (p,t,ids) := by
  rw [Recursive.accepted]
  simp only [check,Goal.Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Static.guarded,tested]
  constructor
  · rintro ⟨_,dec,_,gen,_,checks,_,left,rfl,rfl,rfl⟩
    exact ⟨dec,gen,checks,left⟩
  exact fun ⟨dec,gen,checks,left⟩ => ⟨_,dec,_,gen,(),checks,_,left,rfl,rfl,rfl⟩

theorem exactSource : check bs v n = some (p,t,ids) ↔
    ∃ a, Recursive.check bs ⟨v,a⟩ n = some (p,t,ids) := by
  refine ⟨fun ok => ⟨_,equivalent.mp ok⟩,?_⟩
  rintro ⟨_,ok⟩
  obtain ⟨dec,gen,checks,left⟩ := Recursive.accepted.mp ok
  exact equivalent.mpr (Recursive.accepted.mpr ⟨dec,gen,tested.mp (obtained checks),left⟩)

theorem correct (ok : check bs v n = some (p,t,[])) (goals : AllGoals p t) :
    ∀ drivers, Coverage.Transcript.Certified bs p drivers :=
  Recursive.correct (equivalent.mp ok) goals

def verify (bs observer : Bytes) (profile : String) (base : Bytes) (rows : List Bytes)
    (v : Ranked.Plan) (n : Nat) :
    Option (Document × Schema.Program × Packet × List Line × List Nat) := do
  let (d,p,t,ls) ← Receipts.audit bs observer
  let _ ← Receipts.receive d profile base rows
  guard (test p t v n && Receipts.Subgoals.complete p rows d ls)
  let ids ← remaining p
  return (d,p,t,ls,ids)

theorem exactReplay : verify bs observer profile base rows v n = some (d,p,t,ls,ids) ↔
    ∃ a, Recursive.verify bs observer profile base rows ⟨v,a⟩ n = some (d,p,t,ls,ids) := by
  simp only [verify,Recursive.verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,Static.guarded,Bool.and_eq_true]
  constructor
  · rintro ⟨_,q,_,_,hit,cs,received,_,⟨checks,passed⟩,_,left,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨(infer q v n).phase,_,_,_,_,hit,cs,received,(),⟨tested.mp checks,passed⟩,_,left,
      rfl,rfl,rfl,rfl,rfl⟩
  rintro ⟨_,_,_,_,_,hit,cs,received,_,⟨checks,passed⟩,_,left,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨_,_,_,_,hit,cs,received,(),⟨obtained checks,passed⟩,_,left,rfl,rfl,rfl,rfl,rfl⟩

theorem checked (ok : verify bs observer profile base rows v n = some (d,p,t,ls,ids)) :
    Receipts.Table.Checked bs observer profile base rows d p t ls ∧ check bs v n = some (p,t,ids) := by
  obtain ⟨a,yes⟩ := exactReplay.mp ok
  obtain ⟨tab,gen⟩ := Recursive.checked yes
  exact ⟨tab,exactSource.mpr ⟨a,gen⟩⟩

theorem verifiedCorrect (ok : verify bs observer profile base rows v n = some (d,p,t,ls,[])) :
    ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨_,yes⟩ := exactReplay.mp ok
  exact Recursive.verifiedCorrect yes

#print axioms tested
#print axioms obtained
#print axioms equivalent
#print axioms exactSource
#print axioms correct
#print axioms exactReplay
#print axioms checked
#print axioms verifiedCorrect
end Generated.Recursive.Search
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

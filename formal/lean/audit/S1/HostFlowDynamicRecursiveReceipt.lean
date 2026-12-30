import HostFlowDynamicRecursive

/-! Decode and replay the same ordered evidence at the extended model
    boundary. Preserve every public and private check and derive the
    source conclusion when the generated task list is empty. -/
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
open NativeProof EvidenceReplay
variable {d : Document} {ls : List Line} {observer base : Bytes}
    {profile : String} {rows : List Bytes}

def verify (bs observer : Bytes) (profile : String) (base : Bytes) (rows : List Bytes)
    (u : Ranked.Phase.Schedule) (n : Nat) :
    Option (Document × Schema.Program × Packet × List Line × List Nat) := do
  let (d,p,t,ls) ← Receipts.audit bs observer
  let _ ← Receipts.receive d profile base rows
  guard (localChecks p t u n && Receipts.Subgoals.complete p rows d ls)
  let ids ← remaining p
  return (d,p,t,ls,ids)

theorem preserved (old : Receipts.Table.verify bs observer profile base rows = some (d,p,t,ls))
    (left : remaining p = some ids) (u : Ranked.Phase.Schedule) (n : Nat) :
    verify bs observer profile base rows u n = some (d,p,t,ls,ids) := by
  simp only [Receipts.Table.verify,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq,Static.guarded,
    Receipts.Table.localChecks,Bool.and_eq_true] at old
  obtain ⟨_,_,_,_,hit,cs,received,_,⟨⟨existsModel,laws⟩,passed⟩,rfl,rfl,rfl,rfl⟩ := old
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.exists,Prod.mk.injEq,Static.guarded,localChecks,Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨_,_,_,_,hit,cs,received,(),⟨⟨.inl existsModel,laws⟩,passed⟩,_,left,rfl,rfl,rfl,rfl,rfl⟩

theorem checked (ok : verify bs observer profile base rows u n = some (d,p,t,ls,ids)) :
    Receipts.Table.Checked bs observer profile base rows d p t ls ∧ check bs u n = some (p,t,ids) := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.exists,Prod.mk.injEq,Static.guarded,Bool.and_eq_true] at ok
  obtain ⟨d₀,p₀,t₀,ls₀,hit,cs,received,_,⟨checks,passed⟩,ids₀,left,_,_,_,_,_⟩ := ok
  subst d₀ p₀ t₀ ls₀ ids₀
  have valid : Discharged.Valid p t := by
    intro m eqs
    letI : Meaning := m
    have laws := (Bool.and_eq_true_iff.mp checks).2
    exact (Receipts.Subgoals.privateOnly eqs hit received passed).mpr fun g mem =>
      Laws.valid eqs (List.all_eq_true.mp laws g mem)
  obtain ⟨core,gen⟩ := Receipts.Table.readBack hit
  exact ⟨⟨hit,core,gen,(Receipts.audited hit).2.2,⟨cs,received⟩,passed,model checks,valid,
    fun m eqs => (valid m eqs).declarations⟩,accepted.mpr ⟨core,gen,checks,left⟩⟩

theorem evidence (ok : verify bs observer profile base rows u n = some (d,p,t,ls,ids)) :
    AllGoals p t ∧
    (Receipts.version d = .two → ∀ i f code, p.fns[i]? = some f → f.body = some code →
      Receipts.PublicBodies.Bound profile base rows d p t ls i f) ∧
    (∀ drivers, Pending p ids drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers) := by
  obtain ⟨tab,generated⟩ := checked ok
  obtain ⟨_,_,_,both,run⟩ := source generated
  have goals := both.mpr tab.valid
  exact ⟨goals,fun two _ _ _ slot body => Receipts.PublicBodies.body tab two slot body,run goals⟩

theorem verifiedCorrect (ok : verify bs observer profile base rows u n = some (d,p,t,ls,[])) :
    ∀ drivers, Coverage.Transcript.Certified bs p drivers :=
  correct (checked ok).2 (evidence ok).1

#print axioms preserved
#print axioms checked
#print axioms evidence
#print axioms verifiedCorrect
end Generated.Recursive
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

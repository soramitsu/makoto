import HostFlowDynamicGenerated
import HostMixedReceiptPublicBodies

/-! A successful receipt verification supplies exactly the generated
    goals on the same bytes. Only the independently computed residual
    tasks are needed for the source conclusion. -/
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

open NativeProof EvidenceReplay
variable {d : Document} {ls : List Line} {observer base : Bytes}
    {profile : String} {rows : List Bytes} {q : Schema.Program} {u : Packet}

theorem evidence (ok : check bs = some (p,t,ids))
    (verified : Receipts.Table.verify bs observer profile base rows = some (d,q,u,ls)) :
    q = p ∧ u = t ∧ AllGoals p t ∧
    (Receipts.version d = .two → ∀ i f code, p.fns[i]? = some f → f.body = some code →
      Receipts.PublicBodies.Bound profile base rows d p t ls i f) := by
  have tab := Receipts.Table.checked verified
  obtain ⟨dec,gen,checks,_⟩ := accepted.mp ok
  have same := Option.some.inj (tab.decoded.symm.trans dec)
  subst q
  have same := Option.some.inj (tab.generated.symm.trans gen)
  subst u
  exact ⟨rfl,rfl,(table gen checks).2.mpr tab.valid,
    fun two _ _ _ slot body => Receipts.PublicBodies.body tab two slot body⟩

theorem verifiedCorrect (ok : check bs = some (p,t,[]))
    (verified : Receipts.Table.verify bs observer profile base rows = some (d,q,u,ls)) :
    ∀ drivers, Coverage.Transcript.Certified bs p drivers :=
  correct ok (evidence ok verified).2.2.1

theorem listener (ok : check bs = some (p,t,[10])) (goals : AllGoals p t)
    (entry : Coverage.Transcript.entryShape p = true) (m : Meaning) :
    @Coverage.Transcript.Parent m p drivers ↔ Coverage.Transcript.Obligations p drivers ∧
      Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨_,_,⟨base,eqs⟩,_,run⟩ := source ok
  rw [← run goals drivers]
  constructor
  · intro safe model _ cursor i mem
    cases List.mem_singleton.mp mem
    exact (Coverage.Transcript.parent entry).mpr
      (Coverage.Transcript.retain (N := model) entry safe) cursor
  intro left
  letI := base
  apply Coverage.Transcript.retain (M := base) entry
  exact (Coverage.Transcript.parent entry).mp fun cursor => left base eqs cursor 10 (by simp)

theorem verifiedListener (ok : check bs = some (p,t,[10]))
    (verified : Receipts.Table.verify bs observer profile base rows = some (d,q,u,ls))
    (entry : Coverage.Transcript.entryShape p = true) (m : Meaning) :
    @Coverage.Transcript.Parent m p drivers ↔ Coverage.Transcript.Obligations p drivers ∧
      Coverage.Transcript.Certified bs p drivers :=
  listener ok (evidence ok verified).2.2.1 entry m

#print axioms evidence
#print axioms verifiedCorrect
#print axioms listener
#print axioms verifiedListener
end Generated
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

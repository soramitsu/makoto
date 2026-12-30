import HostMixedReceiptServiceAnswers

/-! The public answers justify the generated rows and declarations.
    Execution additionally uses the service-specific checks on the same
    decoded program. Expose that dependency separately so no execution
    result is attributed to the answer table alone. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.ServiceSource
open NativeProof EvidenceReplay

def inspect (bs observer : Bytes) (r : WindowsContracts.Route) :
    Option (Document × Schema.Program × Packet × List Ukehi.Line) := do
  let (d,p,t,ls) ← audit bs observer
  guard (Services.permits r d p)
  return (d,p,t,ls)

variable {bs observer base : Bytes} {profile : String} {rows : List Bytes}
    {d : Document} {p : Schema.Program} {t : Packet} {ls : List Ukehi.Line}
    {r : WindowsContracts.Route}

theorem inspected : inspect bs observer r = some (d,p,t,ls) ↔
    audit bs observer = some (d,p,t,ls) ∧ Services.permits r d p = true := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,Static.guarded]
  constructor
  · rintro ⟨_,_,_,_,read,_,pass,rfl,rfl,rfl,rfl⟩
    exact ⟨read,pass⟩
  exact fun ⟨read,pass⟩ => ⟨_,_,_,_,read,(),pass,rfl,rfl,rfl,rfl⟩

theorem execution [m : Meaning] (read : Raw.decodeAll bs = some p)
    (service : Services.supported r = true) (check : Services.inspect r p = true)
    (eqs : Raw.Full.Goal.Follows p m) :
    ∀ next, HostReserve.VC.Package.AllGoals p next ∧ HostReserve.VC.Package.Correct p next ∧
      ∀ drivers, Coverage.AllGoals p next drivers ∧ Coverage.Correct bs p next drivers := by
  have host := (Services.exactHost read service).mp check
  intro next
  have all := WindowsContracts.goals eqs host next
  exact ⟨all,HostReserve.VC.Package.equivalent.mp all,
    fun _ => ⟨Coverage.liftTable all,Coverage.table read (Coverage.liftTable all)⟩⟩

theorem prepared (ok : inspect bs observer r = some (d,p,t,ls)) :
    ServiceAnswers.inspect bs observer = some (d,p,t,ls) ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧ Services.Ready bs r d p := by
  obtain ⟨seen,pass⟩ := inspected.mp ok
  have host := Services.ready (Table.readBack seen).1 pass
  exact ⟨ServiceAnswers.inspected.mpr ⟨seen,host.rules⟩,WindowsContracts.modeled host.host,host⟩

theorem source [m : Meaning] (ok : inspect bs observer r = some (d,p,t,ls))
    (eqs : Raw.Full.Goal.Follows p m) (answers : Binding.Answers p d.inventory ls) :
    Ordered p t ∧ HostReserve.VC.Package.Declarations p ∧
    (∀ i f, p.fns[i]? = some f → f.body.isSome = true →
      ∃ gs, HostQuestions.goals p f = some gs ∧ (i,gs) ∈ t.functions ∧ Wrapper.AllGoals p gs) ∧
    ∀ next, HostReserve.VC.Package.AllGoals p next ∧ HostReserve.VC.Package.Correct p next ∧
      ∀ drivers, Coverage.AllGoals p next drivers ∧ Coverage.Correct bs p next drivers := by
  obtain ⟨accepted,_,host⟩ := prepared ok
  have ordered := (ServiceAnswers.publicOnly accepted).2.2.2.2.mpr answers
  have read := (Table.readBack (inspected.mp ok).1).1
  refine ⟨ordered,Discharged.declarations host.plans ordered,?_,
    execution read host.service ((Services.exactHost read host.service).mpr host.host) eqs⟩
  intro i f slot present
  obtain ⟨gs,gen⟩ := Option.isSome_iff_exists.mp (host.generated i f slot present)
  exact ⟨gs,gen,ServiceAnswers.body accepted answers slot present gen⟩

theorem replayed (ok : Services.verify bs observer profile base rows r = some (d,p,t,ls)) :
    inspect bs observer r = some (d,p,t,ls) ∧
    ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls := by
  obtain ⟨tab,host,_⟩ := Services.checked ok
  have seen := inspected.mpr ⟨tab.audited,(Services.accepted.mp ok).2⟩
  refine ⟨seen,?_⟩
  intro m eqs
  letI : Meaning := m
  exact (tab.printed.bound.service host.rules).mp (tab.valid m eqs)

end Receipts.ServiceSource

#print axioms Receipts.ServiceSource.inspected
#print axioms Receipts.ServiceSource.execution
#print axioms Receipts.ServiceSource.prepared
#print axioms Receipts.ServiceSource.source
#print axioms Receipts.ServiceSource.replayed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText

import HostFlowDynamicMixed
import HostMixedReceiptServiceSource
import HostMixedReceiptListener

/-! Discharge the execution part of the mixed split by existing
    service checks. For Echo it is exactly the parent row, whose
    scheduler contract includes all reachable worker states. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared
open Schema Raw Full Raw.Full.Goal
open HostReserve.VC.Package (slot)
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {slots : List Nat} {drivers : Drivers}
    {i next : Nat} {full : Bool}

open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi

variable {observer base : List UInt8} {d : Document} {t : Packet} {ls : List Ukehi.Line}
    {profile : String} {rows : List (List UInt8)}

variable {r : WindowsContracts.Route}

theorem serviceRows [m : Meaning] (decoded : Raw.decodeAll bs = some p)
    (supported : Receipts.Services.supported r = true)
    (host : Receipts.Services.inspect r p = true) (eqs : Raw.Full.Goal.Follows p m) :
    Duties p slots next drivers := by
  have proof := Receipts.ServiceSource.execution decoded supported host eqs
  exact ⟨fun i _ => (proof next).2.1 i,
    fun cursor i _ => ((proof cursor).2.2 drivers).1 i⟩

theorem serviceProof (ok : mixed bs observer = some (d,p,t,ls))
    (supported : Receipts.Services.supported r = true)
    (host : Receipts.Services.inspect r p = true)
    (answers : ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls)
    (drivers : Drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨seen,_⟩ := parsed.mp ok
  have dec := (Receipts.Table.readBack (Receipts.ServiceAnswers.inspected.mp seen).1).1
  apply certify (next := 0) ok answers
  intro m eqs
  letI : Meaning := m
  exact serviceRows dec supported host eqs

def listener (p : Schema.Program) :=
  let expected := HostReserve.VC.Package.Echo.ordinary
  let actual := candidates p
  Receipts.Listener.onProgram p && actual.length == expected.length &&
    expected.all actual.contains && actual.all expected.contains

theorem listenerRows [m : Meaning] (ok : mixed bs observer = some (d,p,t,ls))
    (host : listener p = true) (eqs : Raw.Full.Goal.Follows p m) :
    Uniform (candidates p) p ∧
    (Duties p (candidates p) next drivers ↔
      ∀ cursor, Coverage.Transcript.Row p cursor drivers 10) := by
  obtain ⟨seen,guarded⟩ := parsed.mp ok
  have dec := (Receipts.Table.readBack (Receipts.ServiceAnswers.inspected.mp seen).1).1
  simp only [guardRows,Bool.and_eq_true] at guarded
  obtain ⟨⟨checked,decl⟩,_⟩ := guarded
  simp only [listener,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at host
  have echoed := (Receipts.Listener.exactEcho dec).mp host.1.1.1
  have raw := (Coverage.Transcript.checked echoed).2.1
  obtain ⟨_,_,_,_,verify⟩ := HostReserve.VC.Package.Echo.inspected raw
  have boundary := (verify m eqs).2
  have selected : Uniform (candidates p) p := by
    apply (rowsIff checked decl next).mpr
    exact fun i inside => (boundary.executed next i (host.2 i inside)).2
  refine ⟨selected,?_⟩
  rw [dutiesIff checked decl,and_iff_right selected]
  exact forall_congr' fun _ => Coverage.Transcript.reduce boundary

theorem listenerProof (ok : mixed bs observer = some (d,p,t,ls))
    (host : listener p = true)
    (answers : ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls)
    (parent : ∀ m, Raw.Full.Goal.Follows p m → ∀ cursor,
      @Coverage.Transcript.Row m p cursor drivers 10) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  apply certify (next := 0) ok answers
  intro m eqs
  letI : Meaning := m
  exact (listenerRows ok host eqs).2.mpr (parent m eqs)

#print axioms serviceRows
#print axioms serviceProof
#print axioms listenerRows
#print axioms listenerProof
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared

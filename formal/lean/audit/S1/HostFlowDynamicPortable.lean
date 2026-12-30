import HostFlowDynamicTablePass

/-! An accepted table needs no second receipt assumption to obtain
    document-free replay. Only discovery of the task entries remains. -/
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
open NativeProof EvidenceReplay
variable {p : Schema.Program} {t : Packet} {bs raw base : Bytes}
    {ids : List Nat} {drivers : Drivers} {rows : List Bytes} {profile : String}
    {g : Ukehi.Claim} {gs : List Ukehi.Claim}

variable {d : Document} {ls : List Ukehi.Line} {observer : Bytes}

theorem withoutObserver
    (ok : Receipts.Table.verify bs observer profile base rows = some (d,p,t,ls)) :
    replay bs profile base rows = some (p,t,ids) ↔ remaining p = some ids := by
  have tab := Receipts.Table.checked ok
  constructor
  · intro yes
    exact (accepted.mp (rechecked yes).1).2.2.2
  intro left
  have pass := tablePass ok
  simp only [Receipts.Table.verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,⟨localPass,_⟩,rfl,rfl,rfl,rfl⟩ := ok
  have eq := accepted.mpr ⟨tab.decoded,tab.generated,localPass,left⟩
  simp only [replay,eq,pass,guard,ite_true,pure,Option.bind_eq_bind,Option.bind_some]

theorem ordinary
    (ok : Receipts.Regular.verify bs observer profile base rows = some (d,p,t,ls)) :
    replay bs profile base rows = some (p,t,[]) ∧
      ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  simp only [Receipts.Regular.verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,table,_,permit,rfl,rfl,rfl,rfl⟩ := ok
  have hit := (withoutObserver (ids := []) table).mpr (by simp [remaining,permit])
  exact ⟨hit,complete hit⟩

#print axioms withoutObserver
#print axioms ordinary
end Generated
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

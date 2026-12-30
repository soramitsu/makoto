import HostFlowDynamicOfudaSource
import HostFlowDynamicPortable

/-! Relate verifier paths without trusting an observed table. For an
    already checked table in the same family, exact agreement of release
    metadata and successful task discovery characterize direct replay. -/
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

namespace Generated.Ofuda
open NativeProof EvidenceReplay

variable {p : Schema.Program} {t : Packet} {bs file : Bytes} {rows : List Bytes}
    {ids : List Nat} {depth budget : Nat} {h : Header} {ls : List Line}
    {d : Document} {observer : Bytes}

theorem reconstructed {seen : Ukehi.Inventory} {profile : Binding.Profile}
    (ok : bindLabels p t seen profile = some ls) :
    suggest p t profile = some seen := by
  cases profile with
  | one =>
    simp only [bindLabels,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,checked,_⟩ := ok
    obtain ⟨_,slot,same,_⟩ := Discharged.matched checked
    simp only [suggest,slot,Option.bind_eq_bind,Option.bind_some,Option.pure_def,same]
  | two =>
    simp only [bindLabels,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨rs,checked,_⟩ := ok
    obtain ⟨_,slot,decorated,same,_⟩ := Ukehi.admitted.mp checked
    simp only [suggest,slot,Option.bind_eq_bind,Option.bind_some,Option.pure_def,decorated,same]

theorem sameLabels (ok : Receipts.audit bs observer = some (d,p,t,ls))
    (version : h.family = Receipts.version d) :
    labels p t h = some ls ↔ d.package = h.package ∧
      d.inventory.goals.map (fun k => (k.id,k.cls)) = h.entries.map (fun r => (r.id,r.cls)) := by
  simp only [Receipts.audit,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,_,made,eq⟩ := ok
  cases eq
  obtain ⟨_,gen,tag,_⟩ := QuestionText.readIff.mp made
  have pkg : d.package = p.package := (aligned gen tag).header.1
  simp only [labels,version,reconstructed tag,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,beq_iff_eq,decide_eq_true_eq,pkg]
  constructor
  · rintro ⟨_,same,_,rfl,_,got,_,keys,_⟩
    exact ⟨same,keys⟩
  exact fun ⟨equal,keys⟩ => ⟨(),equal,_,rfl,_,tag,(),keys,rfl⟩

theorem sameHeaders {cs : List Cert}
    (recorded : Receipts.receive d h.profile h.base rows = some cs) :
    headers h rows = true ↔
    d.goals.mapM (Receipts.expected h.profile h.base) = some (h.entries.map h.ask) := by
  simp only [Receipts.receive,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at recorded
  obtain ⟨_,asked,_,parsed,_,same,rfl⟩ := recorded
  simp only [headers,parsed,Option.any_some,decide_eq_true_eq,asked,Option.some.injEq,same]

theorem fromTable (input : decode file = some h)
    (old : Receipts.Table.verify bs observer h.profile h.base rows = some (d,p,t,ls))
    (version : h.family = Receipts.version d) :
    verify bs file rows depth budget = some (p,t,ids,h,ls) ↔
      remaining p = some ids ∧ d.package = h.package ∧
      d.inventory.goals.map (fun k => (k.id,k.cls)) = h.entries.map (fun r => (r.id,r.cls)) ∧
      d.goals.mapM (Receipts.expected h.profile h.base) = some (h.entries.map h.ask) := by
  have tab := Receipts.Table.checked old
  obtain ⟨_,recorded⟩ := tab.recorded
  rw [verified,sameLabels tab.audited version,sameHeaders recorded]
  constructor
  · rintro ⟨_,asks,⟨pkg,keys⟩,pass⟩
    have check := (Automatic.rechecked.mp pass).1
    exact ⟨(Automatic.accepted.mp check).2.2.2,pkg,keys,asks⟩
  rintro ⟨left,pkg,keys,asks⟩
  exact ⟨input,asks,⟨pkg,keys⟩,Automatic.preserved ((withoutObserver old).mpr left) depth budget⟩

#print axioms reconstructed
#print axioms sameLabels
#print axioms sameHeaders
#print axioms fromTable
end Generated.Ofuda
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

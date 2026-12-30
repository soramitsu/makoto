import HostFlowDynamicOfudaFile
import HostFlowDynamicOfudaPosition

/-! A single byte-driven source theorem. No Ukehi document, profile,
    base, per-item identifier or externally supplied claim is needed.
    The host execution duties left by the source plan are unchanged. -/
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
open NativeProof EvidenceReplay CoreJson

variable {p : Schema.Program} {t : Packet} {bs file : Bytes} {rows : List Bytes}
    {ids : List Nat} {depth budget : Nat} {h : Header} {ls : List Line}
    {i : Nat} {r : Entry} {drivers : Drivers}

theorem fileAt (ok : decode file = some h) (pos : h.entries[i]? = some r) :
    ∃ j xs ev goal,
      Windows.CoreBytes.encode (file.length+1) j = some (Raw.pack file) ∧ project j = some h ∧
      field j "assumptions" = some (.arr []) ∧ field j "obligations" = some (.arr xs) ∧
      field j "summary" = some (.obj [("assumed",.nat 0),("open",.nat 0),
        ("proved",.nat h.entries.length),("total",.nat h.entries.length)]) ∧
      xs[i]? = some (.obj [("axioms",.arr []),("class",.str r.cls),("depends_on",.arr []),
        ("evidence",.str ev),("goal",.str goal),("id",.str r.id),("span",.str r.span),
        ("status",.str "proved")]) ∧ EvidenceRead.digest (.str goal) = some r.goal ∧
      EvidenceRead.digest (.str ev) = some r.evidence := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    packedEq] at ok
  obtain ⟨j,_,_,same,decoded⟩ := ok
  obtain ⟨_,_,_,_,xs,_,_,_,_,_,_,_,_,_,_,_,_,_,rows,items⟩ := unpack decoded
  obtain ⟨noneLeft,questions,counts⟩ := reported rows
  have lt : i < xs.length := by
    rw [← (indexed items).size]
    exact (List.getElem?_eq_some_iff.mp pos).choose
  have here := List.getElem?_eq_getElem lt
  obtain ⟨_,other,one⟩ := (indexed items).indexed i _ here
  cases Option.some.inj (pos.symm.trans other)
  obtain ⟨ev,goal,value,stamp,evidence⟩ := proved one
  rw [← (indexed items).size] at counts
  exact ⟨j,xs,ev,goal,same,decoded,noneLeft,questions,counts,
    here.trans (congrArg some value),stamp,evidence⟩

theorem source (ok : verify bs file rows depth budget = some (p,t,ids,h,ls)) :
    (∀ other, Represents file other ↔ other = h) ∧
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.package = h.package ∧ generate p = some t ∧
    (∃ seen, suggest p t h.family = some seen ∧ Aligned p t h.family seen ls) ∧
    (h.entries.map Entry.id).Nodup ∧ rows.length = h.entries.length ∧
    h.entries.length = (published t).length ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧ AllGoals p t ∧
    (∀ drivers, Pending p ids drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers) := by
  obtain ⟨input,_,hit,replay⟩ := verified.mp ok
  obtain ⟨one,gen,model,goals,run⟩ := Automatic.independent replay
  obtain ⟨pkg,⟨seen,chosen,a⟩,agree⟩ := bound gen hit
  have count : h.entries.length = (published t).length := by
    have eq := congrArg List.length agree
    simp only [List.length_map] at eq
    rw [← a.terms,List.length_map,eq]
  have nodup : (h.entries.map Entry.id).Nodup := by
    have eq := congrArg (List.map Prod.fst) agree
    simp only [List.map_map,Function.comp_def] at eq
    have no := a.unique
    rw [← a.labels,List.map_map] at no
    exact eq ▸ no
  exact ⟨unique input,one,pkg,gen,⟨_,chosen,a⟩,nodup,(Automatic.canonical replay).1.trans
    count.symm,count,model,goals,run⟩

theorem complete (ok : verify bs file rows depth budget = some (p,t,[],h,ls))
    (drivers : Drivers) : Coverage.Transcript.Certified bs p drivers :=
  Automatic.complete (verified.mp ok).2.2.2 drivers

theorem echo (ok : verify bs file rows depth budget = some (p,t,[10],h,ls))
    (shape : Coverage.Transcript.entryShape p = true) (m : Meaning) :
    @Coverage.Transcript.Parent m p drivers ↔ Coverage.Transcript.Obligations p drivers ∧
      Coverage.Transcript.Certified bs p drivers :=
  Automatic.echo (verified.mp ok).2.2.2 shape m

#print axioms fileAt
#print axioms source
#print axioms complete
#print axioms echo
end Generated.Ofuda
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

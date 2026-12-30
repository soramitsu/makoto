import HostFlowDynamicOfudaReplay

/-! Expose the obligations selected from the original JSON tree,
    including each reported status, summary counts and the exact
    fields whose values enter the ordered receipt check. -/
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

variable {h : Header} {j : J} {r : Entry} {xs : List J}

theorem unpack (ok : project j = some h) :
    ∃ pkg code tools stamp rows, field j "ofuda" = some (.nat 1) ∧
      field j "edition" = some (.str "2027") ∧ field j "stage" = some (.str "S0") ∧
      field j "package" = some pkg ∧ field pkg "kind" = some (.str "bin") ∧
      field pkg "name" = some (.str h.package) ∧ field j "codegen" = some code ∧
      field code "target" = some (.str h.target) ∧
      (h.target = "aarch64-pc-windows-msvc" ∨ h.target = "x86_64-pc-windows-msvc") ∧
      field j "toolchain" = some tools ∧ family tools = some h.family ∧
      field j "base" = some (.str stamp) ∧ EvidenceRead.digest (.str stamp) = some h.base ∧
      contents j = some rows ∧ rows.mapM entry = some h.entries := by
  unfold project at ok
  obtain ⟨_,version,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,edition,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,stage,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨pkg,package,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,kind,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,name,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨code,built,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,target,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,platform,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [Static.guarded,Bool.or_eq_true,beq_iff_eq] at platform
  obtain ⟨tools,toolchain,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,selected,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,stamp,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,bytes,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rows,content,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,items,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj ok
  exact ⟨pkg,code,tools,_,rows,version,edition,stage,package,kind,name,built,target,
    platform,toolchain,selected,stamp,bytes,content,items⟩

theorem reported (ok : contents j = some xs) :
    field j "assumptions" = some (.arr []) ∧ field j "obligations" = some (.arr xs) ∧
    field j "summary" = some (.obj [("assumed",.nat 0),("open",.nat 0),
      ("proved",.nat xs.length),("total",.nat xs.length)]) := by
  unfold contents at ok
  obtain ⟨_,assumptions,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,entries,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,counts,_,pass,rfl⟩ := ok
  unfold summary at pass
  split at pass <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at pass
  obtain ⟨rfl,rfl⟩ := pass
  exact ⟨assumptions,entries,counts⟩

theorem proved (ok : entry j = some r) :
    ∃ ev goal, j = .obj [("axioms",.arr []),("class",.str r.cls),("depends_on",.arr []),
        ("evidence",.str ev),("goal",.str goal),("id",.str r.id),("span",.str r.span),
        ("status",.str "proved")] ∧ EvidenceRead.digest (.str goal) = some r.goal ∧
      EvidenceRead.digest (.str ev) = some r.evidence := by
  unfold entry at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,digest,_,evidence,rfl⟩ := ok
  exact ⟨_,_,rfl,digest,evidence⟩

#print axioms unpack
#print axioms reported
#print axioms proved
end Generated.Ofuda
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

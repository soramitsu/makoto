import HostFlowDynamicIndependent

/-! Transfer any accepted full table to the document-free replay.
    The public goals, their order and the original proof bytes are
    unchanged. Extra and missing witnesses are both refused. -/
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
    {cs : List EvidenceReplay.Cert}

theorem sameCount (read : Receipts.receive d profile base rows = some cs) :
    rows.length = d.goals.length := by
  simp only [Receipts.receive,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at read
  obtain ⟨_,asks,_,parsed,_,same,rfl⟩ := read
  rw [← (indexed parsed).size,← (indexed asks).size,← same,List.length_map]

theorem alignedPass {n : Nat} (rawCount : rows.length = n) (pubCount : gs.length = n)
    (positions : ∀ i, i < n → ∃ raw g, rows[i]? = some raw ∧ gs[i]? = some g ∧
      replayClaim p profile base raw g = true) :
    rowsPass p profile base rows gs = true := by
  induction n generalizing rows gs with
  | zero =>
    rw [List.length_eq_zero_iff.mp rawCount,List.length_eq_zero_iff.mp pubCount]
    rfl
  | succ n ih =>
    cases rows with
    | nil => contradiction
    | cons raw rs =>
      cases gs with
      | nil => contradiction
      | cons g more =>
        obtain ⟨_,_,r,a,head⟩ := positions 0 (Nat.zero_lt_succ _)
        simp only [List.getElem?_cons_zero,Option.some.injEq] at r a
        subst_vars
        rw [rowsPass,head,Bool.true_and]
        exact ih (Nat.succ.inj rawCount) (Nat.succ.inj pubCount)
          fun i bound => positions (i+1) (Nat.succ_lt_succ bound)

theorem tablePass (ok : Receipts.Table.verify bs observer profile base rows = some (d,p,t,ls)) :
    rowsPass p profile base rows (published t) = true := by
  have tab := Receipts.Table.checked ok
  obtain ⟨cs,receipt⟩ := tab.recorded
  have size : (published t).length = d.goals.length := by
    have labels := congrArg List.length tab.printed.bound.labels
    simp only [Document.inventory,List.length_map] at labels
    rw [← tab.printed.bound.terms,List.length_map,labels]
  apply alignedPass (sameCount receipt) size
  intro i bound
  have pos := List.getElem?_eq_getElem bound
  obtain ⟨raw,c,goal,g,atRaw,_,parsed,_,_,expected,pub,line,_⟩ :=
    Receipts.fromRelease tab.audited receipt pos
  have done := Receipts.Subgoals.answered tab.replayed pos
  have agree := Receipts.Subgoals.total.agrees (p := p) atRaw line
  refine ⟨raw,g,atRaw,pub,?_⟩
  have key : c.profile = profile := congrArg Expected.profile expected
  have stamp : c.base = base := congrArg Expected.base expected
  simp only [replayClaim,parsed,Option.any_some,key,stamp,beq_self_eq_true,agree,done,Bool.and_self]

#print axioms sameCount
#print axioms alignedPass
#print axioms tablePass
end Generated
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

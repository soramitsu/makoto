import HostMixedReceiptRemainder

/-! Try each distinct arithmetic projection once per receipt. Keep the
    exact declaration order, claim and premises in the comparison.
    The executable result is equal to that of the separate attempts. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Combined
open NativeProof EvidenceReplay

abbrev Key := Option Nat × Raw.Full.Goal.Class × List Var × List Term × Term

def key (g : Obligation) : Key := (g.site,g.cls,g.binders,g.hyps,g.claim)

def decode (k : Key) : Obligation := ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2⟩

def inputs (interval : Bool) (g : Obligation) : List Obligation :=
  [true,false].filterMap fun signs => Intervals.project interval signs g

def choices (interval : Bool) (g : Obligation) : List Obligation :=
  let after := Sequences.question g
  inputs interval g ++ if g.claim = after.claim ∧ g.hyps = after.hyps then [] else inputs interval after

def once (raw : Bytes) (gs : List Obligation) : Bool :=
  (gs.map key).eraseDups.any fun k => bounded.check raw (decode k)

def supported (raw : Bytes) : Bool :=
  (EvidenceRead.read raw).any fun c => decide (c.translation = .bounds ∨ c.translation = .direct)

def bounds (raw : Bytes) : Bool :=
  (EvidenceRead.read raw).any fun c => decide (c.translation = .bounds)

def checked (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  supported raw && once raw (choices (bounds raw) (dutyOf g))

theorem unique (raw : Bytes) (gs : List Obligation) :
    once raw gs = gs.any (bounded.check raw) := by
  rw [Bool.eq_iff_iff]
  simp only [once,List.any_eq_true,List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨_,⟨x,inGs,rfl⟩,pass⟩
    exact ⟨x,inGs,pass⟩
  rintro ⟨x,inGs,pass⟩
  exact ⟨key x,⟨x,inGs,rfl⟩,pass⟩

theorem projected (raw : Bytes) (g : Ukehi.Claim) :
    (inputs (bounds raw) (dutyOf g)).any (bounded.check raw) = assess raw g := by
  rw [Bool.eq_iff_iff]
  simp only [inputs,bounds,assess,List.any_eq_true,List.mem_filterMap,Option.any_eq_true]
  constructor
  · rintro ⟨x,⟨b,m,h⟩,ok⟩
    exact ⟨b,m,x,h,ok⟩
  rintro ⟨b,m,x,h,ok⟩
  exact ⟨x,⟨b,m,h⟩,ok⟩

theorem result (raw : Bytes) (g : Ukehi.Claim) :
    (choices (bounds raw) (dutyOf g)).any (bounded.check raw) =
      (assess raw g || Sequences.again raw g) := by
  simp only [choices,List.any_append,projected,Sequences.again]
  split
  · rfl
  rw [← projected raw (.obligation _)]
  rfl

theorem unsupported {raw : Bytes} (off : supported raw = false) (g : Obligation) :
    bounded.check raw g = false := by
  have refusal : Raw.Full.Goal.Package.fromFile raw g = none := by
    unfold supported at off
    cases seen : EvidenceRead.read raw with
    | none => simp [Raw.Full.Goal.Package.fromFile,seen]
    | some c =>
      rw [seen] at off
      simp only [Option.any_some,decide_eq_false_iff_not,not_or] at off
      simp [Raw.Full.Goal.Package.fromFile,seen,off.1,off.2,guard]
  simp [bounded,refusal]

theorem equivalent (raw : Bytes) (g : Ukehi.Claim) :
    checked raw g = (assess raw g || Sequences.again raw g) := by
  rw [checked,unique,← result]
  cases ok : supported raw with
  | true => rfl
  | false => simp [unsupported ok]

def run (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  checked raw g || Consequences.replay raw g

theorem agrees (rows : List Bytes) (ls : List Ukehi.Line) (i : Nat) {raw : Bytes}
    {k : Ukehi.Label} {g : Ukehi.Claim}
    (row : rows[i]? = some raw) (line : ls[i]? = some (k,g)) :
    run raw g = singleton.accepts rows ls i := by
  simp only [run,equivalent,Additional.accepts,singleton,Sequences.accepts,answer,row,line]
end Receipts.Combined

#print axioms Receipts.Combined.unique
#print axioms Receipts.Combined.projected
#print axioms Receipts.Combined.result
#print axioms Receipts.Combined.unsupported
#print axioms Receipts.Combined.equivalent
#print axioms Receipts.Combined.agrees
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText

import HostMixedReceiptSequence

/-! Add the sequence rules as a separate replay path. An earlier success
    stays a success. For every new success the exact same original
    certificate, including weights, must answer the stronger question. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Sequences
open NativeProof EvidenceReplay

def again (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  let before := dutyOf g
  let after := question before
  if before.claim = after.claim ∧ before.hyps = after.hyps then false
  else assess raw (.obligation after)

theorem additional {raw : Bytes} {g : Ukehi.Claim} (checked : again raw g = true) :
    ∀ (p : Schema.Program) (m : Meaning), @Ukehi.Claim.valid m p g := by
  intro p m
  letI : Meaning := m
  simp only [again] at checked
  split at checked
  · contradiction
  exact asDuty.mp (justified (assessed checked p m))

def accepts (rows : List Bytes) (ls : List Ukehi.Line) (i : Nat) : Bool :=
  answer rows ls i ||
    match rows[i]?, ls[i]? with
    | some raw, some (_,g) => again raw g
    | _,_ => false

variable {bs observer base : Bytes} {d : Document} {p : Schema.Program}
    {t : Packet} {ls : List Ukehi.Line} {rows : List Bytes} {profile : String}
    {cs : List EvidenceReplay.Cert} {i : Nat} {q : Observed}

theorem retained (old : answer rows ls i = true) : accepts rows ls i = true := by
  simp [accepts,old]

theorem discharged (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs)
    (pos : d.goals[i]? = some q) (yes : accepts rows ls i = true) :
    ∃ raw c digest g, rows[i]? = some raw ∧ cs[i]? = some c ∧
      EvidenceRead.read raw = some c ∧ EvidenceWire.canonical c = some raw ∧
      EvidenceRead.digest (.str q.digest) = some digest ∧
      c.toExpected = ⟨profile,base,q.key.id,digest⟩ ∧
      (published t)[i]? = some g ∧ ls[i]? = some (q.key,g) ∧
      lookup ls q.key.id = [(q.key,g)] ∧ render p (q.key,g) = some q.text ∧
      ∀ m, @Ukehi.Claim.valid m p g := by
  obtain ⟨raw,c,goal,g,atRaw,item,parsed,exactBytes,ref,identity,pub,line,unique,text,proved⟩ :=
    fromRelease ok recorded pos
  refine ⟨raw,c,goal,g,atRaw,item,parsed,exactBytes,ref,identity,pub,line,unique,text,?_⟩
  simp only [accepts,atRaw,line,Bool.or_eq_true] at yes
  rcases yes with old | other
  · exact proved old
  exact additional other p

def Open [Meaning] (p : Schema.Program) (rows : List Bytes) (d : Document)
    (ls : List Ukehi.Line) : Prop :=
  ∀ (i : Nat) (q : Observed), d.goals[i]? = some q → accepts rows ls i = false →
    ∃ g, lookup ls q.key.id = [(q.key,g)] ∧ g.valid p

theorem reduce [Meaning] (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs) :
    Pending p rows d ls ↔ Open p rows d ls := by
  constructor
  · intro original j seen atGoal pending
    exact original j seen atGoal (by
      cases eq : answer rows ls j with
      | false => rfl
      | true => rw [retained eq] at pending; contradiction)
  intro rest j seen here _
  cases hit : accepts rows ls j with
  | false => exact rest j seen here hit
  | true =>
    obtain ⟨_,_,_,g,_,_,_,_,_,_,_,_,lookup,_,valid⟩ := discharged ok recorded here hit
    exact ⟨g,lookup,valid inferInstance⟩

theorem remaining [Meaning] (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs) :
    Ordered p t ↔ Open p rows d ls ∧ ∀ g ∈ extra t, g.Valid p := by
  rw [Receipts.remaining ok recorded,reduce ok recorded]

theorem services [Meaning] (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs) (v : version d = .two) :
    Ordered p t ↔ Open p rows d ls := by
  rw [Receipts.services ok recorded v,reduce ok recorded]

end Receipts.Sequences

#print axioms Receipts.Sequences.additional
#print axioms Receipts.Sequences.retained
#print axioms Receipts.Sequences.discharged
#print axioms Receipts.Sequences.reduce
#print axioms Receipts.Sequences.remaining
#print axioms Receipts.Sequences.services
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText

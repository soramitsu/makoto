import HostMixedReceiptSingleton

/-! Additional independent checks can remove public questions from the
    remaining list only after proving the original claim, for every
    interpretation. Preserve the internal duties of rules v1. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts
open NativeProof EvidenceReplay

structure Additional where
  check : Bytes → Ukehi.Claim → Bool
  sound : ∀ {raw g}, check raw g = true →
    ∀ (p : Schema.Program) (m : Meaning), @Ukehi.Claim.valid m p g

def singleton : Additional where
  check := Consequences.replay
  sound := by
    intro raw g ok
    obtain ⟨_,_,_,valid⟩ := Consequences.checkedBytes ok
    exact valid

namespace Additional
variable (r : Additional)

def accepts (rows : List Bytes) (ls : List Ukehi.Line) (i : Nat) : Bool :=
  Sequences.accepts rows ls i ||
    match rows[i]?, ls[i]? with
    | some raw, some (_,g) => r.check raw g
    | _,_ => false

variable {bs observer base : Bytes} {d : Document} {p : Schema.Program}
    {t : Packet} {ls : List Ukehi.Line} {rows : List Bytes} {profile : String}
    {cs : List EvidenceReplay.Cert} {i : Nat} {q : Observed}

theorem retained (old : Sequences.accepts rows ls i = true) : r.accepts rows ls i = true := by
  simp [accepts,old]

theorem discharged (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs)
    (pos : d.goals[i]? = some q) (yes : r.accepts rows ls i = true) :
    ∃ raw c digest g, rows[i]? = some raw ∧ cs[i]? = some c ∧
      EvidenceRead.read raw = some c ∧ EvidenceWire.canonical c = some raw ∧
      EvidenceRead.digest (.str q.digest) = some digest ∧
      c.toExpected = ⟨profile,base,q.key.id,digest⟩ ∧
      (published t)[i]? = some g ∧ ls[i]? = some (q.key,g) ∧
      lookup ls q.key.id = [(q.key,g)] ∧ render p (q.key,g) = some q.text ∧
      ∀ m, @Ukehi.Claim.valid m p g := by
  simp only [accepts,Bool.or_eq_true] at yes
  rcases yes with old | other
  · exact Sequences.discharged ok recorded pos old
  obtain ⟨raw,c,goal,g,atRaw,item,parsed,exactBytes,ref,identity,pub,line,unique,text,_⟩ :=
    fromRelease ok recorded pos
  simp only [atRaw,line] at other
  exact ⟨raw,c,goal,g,atRaw,item,parsed,exactBytes,ref,identity,pub,line,unique,text,r.sound other p⟩

def Open [Meaning] (p : Schema.Program) (rows : List Bytes) (d : Document)
    (ls : List Ukehi.Line) : Prop :=
  ∀ (i : Nat) (q : Observed), d.goals[i]? = some q → r.accepts rows ls i = false →
    ∃ g, lookup ls q.key.id = [(q.key,g)] ∧ g.valid p

theorem reduce [Meaning] (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs) :
    Sequences.Open p rows d ls ↔ r.Open p rows d ls := by
  constructor
  · intro original j seen atGoal pending
    exact original j seen atGoal (by
      cases eq : Sequences.accepts rows ls j with
      | false => rfl
      | true => rw [r.retained eq] at pending; contradiction)
  intro rest j seen here _
  cases hit : r.accepts rows ls j with
  | false => exact rest j seen here hit
  | true =>
    obtain ⟨_,_,_,g,_,_,_,_,_,_,_,_,lookup,_,valid⟩ := r.discharged ok recorded here hit
    exact ⟨g,lookup,valid inferInstance⟩

theorem remaining [Meaning] (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs) :
    Ordered p t ↔ r.Open p rows d ls ∧ ∀ g ∈ extra t, g.Valid p := by
  rw [Sequences.remaining ok recorded,r.reduce ok recorded]

theorem services [Meaning] (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs) (v : version d = .two) :
    Ordered p t ↔ r.Open p rows d ls := by
  rw [Sequences.services ok recorded v,r.reduce ok recorded]

end Additional
end Receipts

#print axioms Receipts.singleton
#print axioms Receipts.Additional.retained
#print axioms Receipts.Additional.discharged
#print axioms Receipts.Additional.reduce
#print axioms Receipts.Additional.remaining
#print axioms Receipts.Additional.services
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText

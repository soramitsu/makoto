import HostFlowDynamicGeneratedReceipt

/-! Replay against a regenerated claim without a document, statement
    label, or a supplied description of its proposition. Check the
    profile and base independently of the mathematical conclusion. -/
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

theorem checkedClaim (yes : Receipts.Subgoals.total.run p raw g = true) :
    ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  let k : Ukehi.Label := ⟨"","","",""⟩
  rw [Receipts.Subgoals.total.agrees (rows := [raw]) (ls := [(k,g)]) (i := 0)
    (k := k) rfl rfl] at yes
  simp only [Receipts.Modeled.accepts,Receipts.Additional.accepts,
    Receipts.Sequences.accepts,Receipts.answer,List.getElem?_cons_zero,Bool.or_eq_true] at yes
  intro m eqs
  rcases yes with ((a|b)|c)|d
  · exact Receipts.assessed a p m
  · exact Receipts.Sequences.additional b p m
  · exact Receipts.Order.joined.sound c p m
  exact Receipts.Subgoals.total.sound d m eqs

def replayClaim (p : Schema.Program) (profile : String) (base : Bytes) (raw : Bytes)
    (g : Ukehi.Claim) : Bool :=
  (EvidenceRead.read raw).any fun c =>
    c.profile == profile && c.base == base && Receipts.Subgoals.total.run p raw g

theorem claimValidity (yes : replayClaim p profile base raw g = true) :
    (∃ c, EvidenceRead.read raw = some c ∧ EvidenceWire.canonical c = some raw ∧
      c.profile = profile ∧ c.base = base) ∧
    ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  simp only [replayClaim,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨c,parsed,⟨same,key⟩,valid⟩ := yes
  exact ⟨⟨c,parsed,EvidenceRead.exact_bytes _ _ parsed,same,key⟩,checkedClaim valid⟩

#print axioms checkedClaim
#print axioms claimValidity
end Generated
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan

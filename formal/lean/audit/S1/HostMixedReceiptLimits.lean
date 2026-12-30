import HostMixedReceiptMidpoint

/-! For a bounds selector, the singleton branch may be reconstructed
    only after proving the claim. The serialized weights still have to
    pass the same kernel, including for masks and midpoint expressions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Limits

open NativeProof EvidenceReplay

def extra (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  (EvidenceRead.read raw).any fun c =>
    decide (c.translation = .bounds) &&
      decide (EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical BoundsReceipt.route
        Consequences.kernel c.toExpected (prove (dutyOf g)) raw = some ())

theorem justified {raw : Bytes} {g : Ukehi.Claim} (yes : extra raw g = true) :
    ∀ (p : Schema.Program) (m : Meaning), @Ukehi.Claim.valid m p g := by
  simp only [extra,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨_,_,_,pass⟩ := yes
  obtain ⟨_,_,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ pass
  intro p m
  letI : Meaning := m
  exact asDuty.mp (valid (BoundsReceipt.selected _ _ _ success.regenerated).2)

def joined : Additional where
  check raw g := Operands.joined.check raw g || extra raw g
  sound := by
    intro raw g yes
    rcases (Bool.or_eq_true _ _).mp yes with old | hit
    · exact Operands.joined.sound old
    exact justified hit

def run (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  Operands.run raw g || extra raw g

theorem agrees (rows : List Bytes) (ls : List Ukehi.Line) (i : Nat) {raw : Bytes}
    {k : Ukehi.Label} {g : Ukehi.Claim}
    (row : rows[i]? = some raw) (line : ls[i]? = some (k,g)) :
    run raw g = joined.accepts rows ls i := by
  rw [run,Operands.agrees rows ls i row line]
  simp only [Additional.accepts,joined,row,line,Bool.or_assoc]

theorem retained {rows : List Bytes} {ls : List Ukehi.Line} {i : Nat}
    (old : Operands.joined.accepts rows ls i = true) : joined.accepts rows ls i = true := by
  simp only [Additional.accepts,Bool.or_eq_true] at old
  rcases old with keep | pass
  · exact joined.retained keep
  simp only [Additional.accepts,joined,Bool.or_eq_true]
  right
  split at pass <;> try contradiction
  simp [pass]

end Receipts.Limits

#print axioms Receipts.Limits.justified
#print axioms Receipts.Limits.joined
#print axioms Receipts.Limits.agrees
#print axioms Receipts.Limits.retained
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText

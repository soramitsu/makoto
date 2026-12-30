import HostMixedReceiptSplice

/-! Independent semantic proof and serialized evidence replay for
    congruence and contextual selectors. Preserve earlier successes
    and the exact remaining duties of each ordered table. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Agreement

open NativeProof EvidenceReplay

def discharge (g : Obligation) : Bool :=
  prove g || review g || inspect g

theorem discharged [Meaning] {p : Schema.Program} {g : Obligation}
    (yes : discharge g = true) : g.Valid p := by
  simp only [discharge,Bool.or_eq_true] at yes
  rcases yes with (base | step) | write
  · exact valid base
  · exact reviewed step
  exact inspected write

def extra (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  (EvidenceRead.read raw).any fun c =>
    decide (c.translation = .congruence ∨ c.translation = .contextual) &&
      decide (EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical Consequences.route
        Consequences.kernel c.toExpected (discharge (dutyOf g)) raw = some ())

theorem justified {raw : Bytes} {g : Ukehi.Claim} (yes : extra raw g = true) :
    ∀ (p : Schema.Program) (m : Meaning), @Ukehi.Claim.valid m p g := by
  simp only [extra,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨_,_,_,pass⟩ := yes
  obtain ⟨_,_,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ pass
  intro p m
  letI : Meaning := m
  exact asDuty.mp (discharged (Consequences.selected success.regenerated).2.1)

def joined : Additional where
  check raw g := Limits.joined.check raw g || extra raw g
  sound := by
    intro raw g yes
    rcases (Bool.or_eq_true _ _).mp yes with old | hit
    · exact Limits.joined.sound old
    exact justified hit

def run (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  Limits.run raw g || extra raw g

theorem agrees (rows : List Bytes) (ls : List Ukehi.Line) (i : Nat) {raw : Bytes}
    {k : Ukehi.Label} {g : Ukehi.Claim}
    (row : rows[i]? = some raw) (line : ls[i]? = some (k,g)) :
    run raw g = joined.accepts rows ls i := by
  rw [run,Limits.agrees rows ls i row line]
  simp only [Additional.accepts,joined,row,line,Bool.or_assoc]

theorem retained {rows : List Bytes} {ls : List Ukehi.Line} {i : Nat}
    (old : Limits.joined.accepts rows ls i = true) : joined.accepts rows ls i = true := by
  simp only [Additional.accepts,Bool.or_eq_true] at old
  rcases old with keep | pass
  · exact joined.retained keep
  simp only [Additional.accepts,joined,Bool.or_eq_true]
  right
  split at pass <;> try contradiction
  simp [pass]

end Receipts.Agreement

#print axioms Receipts.Agreement.discharged
#print axioms Receipts.Agreement.justified
#print axioms Receipts.Agreement.joined
#print axioms Receipts.Agreement.agrees
#print axioms Receipts.Agreement.retained
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText

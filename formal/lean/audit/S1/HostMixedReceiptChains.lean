import HostMixedReceiptStore

/-! Recheck a bounds receipt on the selected premises with the same
    declarations, formula depth, original bytes, checker and selector.
    The saved interval table changes no checker result. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Operands

open NativeProof
open Raw.Full.Goal.Cert

def replay (raw : Bytes) (g : Obligation) : Bool :=
  (EvidenceRead.read raw).any fun c =>
    (Raw.Full.Goal.Cert.question id (fun _ => true) 8 g).any fun q =>
      decide (EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical BoundsReceipt.route
        (MixedReceipt.invoke Steps.checker 300000) c.toExpected (Saved.establish q 7) raw = some ())

theorem replayed [Meaning] {p : Schema.Program} {raw : Bytes} {g : Obligation}
    (pass : replay raw g = true) : g.Valid p := by
  simp only [replay,Option.any_eq_true,decide_eq_true_eq] at pass
  obtain ⟨c,_,q,made,ok⟩ := pass
  rw [Saved.identical] at ok
  let cert : Certificate := {bytes := raw, expected := c.toExpected, depth := 8, kernelFuel := 300000}
  apply Bounds.Product.certified Steps.checker (c := cert)
  unfold Bounds.Product.covers
  change (match Raw.Full.Goal.Cert.question id (fun _ => true) 8 g with
    | some q => decide (Bounds.Product.replay Steps.checker cert q = some ())
    | none => false) = true
  rw [made]
  exact decide_eq_true ok

def extra (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  Combined.bounds raw && (projected 64 (dutyOf g)).any (replay raw)

theorem justified {raw : Bytes} {g : Ukehi.Claim} (yes : extra raw g = true) :
    ∀ (p : Schema.Program) (m : Meaning), @Ukehi.Claim.valid m p g := by
  simp only [extra,Bool.and_eq_true,Option.any_eq_true] at yes
  obtain ⟨_,_,made,ok⟩ := yes
  intro p m
  letI : Meaning := m
  exact asDuty.mp (preserved made (replayed ok))

def joined : Additional where
  check raw g := Consequences.replay raw g || extra raw g
  sound := by
    intro raw g yes
    rcases (Bool.or_eq_true _ _).mp yes with old | hit
    · exact singleton.sound old
    exact justified hit

def run (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  Combined.run raw g || extra raw g

theorem agrees (rows : List Bytes) (ls : List Ukehi.Line) (i : Nat) {raw : Bytes}
    {k : Ukehi.Label} {g : Ukehi.Claim}
    (row : rows[i]? = some raw) (line : ls[i]? = some (k,g)) :
    run raw g = joined.accepts rows ls i := by
  rw [run,Combined.agrees rows ls i row line]
  simp only [Additional.accepts,singleton,joined,row,line,Bool.or_assoc]

theorem retained {rows : List Bytes} {ls : List Ukehi.Line} {i : Nat}
    (old : singleton.accepts rows ls i = true) : joined.accepts rows ls i = true := by
  simp only [Additional.accepts,singleton,Bool.or_eq_true] at old
  rcases old with keep | pass
  · exact joined.retained keep
  simp only [Additional.accepts,joined,Bool.or_eq_true]
  right
  split at pass <;> try contradiction
  simp [pass]

end Receipts.Operands

#print axioms Receipts.Operands.replayed
#print axioms Receipts.Operands.justified
#print axioms Receipts.Operands.joined
#print axioms Receipts.Operands.agrees
#print axioms Receipts.Operands.retained
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText

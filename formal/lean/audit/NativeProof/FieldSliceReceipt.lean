import audit.NativeProof.FieldSliceBounds
import audit.NativeProof.MixedReceipt
import audit.NativeProof.EvidencePreparation
import audit.NativeProof.EvidenceRead

/-! A successful direct receipt requires the specialized prepared
profile, the actual selected field length, both regenerated branches,
and checked weights in the exact order of the released bytes. -/
namespace NativeProof.FieldSlice.Receipt
open EvidenceReplay

def prepared (bytes : Bytes) : Option Cert := do
  let c ← EvidenceRead.read bytes
  guard (EvidencePreparation.select EvidenceSource.profile4 c.profile c.prepared = some .field_slice)
  return c

theorem profile {bytes : Bytes} {c : Cert} (routed : prepared bytes = some c) :
    c.profile = EvidenceSource.fieldSlice ∧ c.prepared = true := by
  simp only [prepared,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at routed
  obtain ⟨e,_,_,yes,rfl⟩ := routed
  have chosen : EvidencePreparation.select EvidenceSource.profile4 e.profile e.prepared =
      some .field_slice := by simpa [guard] using yes
  have only := EvidencePreparation.selected EvidenceSource.profile4 e.profile e.prepared
  simp [chosen] at only
  grind

def matrices (second : Bool) : Option (Nat × Branches) := do
  let n ← seek (Bounds.window second).path Bounds.visits Bounds.hypotheses
  return (5,Bounds.branches second n)

theorem chosen (second : Bool) :
    matrices second = some (5,Bounds.branches second 6) := by
  simp [matrices,Bounds.selected]

def replay (second : Bool) (kernel : DirectAffineGoal.Kernel)
    (expected : Expected) (bytes : Bytes) : Option Unit :=
  MixedReceipt.replayPrepared (matrices second) kernel 2048 prepared expected bytes

theorem checked {second : Bool} {kernel : DirectAffineGoal.Kernel}
    {expected : Expected} {bytes : Bytes} (ok : replay second kernel expected bytes = some ()) :
    ∀ v, Holds v Bounds.hypotheses → claim (Bounds.window second) v := by
  obtain ⟨c,width,rows,_,_,_,_,ran,accepted⟩ :=
    MixedReceipt.prepared_contents _ _ _ _ _ _ ok
  rw [chosen] at ran
  cases ran
  exact Bounds.checked second 6 kernel (Bounds.selected second)
    (MixedReceipt.accepted kernel _ _ _ _ accepted)

theorem wrongRoute :
    EvidencePreparation.select EvidenceSource.profile4 EvidenceSource.fieldSlice false = none ∧
    EvidencePreparation.select EvidenceSource.profile EvidenceSource.fieldSlice true = none ∧
    EvidencePreparation.select EvidenceSource.profile4 EvidenceSource.vectorSlice true ≠
      some .field_slice := by decide +kernel

end NativeProof.FieldSlice.Receipt

import BorrowCertIndex1

/-! Changes that leave valid JSON are also tested. One replaces only the
multipliers of the accepted fan disjointness certificate, keeping all 22
row positions, the translation, profile and original identity. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates
open NativeProof EvidenceReplay FieldSlice

set_option maxRecDepth 131072
set_option maxHeartbeats 18000000

private def changed : Cert :=
  {witness8 with toExpected := Index1.identities.g8, weights := [List.replicate 22 0]}
def corrupted : Bytes := EvidenceWire.render changed

theorem changedDecodes : EvidenceRead.read corrupted = some changed :=
  EvidenceRoundtrip.read_canonical changed corrupted rfl rfl (by decide +kernel)

theorem zeroWeights : replay fan Index1.identities.g8 corrupted = none := by
  cases verdict : replay fan Index1.identities.g8 corrupted with
  | none => rfl
  | some u =>
    cases u
    obtain ⟨c,parsed,_,_,_,_,_,_,checked⟩ := contents verdict
    rw [changedDecodes] at parsed
    cases parsed
    have bad : MixedReceipt.check kernel 2048 fan.width fan.rows changed.weights = false := by
      decide +kernel
    rw [bad] at checked
    contradiction

theorem altered : corrupted ≠ Index1.files.g8 := by
  intro eq
  have bad := zeroWeights
  rw [eq,Index1.accepted8] at bad
  contradiction

theorem trailing :
    replay (finalWrite 1) Index1.identities.g12 (Index1.files.g12 ++ [32]) = none :=
  EvidenceRoundtrip.extended_rejected _ _ [32] (by decide) Index1.canonical12 _ _ _ _ _

theorem wrongSide :
    Receipt.replay true kernel Index1.identities.g9 Index1.files.g9 = none := by
  unfold Receipt.replay MixedReceipt.replayPrepared accept Receipt.prepared
  rw [Index1.decoded9,Receipt.chosen]
  decide +kernel

theorem reordered :
    replay readBack Index1.identities.g13 Index1.files.g12 = none := by
  cases verdict : replay readBack Index1.identities.g13 Index1.files.g12 with
  | none => rfl
  | some u =>
    cases u
    obtain ⟨c,parsed,eq,_⟩ := contents verdict
    rw [Index1.decoded12] at parsed
    cases parsed
    have bad : Index1.identities.g12.id ≠ Index1.identities.g13.id := by decide +kernel
    exact False.elim (bad (congrArg Expected.id eq))

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates

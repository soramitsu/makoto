import audit.NativeProof.MixedReceipt
import audit.NativeProof.EvidenceRoundtrip

namespace NativeProof.DirectBranchReceipt
open EvidenceReplay

def certificate (e : Expected) (a b : Weights) : Cert := ⟨e,.direct,[],[],[],[a,b],false⟩

/-- The two vectors are decoded in order from the canonical release bytes.
Each corresponding packed matrix must pass the pinned interpreter. -/
theorem verdict (k : DirectAffineGoal.Kernel) (fuel width : Nat) (rows : Branches)
    (e : Expected) (bytes : Bytes) (a b : Weights) (m n : Matrix)
    (base : e.base.length = 32) (goal : e.goal.length = 32)
    (fits : bytes.length ≤ EvidenceSource.byteLimit)
    (encoded : EvidenceWire.canonical (certificate e a b) = some bytes)
    (packed : MixedReceipt.pack width rows = some [m,n]) :
    MixedReceipt.replayPrepared (some (width,rows)) k fuel EvidenceRead.read e bytes =
      (if MixedReceipt.invoke k fuel m a && MixedReceipt.invoke k fuel n b then some () else none) := by
  have decoded := EvidenceRoundtrip.read_canonical (certificate e a b) bytes base goal encoded
  have same : EvidenceSource.identityFields.all (matchesField (certificate e a b).toExpected e) = true := by
    simp [certificate,EvidenceSource.identityFields,matchesField]
  unfold MixedReceipt.replayPrepared
  simp only [accept,decoded,guard,fits,if_true,pure,bind,Option.bind_some,same,encoded,beq_self_eq_true]
  change (MixedReceipt.pack width rows).bind _ = _
  rw [packed]
  change guard ((MixedReceipt.invoke k fuel m a && (MixedReceipt.invoke k fuel n b && true)) = true) = _
  simp [guard]
  split <;> rfl

/-- A cover derived from the original source contradicts the accepted receipt
under the same assignment and projected width. -/
theorem refutes (k : DirectAffineGoal.Kernel) (fuel : Nat) (xs : List Int) (rows : Branches)
    (e : Expected) (bytes : Bytes)
    (ok : MixedReceipt.replayPrepared (some (xs.length,rows)) k fuel EvidenceRead.read e bytes = some ())
    (covered : Covered xs rows) : False := by
  obtain ⟨c,_,_,_,_,_,_,h,yes⟩ := MixedReceipt.prepared_contents _ _ _ _ _ _ ok
  cases h
  obtain ⟨b,mem,passes⟩ := covered
  exact DirectAffineGoal.accepted_refutes k xs rows (MixedReceipt.accepted _ _ _ _ c.weights yes) b mem passes

end NativeProof.DirectBranchReceipt

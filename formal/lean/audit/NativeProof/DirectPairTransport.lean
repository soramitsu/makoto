import audit.NativeProof.DirectPairReceipt
import audit.NativeProof.Prefix

namespace NativeProof.DirectPairTransport
open DirectPairReceipt HostMatrixSource EvidenceReplay

private theorem mapped_row (r : List Coeff) :
    HostMatrix.sourceRow r = Prefix.rowOf (r.map BitVec.toInt) := by
  funext i
  simp [HostMatrix.sourceRow, Prefix.rowOf, List.getElem?_map]

private theorem filter_map (rs : Pairs) :
    MatrixTransport.picked (HostMatrix.original rs) =
      (rs.filter (fun p => p.2 != 0)).map (fun p => (p.2.toNat, Prefix.rowOf (p.1.map BitVec.toInt))) := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    obtain ⟨row,w⟩ := p
    by_cases z : w = 0#64
    · subst w
      simpa [HostMatrix.original, MatrixTransport.picked] using ih
    · have nz : w.toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
      simpa [HostMatrix.original, MatrixTransport.picked, List.filter_cons, nz, z, mapped_row] using ih

/-- The host drops precisely the zero weights used by the independent reader.
Its retained sign and magnitude words encode the same two source rows. -/
theorem host_pair (m : Matrix) (ws : Weights) (a b : SignedRow) (found : pick m ws = some (a,b))
    (data chosen : List Nat) (cols : Nat) (called : build m ws = .invoke data chosen cols) :
    chosen = [1,1] ∧ data = MatrixTransport.flatten cols [(1,Prefix.rowOf a),(1,Prefix.rowOf b)] := by
  have info := HostMatrix.dispatch _ _ called
  have actual := filter_map (m.zip ws)
  simp only [pick, bind, Option.bind_eq_some_iff] at found
  obtain ⟨_,valid,h⟩ := found
  have ok : m.length = ws.length ∧ ws.all (fun w => w == 0 || w == 1) := by
    unfold guard at valid
    split at valid <;> simp_all
  have unit : ∀ w ∈ ws, w = 0 ∨ w = 1 := by simpa using ok.2
  split at h
  next p w q z matched =>
    have units (r : List Coeff) (v : Weight)
        (mem : (r,v) ∈ (m.zip ws).filter (fun p => p.2 != 0)) : v = 1 := by
      obtain ⟨present,nonzero⟩ := List.mem_filter.mp mem
      exact (unit v (List.of_mem_zip present).2).resolve_left (by simpa using nonzero)
    have one := units p w (by rw [matched]; simp)
    have two := units q z (by rw [matched]; simp)
    cases h
    rw [matched] at actual
    simp [one, two] at actual
    rw [actual] at info
    exact ⟨info.2.2.2.2.1, info.2.2.2.2.2⟩
  next => cases h

end NativeProof.DirectPairTransport

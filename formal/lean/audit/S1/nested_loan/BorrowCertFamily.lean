import BorrowCertIndex0
import BorrowCertIndex1
import BorrowCertIndex2
import BorrowCertIndex3
import BorrowCertIndex4
import BorrowCertIndex5

/-! One actual, byte-backed record for every destination accepted by this
family. Outside the array, the failure theorem excludes even new records. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates
open NativeProof EvidenceReplay Demo Windows

structure Release where
  core : CoreBytes.Bytes
  identities : Bundle Expected
  files : Bundle Bytes
  inventory : Prop

def published : Nat → Option Release
  | 0 => some ⟨Index0.raw,Index0.identities,Index0.files,Index0.actualInventory⟩
  | 1 => some ⟨Index1.raw,Index1.identities,Index1.files,Index1.actualInventory⟩
  | 2 => some ⟨Index2.raw,Index2.identities,Index2.files,Index2.actualInventory⟩
  | 3 => some ⟨Index3.raw,Index3.identities,Index3.files,Index3.actualInventory⟩
  | 4 => some ⟨Index4.raw,Index4.identities,Index4.files,Index4.actualInventory⟩
  | 5 => some ⟨Index5.raw,Index5.identities,Index5.files,Index5.actualInventory⟩
  | _ => none

structure Proven (k : Nat) (r : Release) : Prop where
  received : Received r.core (series k)
  replayed : Issued k r.identities r.files
  linked : r.inventory = Claims.Obligations k
  original : r.inventory
  execution : Sound r.core k

theorem allIndices {k : Nat} (small : k < 6) :
    ∃ r, published k = some r ∧ Proven k r := by
  have range : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases range with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,rfl,Index0.received,Index0.issued,Index0.exactInventory,Index0.original,Index0.execution⟩
  · exact ⟨_,rfl,Index1.received,Index1.issued,Index1.exactInventory,Index1.original,Index1.execution⟩
  · exact ⟨_,rfl,Index2.received,Index2.issued,Index2.exactInventory,Index2.original,Index2.execution⟩
  · exact ⟨_,rfl,Index3.received,Index3.issued,Index3.exactInventory,Index3.original,Index3.execution⟩
  · exact ⟨_,rfl,Index4.received,Index4.issued,Index4.exactInventory,Index4.original,Index4.execution⟩
  · exact ⟨_,rfl,Index5.received,Index5.issued,Index5.exactInventory,Index5.original,Index5.execution⟩

theorem exactDomain (k : Nat) : (∃ r, Proven k r) ↔ k < 6 := by
  constructor
  · rintro ⟨r,h⟩
    exact Claims.necessary (checked h.replayed)
  · intro small
    obtain ⟨r,_,h⟩ := allIndices small
    exact ⟨r,h⟩

/-- Equal ids and goals across releases do not permit copying a certificate.
The ordered base changes when the two index-dependent statements change. -/
theorem wrongBase :
    Index0.identities.g1.id = Index1.identities.g1.id ∧
    Index0.identities.g1.goal = Index1.identities.g1.goal ∧
    replay aPos Index0.identities.g1 Index1.files.g1 = none := by
  refine ⟨rfl,rfl,?_⟩
  cases verdict : replay aPos Index0.identities.g1 Index1.files.g1 with
  | none => rfl
  | some u =>
    cases u
    obtain ⟨c,parsed,eq,_⟩ := contents verdict
    rw [Index1.decoded1] at parsed
    cases parsed
    have different : Index1.identities.g1.base ≠ Index0.identities.g1.base := by decide +kernel
    exact False.elim (different (congrArg Expected.base eq))

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates

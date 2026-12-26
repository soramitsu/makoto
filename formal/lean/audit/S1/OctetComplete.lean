import OctetProof
import OctetReader

/-! The complete Windows reader and boundary package. The two boundary
    postconditions use the original certificate bytes. The three reader
    obligations are discharged directly by Guarded.valid. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Octet
open Schema Package
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 65536

def rows : List (List (Option Certificate)) :=
  [[],[],[],[],[],[some first,some second],[none,none,none],[]]

theorem checkedTable : Package.table (Guarded.replay Steps.checker) program rows = true := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨gs,made,covered⟩ := both
  have left : Package.function (Guarded.replay Steps.checker) program boundary
      [some first,some second] = true := by
    have body : boundary.body.isSome = true := rfl
    simp only [Package.function,body,ite_true,made]
    exact (Guarded.original (k := Steps.checker) (cs := [first,second]) (gs := gs)).symm.trans covered
  change (Package.function (Guarded.replay Steps.checker) program boundary [some first,some second] &&
    (Package.function (Guarded.replay Steps.checker) program reader [none,none,none] && true)) = true
  rw [left,reads]
  rfl

theorem packageAccepted : Package.verifyAt (Guarded.replay Steps.checker) 256 core rows = some program := by
  have read : decodeAt 256 core = some program := decoded
  simp [Package.verifyAt,read,callsChecked,acyclic,checkedTable,guard]

theorem complete [Meaning] : (∀ q, Represents core q ↔ q = program) ∧ Package.Correct program :=
  Package.correct packageAccepted

#print axioms checkedTable
#print axioms packageAccepted
#print axioms complete
end Makoto.S1.Raw.Full.Goal.Cert.Octet

import CrcCopyBytes
namespace CrcScalarBytes
open Norito.Release.CrcCopy
set_option maxRecDepth 65536
inductive Phase | short | long | tail deriving DecidableEq
def rows : Phase → Bool → Nat → Option (List (Nat × Nat × Nat))
@0@  | _, _, _ => none
def width (p : Phase) (r : Nat) : Nat := if p = .long then 16 else r
theorem complete (p : Phase) (copy : Bool) (r : Fin 16) :
   (rows p copy r).any (fun rs => covered 0 rs == some (if copy then width p r else 0) &&
     (copy || rs.isEmpty)) = true := by
  cases p <;> cases copy <;> revert r <;> decide +kernel
theorem copied {orig m src dst n stack stackSize used p r rs}
    (good : Good orig m src dst n stack stackSize used)
    (apart : src+n ≤ dst ∨ dst+n ≤ src) (positive : 0 ≤ used)
    (edge : rows p true r = some rs) (small : r < 16)
    (bound : used+width p r ≤ n) :
    Good orig (writeAll m src dst used rs) src dst n stack stackSize (used+width p r) := by
  have cov := complete p true ⟨r,small⟩
  simp [edge] at cov
  exact growCovered (before := 0) (by simpa using good) apart positive cov bound
#print axioms complete
#print axioms copied
end CrcScalarBytes

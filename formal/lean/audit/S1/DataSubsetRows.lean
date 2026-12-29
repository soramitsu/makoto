import DataSubsetSafety
import DataPackageFiles

/-! Original file rows can be verified once for the entire table. Only
    the static and generation checks use overlapping body selections.
    No supplied count or executing result is trusted. -/
namespace Makoto.S1.Raw.Full.Goal.Subset
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {α : Type} {p : Program} {bs : List UInt8} {k : Nat}
  {parts : List (List Nat)} {replay : Package.Replay α} {rows : List (List α)}

def verifyRowsAt (r : Package.Replay α) (k : Nat) (bs : List UInt8)
    (parts : List (List Nat)) (rows : List (List α)) : Option Program := do
  let p ← decodeAt k bs
  guard (cover p parts && Package.table r p rows)
  return p

theorem validRows [Meaning] (settled : Settled p) : AllGoals p (fun _ => true) := by
  intro i _ f gs slot active made
  obtain ⟨original,ran,valid⟩ := settled i f slot active
  cases Option.some.inj (ran.symm.trans made)
  exact valid

theorem rowsCorrect [Meaning] (read : decodeAt k bs = some p)
    (full : cover p parts = true) (checked : Package.table replay p rows = true) :
    (∀ q, Represents bs q ↔ q = p) ∧ Package.Correct p := by
  have valid := validRows (Package.complete checked)
  exact ⟨uniqueAt read,combine full fun _ _ i _ => valid i rfl⟩

theorem verifiedRows [Meaning] (ok : verifyRowsAt replay k bs parts rows = some p) :
    (∀ q, Represents bs q ↔ q = p) ∧ Package.Correct p := by
  simp only [verifyRowsAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨_,read,_,⟨full,checked⟩,rfl⟩ := ok
  exact rowsCorrect read full checked

theorem filesCorrect [Meaning] {files : List (List (List UInt8))}
    (ok : verifyRowsAt Package.files (bs.length+1) bs parts files = some p) :
    (∀ q, Represents bs q ↔ q = p) ∧ Package.Correct p :=
  verifiedRows ok

#print axioms verifiedRows
#print axioms filesCorrect
end Makoto.S1.Raw.Full.Goal.Subset

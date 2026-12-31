import DataFuelLex
import CoreBytes

/-! A smaller object and each field value fit below the outer
    bracket. Stability means that a further increase of the
    encoding depth cannot change the answer, even on refusals. -/
namespace Makoto.S1.Raw.Fuel
open NativeProof.CoreJson
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

open Windows.CoreBytes (encode)
variable {cs rest : Tape} {k n : Nat} {v : J}

theorem quoted {s : String} {acc : List Char} (ok : stringBody cs acc = some (s,rest)) :
    rest.length < cs.length := by
  induction cs generalizing acc with
  | nil => simp [stringBody] at ok
  | cons c tail ih =>
    rw [stringBody] at ok
    split at ok
    · cases Option.some.inj ok
      exact Nat.lt_succ_self _
    split at ok
    · contradiction
    exact Nat.lt_succ_of_lt (ih ok)

theorem spelled {word : List Char} (ok : literal word cs = some rest) :
    rest.length ≤ cs.length := by
  induction word generalizing cs with
  | nil =>
    change some cs = some rest at ok
    cases Option.some.inj ok
    exact Nat.le_refl _
  | cons c tail ih =>
    cases cs with
    | nil =>
      change none = some rest at ok
      contradiction
    | cons ch xs =>
      rw [literalCons] at ok
      split at ok
      · exact Nat.le_succ_of_le (ih ok)
      contradiction

theorem digits (cs : Tape) (n : Nat) : (decimal cs n).2.length ≤ cs.length := by
  induction cs generalizing n with
  | nil => exact Nat.le_refl _
  | cons c tail ih =>
    rw [decimalCons]
    split
    · exact Nat.le_succ_of_le (ih _)
    exact Nat.le_refl _

def Stable (k : Nat) (v : J) := ∀ n, k ≤ n → encode k v = encode n v

theorem same {j : Nat} (a : Stable k v) (b : Stable j v) : encode k v = encode j v :=
  (a (max k j) (Nat.le_max_left _ _)).trans (b _ (Nat.le_max_right _ _)).symm

theorem mapped {α β : Type} (xs : List α) (f g : α → Option β)
    (eq : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,eq x (by simp),ih (fun y hy => eq y (by simp [hy]))]

theorem array {xs : List J} (ok : ∀ x ∈ xs, Stable k x) : Stable (k+1) (.arr xs) := by
  rintro (_|n) high
  · omega
  have equal := mapped xs (encode k) (encode n) (fun x h => ok x h n (by omega))
  rw [encode,encode,equal]

theorem object {xs : List (String × J)} (ok : ∀ x ∈ xs, Stable k x.2) : Stable (k+1) (.obj xs) := by
  rintro (_|n) high
  · omega
  rw [encode,encode]
  congr 1
  apply mapped
  rintro ⟨name,x⟩ h
  have eq : encode k x = encode n x := ok _ h n (by omega)
  simp only [eq]

#print axioms quoted
#print axioms spelled
#print axioms digits
#print axioms same
#print axioms array
#print axioms object
end Makoto.S1.Raw.Fuel

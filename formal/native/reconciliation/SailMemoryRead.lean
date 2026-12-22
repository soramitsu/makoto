import TrajectoryMemory

/-! A pure little-endian load, with the highest-address byte read first.
This ignores non-memory events and assumes a stable byte map throughout
the read. Reordering these observations would require a separate proof
for shared or device memory. -/
namespace NiuePay.SailMemory
open Trajectory (loads)
open RetailDecode (Memory)
set_option autoImplicit false

def gather (m : Memory) (a : Nat) : Nat → Option Nat
  | 0 => some 0
  | k+1 => do
    let hi ← m (a+k)
    guard (hi < 256)
    let lo ← gather m a k
    return lo + (hi <<< (8*k))

theorem readEq (m : Memory) (a n : Nat) : gather m a n = loads m a n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [loads] at ih ⊢
    rw [List.range_succ, List.foldlM_append, ← ih, gather]
    cases h : m (a+k) with
    | none => cases gather m a k <;> simp [h]
    | some b =>
      by_cases hb : b < 256 <;> cases gather m a k <;> simp [h,hb]

theorem bytes (m : Memory) (a n v : Nat) (ok : gather m a n = some v) :
    ∀ i, i < n → ∃ b, m (a+i) = some b ∧ b < 256 := by
  induction n generalizing v with
  | zero => intro i lt; omega
  | succ n ih =>
    rw [gather] at ok
    obtain ⟨hi,r,rest⟩ := Option.bind_eq_some_iff.mp ok
    by_cases h : hi < 256
    · simp only [h,guard,if_true,Option.pure_def,bind,Option.bind_some] at rest
      obtain ⟨lo,hlo,_⟩ := Option.bind_eq_some_iff.mp rest
      intro i lt
      by_cases hi' : i = n
      · subst i
        exact ⟨hi,r,h⟩
      exact ih lo hlo i (by omega)
    simp [guard,h,failure] at rest

theorem controls :
    gather (fun a => some (a+1)) 0 4 = some 0x04030201 ∧
    gather (fun a => if a = 3 then none else some 0) 0 8 = none ∧
    gather (fun a => if a = 1 then some 256 else some 0) 0 16 = none :=
  by decide +kernel

#print axioms readEq
#print axioms bytes
#print axioms controls
end NiuePay.SailMemory

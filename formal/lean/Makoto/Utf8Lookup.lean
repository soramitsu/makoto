import Std.Tactic

/-! Byte classification by intersection of the native kernel's nibble tables. -/
namespace Makoto.Utf8.Lookup

def hi : List Nat := [2,2,2,2,2,2,2,2,128,128,128,128,17,1,13,97]
def lo : List Nat := [183,147,131,131,195,227,227,227,227,227,227,227,227,235,227,227]
def cur : List Nat := [1,1,1,1,1,1,1,1,182,214,218,218,1,1,1,1]

def flags (p b : Nat) : Nat :=
  hi[p / 16]?.getD 0 &&& lo[p % 16]?.getD 0 &&& cur[b / 16]?.getD 0

def cont (x : Nat) : Prop := 0x80 ≤ x ∧ x < 0xc0
instance (x : Nat) : Decidable (cont x) := inferInstanceAs (Decidable (_ ∧ _))

def specFlags (p b : Nat) : Nat :=
  (if 0xc0 ≤ p ∧ ¬cont b then 1 else 0) +
  (if p < 0x80 ∧ cont b then 2 else 0) +
  (if p = 0xe0 ∧ 0x80 ≤ b ∧ b < 0xa0 then 4 else 0) +
  (if p = 0xed ∧ 0xa0 ≤ b ∧ b < 0xc0 then 8 else 0) +
  (if (p = 0xc0 ∨ p = 0xc1) ∧ cont b then 16 else 0) +
  (if (p = 0xf0 ∨ 0xf5 ≤ p) ∧ 0x80 ≤ b ∧ b < 0x90 then 32 else 0) +
  (if 0xf4 ≤ p ∧ 0x90 ≤ b ∧ b < 0xc0 then 64 else 0) +
  (if cont p ∧ cont b then 128 else 0)

private theorem representative (p b : Nat) :
    specFlags p b = specFlags p (b / 16 * 16) := by
  simp only [specFlags, cont]
  have h₁ : (128 ≤ b) ↔ (128 ≤ b / 16 * 16) := by omega
  have h₂ : (b < 192) ↔ (b / 16 * 16 < 192) := by omega
  have h₃ : (b < 160) ↔ (b / 16 * 16 < 160) := by omega
  have h₄ : (160 ≤ b) ↔ (160 ≤ b / 16 * 16) := by omega
  have h₅ : (b < 144) ↔ (b / 16 * 16 < 144) := by omega
  have h₆ : (144 ≤ b) ↔ (144 ≤ b / 16 * 16) := by omega
  simp only [h₁, h₂, h₃, h₄, h₅, h₆]
  congr

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem table_cases : ∀ p : Fin 256, ∀ k : Fin 16,
    flags p (k.val * 16) = specFlags p (k.val * 16) := by decide

/-- Every pair of bytes receives its exact semantic error bits from the three tables. -/
theorem flags_eq (p b : Nat) (hp : p < 256) (hb : b < 256) :
    flags p b = specFlags p b := by
  rw [representative p b]
  have h := table_cases ⟨p,hp⟩ ⟨b/16,by omega⟩
  simpa [flags] using h

end Makoto.Utf8.Lookup

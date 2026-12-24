import Std
namespace NiuePay.SemanticsFixed
set_option autoImplicit false
abbrev Word := BitVec 64

def original (x : Word) (n : Nat) (b : Word) :=
  if b &&& 1 == 1 then x ||| (b <<< n) else x &&& ~~~(b <<< n)

def repaired (x : Word) (n : Nat) (b : Word) :=
  let mask := 1#64 <<< n
  if b &&& 1 == 1 then x ||| mask else x &&& ~~~mask

theorem different : original 1 0 0 = 1 ∧ repaired 1 0 0 = 0 := by decide

theorem oneHot (n i : Nat) (h : i < 64) :
    (1#64 <<< n).getLsbD i = decide (i = n) := by
  rw [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one,Bool.eq_iff_iff]
  simp [h]
  omega

theorem low (b : Word) : (b &&& 1 == 1) = b.getLsbD 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  constructor
  · intro eq
    have h := congrArg (fun x : Word => x.getLsbD 0) eq
    simpa [BitVec.getLsbD_one] using h
  · intro set
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    by_cases hi : i = 0 <;> simp [hi,BitVec.getLsbD_one,set]

theorem allWords (x b : Word) (n : Nat) (valid : n < 64) :
    (repaired x n b).getLsbD n = b.getLsbD 0 ∧
    ∀ i, i < 64 → i ≠ n → (repaired x n b).getLsbD i = x.getLsbD i := by
  rw [repaired,low]
  constructor
  · cases b.getLsbD 0 <;> simp only [↓reduceIte,Bool.false_eq_true,BitVec.getLsbD_and,
      BitVec.getLsbD_or,BitVec.getLsbD_not,oneHot n n valid] <;> simp
  · intro i h ne
    cases b.getLsbD 0 <;> simp only [↓reduceIte,Bool.false_eq_true,BitVec.getLsbD_and,
      BitVec.getLsbD_or,BitVec.getLsbD_not,oneHot n i h] <;> simp [ne,h]

theorem currentUses (b : Word) : (original 0 0 b).getLsbD 0 = b.getLsbD 0 := by
  rw [original,low]
  cases hb : b.getLsbD 0 <;> simp [hb]

theorem normalized (b : Word) (valid : b = 0 ∨ b = 1) :
    original 0 0 b = b ∧ repaired 0 0 b = b := by
  rcases valid with rfl|rfl <;> decide

#print axioms different
#print axioms oneHot
#print axioms low
#print axioms allWords
#print axioms currentUses
#print axioms normalized
end NiuePay.SemanticsFixed

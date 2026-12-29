import DataRankedMeaning

/-! One numeric rank for both integer countdowns and shrinking
    subsequences. A list contributes its length, an integer its
    nonnegative part. Taking the maximum also defines the rank for
    arbitrary images with both a numeric tag and children. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def size (a : Image) : Nat := max a.num.toNat a.children.length

def positiveLiteral : Spec → Bool
  | ⟨.Int d,.MathInt,_⟩ => decide (0 < d.toInt?.getD 0)
  | _ => false

def quantity (key : Nat) : Spec → Bool
  | ⟨.Local x,.MathInt,_⟩
  | ⟨.SeqLen ⟨.Local x,_,_⟩,.MathInt,_⟩ => x == key
  | _ => false

def subtracts (key : Nat) : Spec → Bool
  | ⟨.Binary .Sub a b,.MathInt,_⟩ => quantity key a && positiveLiteral b
  | _ => false

def shrinks (key : Nat) : Spec → Bool
  | ⟨.SeqSubrange ⟨.Local x,_,_⟩ a b,_,_⟩ =>
    x == key && (positiveLiteral a || subtracts key b)
  | _ => false

def divides (key : Nat) : Spec → Bool
  | ⟨.Binary .Div a ⟨.Int d,.MathInt,_⟩,.MathInt,_⟩ =>
    quantity key a && decide (1 < d.toInt?.getD 0)
  | _ => false

def decrement (key : Nat) (e : Spec) : Bool :=
  subtracts key e || shrinks key e || divides key e

variable {p : Program} {M : Meaning} {v : View} {e : Spec} {key : Nat}

theorem literal (ok : positiveLiteral e = true) : 0 < (@mean M p v e).num := by
  unfold positiveLiteral at ok
  split at ok <;> try contradiction
  exact of_decide_eq_true ok

theorem bound (ok : quantity key e = true) :
    (@mean M p v e).num.toNat ≤ size (v.cur key) := by
  unfold quantity at ok
  split at ok <;> try contradiction
  · rw [← eq_of_beq ok]
    exact Nat.le_max_left _ _
  · rw [← eq_of_beq ok]
    simpa [mean] using (Nat.le_max_right (v.cur _).num.toNat (v.cur _).children.length)

theorem shorter (ok : subtracts key e = true) (pos : 0 < size (v.cur key)) :
    size (@mean M p v e) < size (v.cur key) := by
  unfold subtracts at ok
  split at ok <;> try contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have le := bound (M := M) (p := p) (v := v) a
  have lt := literal (M := M) (p := p) (v := v) b
  have sub : ∀ (q : Bool) (x y : Image), meanBinary .Sub q x y = .int (x.num - y.num) :=
    fun _ _ _ => rfl
  have len : ∀ n : Int, size (.int n) = n.toNat := fun n => by simp [size,Image.int,Image.num]
  simp only [mean,sub,len]
  omega

theorem subrange (ok : shrinks key e = true) (pos : 0 < size (v.cur key)) :
    size (@mean M p v e) < size (v.cur key) := by
  unfold shrinks at ok
  split at ok <;> try contradiction
  rename_i x _ _ lo hi _ _
  obtain ⟨same,cut⟩ := Bool.and_eq_true_iff.mp ok
  have eq := eq_of_beq same
  subst x
  have le : (v.cur key).children.length ≤ size (v.cur key) := Nat.le_max_right _ _
  have len : ∀ xs, size (.node .list xs) = xs.length := fun xs => by simp [size,Image.num]
  simp only [mean,len,slice,List.length_take,List.length_drop]
  rcases Bool.or_eq_true_iff.mp cut with start | stop
  · have h := literal (M := M) (p := p) (v := v) start
    omega
  · have h := shorter (M := M) (p := p) stop pos
    have h' : (@mean M p v hi).num.toNat < size (v.cur key) :=
      Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h
    omega

theorem quotient (ok : divides key e = true) (pos : 0 < size (v.cur key)) :
    size (@mean M p v e) < size (v.cur key) := by
  unfold divides at ok
  split at ok <;> try contradiction
  rename_i a d _ _
  obtain ⟨arg,divisor⟩ := Bool.and_eq_true_iff.mp ok
  have le := bound (M := M) (p := p) (v := v) arg
  have gt := of_decide_eq_true divisor
  have mul := Int.mul_lt_mul_of_pos_left gt (show 0 < (size (v.cur key) : Int) by omega)
  have lt : (@mean M p v a).num / d.toInt?.getD 0 < (size (v.cur key) : Int) :=
    (Int.ediv_lt_iff_lt_mul (by omega)).mpr (by rw [Int.mul_one] at mul; omega)
  have div : ∀ (q : Bool) (x y : Image), meanBinary .Div q x y = .int (x.num / y.num) :=
    fun _ _ _ => rfl
  have len : ∀ n : Int, size (.int n) = n.toNat := fun n => by simp [size,Image.int,Image.num]
  simp only [mean,div,len,Image.numInt]
  omega

theorem decreases (ok : decrement key e = true) (pos : 0 < size (v.cur key)) :
    size (@mean M p v e) < size (v.cur key) :=
  (Bool.or_eq_true_iff.mp ok).elim
    (fun h => (Bool.or_eq_true_iff.mp h).elim (fun a => shorter a pos) (fun b => subrange b pos))
    (fun c => quotient c pos)

#print axioms bound
#print axioms shorter
#print axioms subrange
#print axioms quotient
#print axioms decreases
end Makoto.S1.Raw.Full.Goal.Ranked

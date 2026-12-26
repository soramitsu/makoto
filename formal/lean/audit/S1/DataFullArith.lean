import DataFullNumber

/-! Results, faults and two's complement meaning of the integer operators. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {sg : Bool} {w : Nat} {op : BinOp} {a b k r x y : Int} {e : Fault}

def shifts : BinOp → Bool
  | .Shl | .ShlWrap | .Shr => true
  | _ => false

def compares : BinOp → Bool
  | .Eq | .Ne | .Lt | .Le | .Gt | .Ge => true
  | _ => false

/-- The complement of each operator's stated domain. A checked left shift
    examines its count before the product. -/
def Violates (sg : Bool) (w : Nat) (op : BinOp) (a b : Int) : Fault → Prop
  | .overflow => (op = .Add ∧ ¬Fits sg w (a+b)) ∨ (op = .Sub ∧ ¬Fits sg w (a-b)) ∨
      (op = .Mul ∧ ¬Fits sg w (a*b)) ∨
      (op = .Shl ∧ 0 ≤ b ∧ b < w ∧ ¬Fits sg w (a * (2:Int)^b.toNat))
  | .divZero => (op = .Div ∨ op = .Rem) ∧ (b = 0 ∨ sg = true ∧ 2*a = -(2:Int)^w ∧ b = -1)
  | .shift => shifts op = true ∧ ¬(0 ≤ b ∧ b < w)
  | .invalid => compares op = true
  | _ => False

theorem exactError : exact sg w x = .error e ↔ e = .overflow ∧ ¬Fits sg w x := by
  unfold exact
  split <;> simp_all [eq_comm]

theorem exactOk : exact sg w x = .ok r ↔ Fits sg w x ∧ r = x := by
  unfold exact
  split <;> simp_all [eq_comm]

theorem countedError {f : Nat → X Int} : counted w b f = .error e ↔
    (e = .shift ∧ ¬(0 ≤ b ∧ b < w)) ∨ (0 ≤ b ∧ b < w) ∧ f b.toNat = .error e := by
  unfold counted
  by_cases h : 0 ≤ b ∧ b < w
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp only [h,not_false_eq_true,and_true,false_and,or_false,Except.error.injEq]
    exact eq_comm

theorem countedOk {f : Nat → X Int} : counted w b f = .ok r ↔
    (0 ≤ b ∧ b < w) ∧ f b.toNat = .ok r := by
  unfold counted
  by_cases h : 0 ≤ b ∧ b < w
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

theorem dividedError {q : Int} : divided sg w a b q = .error e ↔
    e = .divZero ∧ (b = 0 ∨ sg = true ∧ 2*a = -(2:Int)^w ∧ b = -1) := by
  unfold divided lowest
  simp only [and_assoc]
  split <;> simp_all [eq_comm]

theorem dividedOk {q : Int} : divided sg w a b q = .ok r ↔
    ¬(b = 0 ∨ sg = true ∧ 2*a = -(2:Int)^w ∧ b = -1) ∧ r = q := by
  unfold divided lowest
  simp only [and_assoc]
  split <;> simp_all [eq_comm]

/-- Each fault occurs exactly when its own condition fails. -/
theorem faults : arith sg w op a b = .error e ↔ Violates sg w op a b e := by
  cases op <;> cases e <;>
    simp [arith,Violates,exactError,countedError,dividedError,shifts,compares,and_assoc]

theorem overflowIff : arith sg w op a b = .error .overflow ↔
    (op = .Add ∧ ¬Fits sg w (a+b)) ∨ (op = .Sub ∧ ¬Fits sg w (a-b)) ∨
    (op = .Mul ∧ ¬Fits sg w (a*b)) ∨
    (op = .Shl ∧ 0 ≤ b ∧ b < w ∧ ¬Fits sg w (a * (2:Int)^b.toNat)) := faults

theorem divZeroIff : arith sg w op a b = .error .divZero ↔
    (op = .Div ∨ op = .Rem) ∧ (b = 0 ∨ sg = true ∧ 2*a = -(2:Int)^w ∧ b = -1) := faults

theorem shiftIff : arith sg w op a b = .error .shift ↔
    shifts op = true ∧ ¬(0 ≤ b ∧ b < w) := faults

theorem definedIff : (∃ r, arith sg w op a b = .ok r) ↔ ∀ e, ¬Violates sg w op a b e := by
  constructor
  · rintro ⟨r,ok⟩ e bad
    rw [faults.mpr bad] at ok
    contradiction
  · intro none
    cases h : arith sg w op a b with
    | ok r => exact ⟨r,rfl⟩
    | error e => exact (none e (faults.mp h)).elim

theorem quotientFits (fa : Fits sg w a) (fb : Fits sg w b)
    (domain : ¬(b = 0 ∨ sg = true ∧ 2*a = -(2:Int)^w ∧ b = -1)) : Fits sg w (a.tdiv b) := by
  have pos := power w
  cases sg
  · simp only [Fits,Bool.false_eq_true,if_false] at fa fb ⊢
    rw [Int.tdiv_eq_ediv_of_nonneg fa.1]
    exact ⟨Int.ediv_nonneg fa.1 fb.1,Int.lt_of_le_of_lt (Int.ediv_le_self b fa.1) fa.2⟩
  · simp only [Fits,if_true,true_and] at fa fb domain ⊢
    have size : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
    by_cases unit : b.natAbs = 1
    · have which : b = 1 ∨ b = -1 := by omega
      rcases which with rfl | rfl
      · simpa using fa
      · simp only [Int.tdiv_neg,Int.tdiv_one]; omega
    · have half : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left (by omega) (by decide)
      omega

theorem remainderFits (fa : Fits sg w a) (fb : Fits sg w b) : Fits sg w (a.tmod b) := by
  have small : (a.tmod b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_le ..
  cases sg
  · simp only [Fits,Bool.false_eq_true,if_false] at fa fb ⊢
    have := Int.tmod_nonneg b fa.1
    omega
  · simp only [Fits,if_true] at fa fb ⊢
    rcases Int.le_total 0 a with h | h
    · have := Int.tmod_nonneg b h; omega
    · have := Int.tmod_nonneg b (a := -a) (by omega)
      rw [Int.neg_tmod] at this
      omega

theorem floorFits (fa : Fits sg w a) (n : Nat) : Fits sg w (a / (2:Int)^n) := by
  have pos := power n
  have one : 1 ≤ (2:Int)^n := pos
  have both : (0 ≤ a → 0 ≤ a / (2:Int)^n ∧ a / (2:Int)^n ≤ a) ∧
      (a ≤ 0 → a ≤ a / (2:Int)^n ∧ a / (2:Int)^n ≤ 0) := by
    constructor
    · intro h
      exact ⟨Int.ediv_nonneg h (by omega),Int.ediv_le_self _ h⟩
    · intro h
      constructor
      · apply Int.le_ediv_of_mul_le pos
        have := Int.mul_le_mul_of_nonpos_left h one
        omega
      · have := Int.ediv_le_ediv pos h
        simpa using this
  cases sg <;> simp only [Fits,Bool.false_eq_true,if_false,if_true] at fa ⊢ <;> omega

/-- A successful operation returns a value of the type. The range of the
    right operand matters only for the operators that are not shifts. -/
theorem arithFits (fa : Fits sg w a) (fb : shifts op = false → Fits sg w b)
    (ok : arith sg w op a b = .ok r) : Fits sg w r := by
  cases op <;>
    simp only [arith,exactOk,countedOk,dividedOk,Except.ok.injEq,reduceCtorEq] at ok
  case Add | Sub | Mul => obtain ⟨fit,rfl⟩ := ok; exact fit
  case Div => obtain ⟨domain,rfl⟩ := ok; exact quotientFits fa (fb rfl) domain
  case Rem => obtain ⟨_,rfl⟩ := ok; exact remainderFits fa (fb rfl)
  case Shl => obtain ⟨_,fit,rfl⟩ := ok; exact fit
  case Shr => obtain ⟨_,rfl⟩ := ok; exact floorFits fa _
  case ShlWrap => obtain ⟨_,rfl⟩ := ok; exact wrapFits ..
  all_goals subst r; exact wrapFits ..

theorem complementFits : Fits sg w (complement sg w a) := wrapFits ..

theorem convertOk {wrapping : Bool} : convert wrapping sg w a = .ok r ↔
    if wrapping then r = wrap sg w a else Fits sg w a ∧ r = a := by
  cases wrapping
  · simpa [convert] using exactOk
  · simp [convert,eq_comm]

theorem convertError {wrapping : Bool} : convert wrapping sg w a = .error e ↔
    wrapping = false ∧ e = .overflow ∧ ¬Fits sg w a := by
  cases wrapping <;> simp [convert,exactError]

theorem convertFits {wrapping : Bool} (ok : convert wrapping sg w a = .ok r) : Fits sg w r := by
  rw [convertOk] at ok
  cases wrapping
  · obtain ⟨fit,rfl⟩ := ok; exact fit
  · subst ok; exact wrapFits ..

#print axioms faults
#print axioms definedIff
#print axioms arithFits
#print axioms convertOk
#print axioms convertError
end Makoto.S1.Raw.Full

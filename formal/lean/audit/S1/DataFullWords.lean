import DataFullArith

/-! Agreement with two's complement `BitVec` at the type's width, exact
    quotients and lossless shifts. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {sg : Bool} {w : Nat} {op : BinOp} {a b k r q x y : Int}

theorem sumBits : wrap sg w (a+b) = value sg (BitVec.ofInt w a + BitVec.ofInt w b) := by
  rw [wrapBits,BitVec.ofInt_add]

theorem productBits : wrap sg w (a*b) = value sg (BitVec.ofInt w a * BitVec.ofInt w b) := by
  rw [wrapBits,BitVec.ofInt_mul]

theorem differenceBits : wrap sg w (a-b) = value sg (BitVec.ofInt w a - BitVec.ofInt w b) := by
  rw [wrapBits,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]

theorem powerBits (n : Nat) : BitVec.ofInt w (a * (2:Int)^n) = BitVec.ofInt w a <<< n := by
  rw [BitVec.ofInt_mul,BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [← castPower,BitVec.ofInt_natCast,BitVec.toNat_ofNat,BitVec.toNat_twoPow]

theorem shiftBits (n : Nat) : wrap sg w (a * (2:Int)^n) = value sg (BitVec.ofInt w a <<< n) := by
  rw [wrapBits,powerBits]

theorem andBits : wrap sg w (word w a &&& word w b : Nat) =
    value sg (BitVec.ofInt w a &&& BitVec.ofInt w b) :=
  ofWord _ _ (by rw [BitVec.toNat_and,wordBits,wordBits])

theorem orBits : wrap sg w (word w a ||| word w b : Nat) =
    value sg (BitVec.ofInt w a ||| BitVec.ofInt w b) :=
  ofWord _ _ (by rw [BitVec.toNat_or,wordBits,wordBits])

theorem xorBits : wrap sg w (word w a ^^^ word w b : Nat) =
    value sg (BitVec.ofInt w a ^^^ BitVec.ofInt w b) :=
  ofWord _ _ (by rw [BitVec.toNat_xor,wordBits,wordBits])

theorem notBits : complement sg w a = value sg (~~~BitVec.ofInt w a) :=
  ofWord _ _ (by rw [BitVec.toNat_not,wordBits])

/-- The complement is `-a-1` when signed and `max-a` when unsigned. A signed
    type of width zero has no value `-1`, so the width must be positive. -/
theorem complementValue (some : 0 < w) (fit : Fits sg w a) :
    complement sg w a = if sg then -a-1 else (2:Int)^w - 1 - a := by
  rw [notBits]
  have pos := power w
  have cast := castPower w
  cases sg
  · have back := stored fit
    simp only [value,Bool.false_eq_true,if_false] at back ⊢
    rw [BitVec.toNat_not]
    have := (BitVec.ofInt w a).isLt
    omega
  · have back := stored fit
    simp only [value,if_true] at back ⊢
    rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_not]
    rw [BitVec.toInt_eq_toNat_cond] at back
    have big := (BitVec.ofInt w a).isLt
    have even : 2^w = 2 * 2^(w-1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    generalize 2^(w-1) = h at even
    clear pos cast
    generalize (BitVec.ofInt w a).toNat = n at *
    generalize 2^w = m at *
    split at back <;> split <;> omega

theorem rightBits (fit : Fits sg w a) (n : Nat) : a / (2:Int)^n =
    value sg (if sg then (BitVec.ofInt w a).sshiftRight n else BitVec.ofInt w a >>> n) := by
  have back := stored fit
  cases sg <;> simp only [value,Bool.false_eq_true,if_false,if_true] at back ⊢
  · rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Int.natCast_ediv,castPower,back]
  · rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow,back,castPower]

theorem quotientBits (fa : Fits sg w a) (fb : Fits sg w b)
    (domain : ¬(b = 0 ∨ sg = true ∧ 2*a = -(2:Int)^w ∧ b = -1)) : a.tdiv b =
    value sg (if sg then (BitVec.ofInt w a).sdiv (BitVec.ofInt w b)
      else BitVec.ofInt w a / BitVec.ofInt w b) := by
  have ea := stored fa
  have eb := stored fb
  have fit := quotientFits fa fb domain
  cases sg <;> simp only [value,Bool.false_eq_true,if_false,if_true] at ea eb ⊢
  · rw [BitVec.toNat_udiv,Int.natCast_ediv,ea,eb]
    exact Int.tdiv_eq_ediv_of_nonneg (by simp only [Fits,Bool.false_eq_true,if_false] at fa; exact fa.1)
  · rw [BitVec.toInt_sdiv,ea,eb]
    have same := stored fit
    simp only [value,if_true,BitVec.toInt_ofInt] at same
    exact same.symm

theorem remainderBits (fa : Fits sg w a) (fb : Fits sg w b) : a.tmod b =
    value sg (if sg then (BitVec.ofInt w a).srem (BitVec.ofInt w b)
      else BitVec.ofInt w a % BitVec.ofInt w b) := by
  have ea := stored fa
  have eb := stored fb
  cases sg <;> simp only [value,Bool.false_eq_true,if_false,if_true] at ea eb ⊢
  · rw [BitVec.toNat_umod,Int.natCast_emod,ea,eb]
    exact Int.tmod_eq_emod_of_nonneg (by simp only [Fits,Bool.false_eq_true,if_false] at fa; exact fa.1)
  · rw [BitVec.toInt_srem,ea,eb]

/-- The machine word operation of each operator. -/
def machineOp (sg : Bool) {w : Nat} (op : BinOp) (x y : BitVec w) (n : Nat) : BitVec w :=
  match op with
  | .Add | .AddWrap => x + y
  | .Sub | .SubWrap => x - y
  | .Mul | .MulWrap => x * y
  | .Div => if sg then x.sdiv y else x / y
  | .Rem => if sg then x.srem y else x % y
  | .Shl | .ShlWrap => x <<< n
  | .Shr => if sg then x.sshiftRight n else x >>> n
  | .BitAnd => x &&& y
  | .BitOr => x ||| y
  | .BitXor => x ^^^ y
  | _ => x

/-- Every successful operator, checked or not, reads back the machine word
    computed from the words of its operands. -/
theorem machineBits (fa : Fits sg w a) (fb : shifts op = false → Fits sg w b)
    (ok : arith sg w op a b = .ok r) :
    r = value sg (machineOp sg op (BitVec.ofInt w a) (BitVec.ofInt w b) b.toNat) := by
  cases op <;>
    simp only [arith,exactOk,countedOk,dividedOk,Except.ok.injEq,reduceCtorEq] at ok <;>
    simp only [machineOp]
  case Add => obtain ⟨fit,rfl⟩ := ok; rw [← sumBits,wrapSame fit]
  case Sub => obtain ⟨fit,rfl⟩ := ok; rw [← differenceBits,wrapSame fit]
  case Mul => obtain ⟨fit,rfl⟩ := ok; rw [← productBits,wrapSame fit]
  case AddWrap => rw [← ok,sumBits]
  case SubWrap => rw [← ok,differenceBits]
  case MulWrap => rw [← ok,productBits]
  case Div => obtain ⟨domain,rfl⟩ := ok; exact quotientBits fa (fb rfl) domain
  case Rem => obtain ⟨_,rfl⟩ := ok; exact remainderBits fa (fb rfl)
  case Shl => obtain ⟨_,fit,rfl⟩ := ok; rw [← shiftBits,wrapSame fit]
  case ShlWrap => rw [← ok.2,shiftBits]
  case Shr => obtain ⟨_,rfl⟩ := ok; exact rightBits fa _
  case BitAnd => rw [← ok,andBits]
  case BitOr => rw [← ok,orBits]
  case BitXor => rw [← ok,xorBits]

/-- Wrapping and bitwise operators need no range hypothesis. -/
theorem wrappingBits : wrap sg w x = value sg (BitVec.ofInt w x) ∧
    arith sg w .AddWrap a b = .ok (value sg (BitVec.ofInt w a + BitVec.ofInt w b)) ∧
    arith sg w .SubWrap a b = .ok (value sg (BitVec.ofInt w a - BitVec.ofInt w b)) ∧
    arith sg w .MulWrap a b = .ok (value sg (BitVec.ofInt w a * BitVec.ofInt w b)) ∧
    arith sg w .BitAnd a b = .ok (value sg (BitVec.ofInt w a &&& BitVec.ofInt w b)) ∧
    arith sg w .BitOr a b = .ok (value sg (BitVec.ofInt w a ||| BitVec.ofInt w b)) ∧
    arith sg w .BitXor a b = .ok (value sg (BitVec.ofInt w a ^^^ BitVec.ofInt w b)) ∧
    (0 ≤ k ∧ k < w → arith sg w .ShlWrap a k = .ok (value sg (BitVec.ofInt w a <<< k.toNat))) := by
  refine ⟨wrapBits ..,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← sumBits]; rfl
  · rw [← differenceBits]; rfl
  · rw [← productBits]; rfl
  · rw [← andBits]; rfl
  · rw [← orBits]; rfl
  · rw [← xorBits]; rfl
  · intro inside
    rw [← shiftBits]
    exact if_pos inside

/-- The mathematical residue characterizes each wrapping result. -/
theorem wrappingResidue : (arith sg w .AddWrap a b = .ok r ↔ Fits sg w r ∧ (2:Int)^w ∣ r - (a+b)) ∧
    (arith sg w .SubWrap a b = .ok r ↔ Fits sg w r ∧ (2:Int)^w ∣ r - (a-b)) ∧
    (arith sg w .MulWrap a b = .ok r ↔ Fits sg w r ∧ (2:Int)^w ∣ r - a*b) ∧
    (arith sg w .ShlWrap a k = .ok r ↔ (0 ≤ k ∧ k < w) ∧ Fits sg w r ∧
      (2:Int)^w ∣ r - a * (2:Int)^k.toNat) ∧
    (convert true sg w a = .ok r ↔ Fits sg w r ∧ (2:Int)^w ∣ r - a) := by
  simp only [residue,arith,convert,if_true,countedOk,Except.ok.injEq]
  exact ⟨eq_comm,eq_comm,eq_comm,and_congr_right fun _ => eq_comm,eq_comm⟩

/-- Truncating division and its remainder, including the sign rule. -/
theorem division (quo : arith sg w .Div a b = .ok q) (rem : arith sg w .Rem a b = .ok r) :
    a = b*q + r ∧ r.natAbs < b.natAbs ∧ (0 ≤ a → 0 ≤ r) ∧ (a ≤ 0 → r ≤ 0) := by
  simp only [arith,dividedOk] at quo rem
  obtain ⟨domain,rfl⟩ := quo
  obtain ⟨_,rfl⟩ := rem
  have nonzero : b ≠ 0 := fun h => domain (.inl h)
  refine ⟨(Int.mul_tdiv_add_tmod a b).symm,?_,Int.tmod_nonneg b,?_⟩
  · rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (by omega)
  · intro low
    have := Int.tmod_nonneg b (a := -a) (by omega)
    rw [Int.neg_tmod] at this
    omega

/-- A right shift is the floor of the exact quotient by a power of two. -/
theorem floorQuotient (ok : arith sg w .Shr a k = .ok r) :
    (2:Int)^k.toNat * r ≤ a ∧ a < (2:Int)^k.toNat * (r+1) := by
  simp only [arith,countedOk,Except.ok.injEq] at ok
  obtain ⟨_,rfl⟩ := ok
  have pos := power k.toNat
  have eq := Int.emod_add_mul_ediv a ((2:Int)^k.toNat)
  have lo := Int.emod_nonneg a (Int.ne_of_gt pos)
  have hi := Int.emod_lt_of_pos a pos
  rw [Int.mul_add]
  omega

/-- No bits are lost by a successful checked left shift. -/
theorem lossless (ok : arith sg w .Shl a k = .ok r) :
    r = a * (2:Int)^k.toNat ∧ arith sg w .Shr r k = .ok a := by
  simp only [arith,countedOk,exactOk,Except.ok.injEq] at ok ⊢
  obtain ⟨inside,_,rfl⟩ := ok
  exact ⟨rfl,inside,Int.mul_ediv_cancel _ (Int.ne_of_gt (power _))⟩

#print axioms machineBits
#print axioms complementValue
#print axioms wrappingBits
#print axioms wrappingResidue
#print axioms division
#print axioms floorQuotient
#print axioms lossless
end Makoto.S1.Raw.Full

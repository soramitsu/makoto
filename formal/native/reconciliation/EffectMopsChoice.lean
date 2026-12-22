import Std

namespace NiuePay.EffectMopsChoice

def validSlice (b : Int) : Prop := 0 ≤ b*8-1 ∧ b*8-1 < 8

def validStore (b left addr : Int) : Prop :=
  b ≤ left ∧ 0 ≤ 8*b ∧ 0 < b ∧ addr / b * b = addr

theorem copyUnique (b : Int) : validSlice b ↔ b = 1 := by
  unfold validSlice
  omega

theorem zeroStore (left addr : Int) (h : left > 0) :
    (0 : Int) ≤ left ∧ (0 : Int) % 16 = 0 ∧ (0 : Int) * 8 ≥ 0 ∧
    ¬ validStore 0 left addr := by
  unfold validStore
  omega

theorem byteStep (left addr : Int) (h : left > 0) :
    validSlice 1 ∧ validStore 1 left addr := by
  simp [validSlice, validStore]
  omega

theorem leastGranule (b : Int) (h : b > 0) (a : b % 16 = 0) : 16 ≤ b := by
  omega

theorem granuleStep (left addr : Int) (h : left > 0)
    (a : left % 16 = 0) (d : addr % 16 = 0) :
    validStore 16 left addr ∧ (16 : Int) % 16 = 0 ∧ (16 : Int) / 16 = 1 ∧
    (addr+16) % 16 = 0 ∧ (left-16) % 16 = 0 ∧ 0 ≤ left-16 := by
  unfold validStore
  omega

theorem effectiveAddress (base offset : Int) (a : base % 16 = 0) (b : offset % 16 = 0) :
    ((base + offset) % 18446744073709551616) % 16 = 0 := by
  omega

#print axioms copyUnique
#print axioms zeroStore
#print axioms byteStep
#print axioms leastGranule
#print axioms granuleStep
#print axioms effectiveAddress

end NiuePay.EffectMopsChoice

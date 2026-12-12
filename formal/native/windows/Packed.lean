/- Field updates used by symbolic execution of the Windows register file. -/
import Windows

namespace Windows

@[simp] theorem readBits_putBits_same (old shift bits v : Nat) :
    readBits (putBits old shift bits v) shift bits = v % 2^bits := by
  unfold putBits readBits
  rw [Nat.shiftRight_xor_distrib, Nat.shiftLeft_shiftRight, Nat.xor_mod_two_pow,
    Nat.xor_mod_two_pow, Nat.mod_mod, Nat.mod_mod, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

@[simp] theorem readBits_putBits_disjoint (old shift bits v low width : Nat)
    (h : low + width ≤ shift ∨ shift + bits ≤ low) :
    readBits (putBits old shift bits v) low width = readBits old low width := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [putBits, readBits, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hw : i < width
  · rcases h with before | after
    · have hs : ¬ shift ≤ low + i := by omega
      simp [hs]
    · have hs : ¬ low + i - shift < bits := by omega
      simp [hs]
  · simp [hw]

@[simp] theorem readBits_and (regs mask low width : Nat) :
    readBits (regs &&& mask) low width = readBits regs low width &&& readBits mask low width := by
  unfold readBits
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

@[simp] theorem getReg_setReg_ne (regs i : Nat) (v : Val) (j : Nat) (h : i ≠ j) :
    getReg (setReg regs i v) j = getReg regs j := by
  unfold getReg setReg
  rw [readBits_putBits_disjoint _ _ _ _ _ _ (by omega)]

@[simp] theorem getReg_setReg_num (regs i n : Nat) :
    getReg (setReg regs i (.num n)) i = .num (n % 2^128) := by
  rw [getReg, setReg, readBits_putBits_same, Val.pack, Nat.shiftLeft_eq, Nat.mul_comm n]
  change unpack ((256 * n + 1) % (256 * 2^128)) = _
  unfold unpack
  simp only [Nat.shiftRight_eq_div_pow, show 2^8 = 256 from rfl, Nat.mod_mul_right_mod,
    Nat.mul_add_mod, Nat.mod_mul_right_div_self, Nat.mul_add_div (by decide : 0 < 256)]
  rfl

-- These unconditional forms let the evaluator branch on concrete indices
-- and masks while the register values themselves remain symbolic.
theorem getReg_setReg (regs i : Nat) (v : Val) (j : Nat) :
    getReg (setReg regs i v) j =
      if i = j then
        match v with
        | .num n => Val.num (n % 2^128)
        | _ => unpack (v.pack % 2^136)
      else getReg regs j := by
  split
  · subst j
    cases v
    · exact getReg_setReg_num _ _ _
    all_goals rw [getReg, setReg, readBits_putBits_same]
  · exact getReg_setReg_ne _ _ _ _ (by assumption)

theorem getReg_and (regs mask i : Nat) :
    getReg (regs &&& mask) i =
      if readBits mask (136*i) 136 = 0 then .unknown
      else if readBits mask (136*i) 136 = 2^136 - 1 then getReg regs i
      else unpack (readBits regs (136*i) 136 &&& readBits mask (136*i) 136) := by
  rw [getReg, readBits_and]
  split
  · rename_i zero
    rw [zero, Nat.and_zero]
    rfl
  split
  · rename_i full
    rw [full, Nat.and_two_pow_sub_one_eq_mod]
    unfold getReg readBits
    rw [Nat.mod_mod]
  · rfl

theorem readBits_putBits (old shift bits v low width : Nat) :
    readBits (putBits old shift bits v) low width =
      if low = shift ∧ width = bits then v % 2^bits
      else if low + width ≤ shift ∨ shift + bits ≤ low then readBits old low width
      else ((old ^^^ ((readBits old shift bits ^^^ (v % 2^bits)) <<< shift)) >>> low) % 2^width := by
  split
  · rename_i same
    obtain ⟨rfl, rfl⟩ := same
    exact readBits_putBits_same _ _ _ _
  split
  · exact readBits_putBits_disjoint _ _ _ _ _ _ (by assumption)
  · rfl

end Windows

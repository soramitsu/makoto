import RuntimeRepairFixed

/-! Arithmetic from the Sail guards named in `runtime_repair_sites.GUARDS` to the operand lengths
    required by the helper theorems. Each statement covers a family of call sites that the length
    analysis cannot bound without its path conditions. That a site has these operand lengths, and
    that its guard is evaluated before the call, is read from the Sail source and remains trusted. -/
namespace NiuePay.RuntimeRepairGuards
set_option autoImplicit false

/-- The precondition of the three append theorems for lengths `u` and `v`. -/
abbrev Fits (u v : Int) : Prop := 0 ≤ u ∧ 0 ≤ v ∧ v < 64 ∧ u + v ≤ 64

abbrev Width (n : Int) : Prop := n = 16 ∨ n = 32 ∨ n = 64
def exponent (n : Int) : Int := if n = 16 then 5 else if n = 32 then 8 else 11

/-- FPZero, FPInfinity, FPMaxNormal, FPOne, FPTwo, FPThree, FPOnePointFive, FPPointFive,
    FPDefaultNaN__1, VFPExpandImm, FPRecpX and FPRoundIntN: sign, exponent and fraction. -/
theorem format (n : Int) (h : Width n) :
    let e := exponent n
    let f := n - (e + 1)
    Fits 1 e ∧ Fits (1 + e) f ∧ Fits 1 (f - 1) ∧ Fits 1 (e - 1) ∧ Fits (e - 1) 1 ∧
      Fits 4 (f - 4) ∧ Fits 1 (e - 3) ∧ Fits (1 + (e - 3)) 2 := by
  rcases h with rfl | rfl | rfl <;> simp only [exponent] <;> decide

/-- FPRoundBase__1: results in all formats, including bfloat16 padded with zeros. -/
theorem rounded (n e f : Int) (h : Width n) (he : e = 5 ∨ e = 8 ∨ e = 11)
    (hf : f = 7 ∨ f = 10 ∨ f = 23 ∨ f = 52) (guard : n - (e + f + 1) ≥ 0) :
    Fits 1 e ∧ Fits (1 + e) f ∧ Fits (1 + e + f) (n - (e + f + 1)) ∧ Fits 1 (n - 1) := by
  omega

/-- FPConvertNaN: the matched width of the result with a 51-bit payload. -/
theorem convertNaN :
    Fits 1 (64 - 52) ∧ Fits (1 + (64 - 52)) 51 ∧ Fits 1 (32 - 23) ∧ Fits (1 + (32 - 23)) 22 ∧
      Fits 1 (16 - 10) ∧ Fits (1 + (16 - 10)) 9 := by decide

/-- FPRecipEstimate and FPRSqrtEstimate: the exponent slice and the fraction of each width. -/
theorem estimates :
    Fits 1 (16 - 11) ∧ Fits (1 + (16 - 11)) 10 ∧ Fits (1 + (16 - 11)) 8 ∧ Fits (6 + 8) 2 ∧
      Fits 1 (32 - 24) ∧ Fits (1 + (32 - 24)) 23 ∧ Fits (1 + (32 - 24)) 8 ∧ Fits (9 + 8) 15 ∧
      Fits (1 + (32 - 24)) 12 ∧ Fits (9 + 12) 11 ∧
      Fits 1 (64 - 53) ∧ Fits (1 + (64 - 53)) 52 ∧ Fits (1 + (64 - 53)) 8 ∧ Fits (12 + 8) 44 := by
  decide

/-- Strip, Auth and AddPAC: the pointer rebuilt around the authentication code. -/
theorem pointer (b : Int) (low : 0 ≤ b - 1) :
    (0 ≤ 56 - b - 1 → Fits 4 4 ∧ Fits 8 (56 - b) ∧ Fits (8 + (56 - b)) b) ∧
    (0 ≤ 64 - b - 1 → Fits (64 - b) b) ∧
    (b ≤ 54 → Fits 8 1 ∧ Fits 9 (55 - b) ∧ Fits (9 + (55 - b)) b) := by
  omega

/-- StageOA and AArch64_LeafBase: a base and the offset or zeros below it. -/
theorem base (m : Int) (low : 0 ≤ m) :
    (m ≤ 55 → Fits (56 - m) m) ∧ (m ≤ 47 → Fits (48 - m) m) := by
  omega

/-- The three translation table entry addresses, with an 8- or 16-byte descriptor. -/
theorem entry (lsb msb d : Int) (order : lsb ≤ msb) (size : d = 3 ∨ d = 4)
    (guard : 56 ≥ msb - lsb + 1 + d) : Fits (msb - lsb + 1) d := by
  omega

/-- AArch32_S1WalkLD and AArch32_S2Walk: table bases, indices and output addresses. -/
theorem walk (lsb msb b : Int) (low : 0 ≤ lsb) (order : lsb ≤ msb) (zero : 0 ≤ b) (high : b ≤ 39)
    (guard : msb < 32 ∨ 40 ≥ msb - lsb + 1 + 3) :
    Fits (msb - lsb + 1) 3 ∧ Fits (40 - b) b := by
  omega

/-- The A32 CRC32 instructions: size 64 is excluded by the first assertion of the body. -/
theorem checksum (size : Int) (h : size = 8 ∨ size = 16 ∨ size = 32 ∨ size = 64)
    (guard : size - 1 < 32) : Fits 32 size ∧ Fits size 32 := by
  omega

/-- Without that assertion the first append has a 64-bit operand and a 96-bit result. -/
theorem checksumUnguarded : ¬ Fits 32 64 := by decide

/-- DecodeBitMasks: both masks have the register width, so the bitfield and logical immediate
    bodies combine equal lengths and complement a nonempty vector. -/
theorem masks (m esize : Int) (h : m = 32 ∨ m = 64) (guard : esize * (m / esize) = m) :
    1 ≤ esize * (m / esize) ∧ esize * (m / esize) ≤ 64 := by rw [guard]; omega

#print axioms format
#print axioms rounded
#print axioms convertNaN
#print axioms estimates
#print axioms pointer
#print axioms base
#print axioms entry
#print axioms walk
#print axioms checksum
#print axioms checksumUnguarded
#print axioms masks
end NiuePay.RuntimeRepairGuards

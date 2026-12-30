import HostMixedReceiptResolve

/-! Unsigned bit operations give a value below the modulus at their
    actual width. An AND with a constant mask has a stronger bound,
    using only the low bits of that constant. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Limits

theorem unsigned (w : Nat) (x : BitVec w) :
    0 ≤ value false x ∧ value false x < (2 : Int)^w := by
  have h : (x.toNat : Int) < ((2^w : Nat) : Int) := Int.ofNat_lt.mpr x.isLt
  simp only [Int.natCast_pow,Int.cast_ofNat_Int] at h
  exact ⟨Int.natCast_nonneg _,h⟩

theorem width (op : Raw.Full.Goal.Op) (w : Nat) (a b : Int) :
    0 ≤ bitwise op w false a b ∧ bitwise op w false a b < (2 : Int)^w := by
  have pos : (0 : Int) < 2^w := by have h := unsigned w 0; omega
  cases op <;> first | exact unsigned _ _ | exact ⟨Int.le_refl _,pos⟩

def masked (w : Nat) (hi : Int) : Raw.Full.Goal.Op → Term → Bool
  | .band,.int k => decide (((BitVec.ofInt w k).toNat : Int) ≤ hi)
  | _,_ => false

def word (lo hi : Int) : Term → Bool
  | .word op w false _ b => decide (w ≤ 128 ∧ lo ≤ 0) &&
    (decide ((2 : Int)^w ≤ hi + 1) || masked w hi op b)
  | _ => false

variable [Meaning] {p : Schema.Program} {ρ : Valuation}

theorem maskedUpper {w : Nat} {hi : Int} {op : Raw.Full.Goal.Op} {b : Term}
    (ok : masked w hi op b = true) (a : Int) :
    bitwise op w false a (b.val p ρ).num ≤ hi := by
  unfold masked at ok
  split at ok
  · rename_i k
    refine Int.le_trans ?_ (of_decide_eq_true ok)
    change (((BitVec.ofInt w a &&& BitVec.ofInt w k).toNat) : Int) ≤ _
    rw [BitVec.toNat_and]
    exact Int.ofNat_le.mpr Nat.and_le_right
  contradiction

theorem inWord {lo hi : Int} {t : Term} (ok : word lo hi t = true) :
    lo ≤ (t.val p ρ).num ∧ (t.val p ρ).num ≤ hi := by
  unfold word at ok
  split at ok
  · rename_i op w a b
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ok
    obtain ⟨⟨_,low⟩,high⟩ := ok
    rw [Term.valWord,Image.numInt]
    have both := width op w (a.val p ρ).num (b.val p ρ).num
    refine ⟨Int.le_trans low both.1,?_⟩
    rcases high with top | mask
    · omega
    exact maskedUpper mask _
  contradiction

end Receipts.Limits

#print axioms Receipts.Limits.unsigned
#print axioms Receipts.Limits.width
#print axioms Receipts.Limits.maskedUpper
#print axioms Receipts.Limits.inWord
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText

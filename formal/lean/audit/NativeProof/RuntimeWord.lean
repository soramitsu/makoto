import audit.NativeProof.RuntimeWordSource
import audit.NativeProof.CoreExec

/-! The word model of usize and u64 arithmetic. It was read from the Rust
interpreter of revision 48cecfbf, which stored both as tagged signed 128-bit
integers. `HostWord` proves the same outcomes for toolchain/interp and every
in-range pair, including overflowing products. -/
namespace NativeProof.RuntimeWord
open CoreExec

def math : Op → Int → Int → Int
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)

def gate : Op → Bin | .add => .add | .sub => .sub | .mul => .mul

/-- Unchecked host addition and subtraction in these paths always fit i128.
This discharges the precondition for lifting either host primitive as the
mathematical operation, in both debug and optimized builds. -/
theorem host_bounds (op : Op) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    hostSafe op a b := by
  cases op with
  | add => unfold hostSafe; omega
  | sub => unfold hostSafe; omega
  | mul => exact True.intro

/-- Overflow in checked_mul short-circuits earlier than the target word
range check. Both exits reject precisely the mathematically out-of-range
results, even for inputs whose nonnegative product exceeds signed i128. -/
theorem execute_exact (op : Op) (a b : Int) :
    execute op a b =
      (if 0 ≤ math op a b ∧ math op a b < 2^64 then some (math op a b) else none) := by
  cases op <;> simp only [execute, math] <;> split <;> repeat' split
  all_goals first | rfl | exfalso; omega

private def returned (z : Int) : Val := .word z.toNat

private def inWord (n : Nat) : Option Val := do
  guard (n < 2^64)
  return .word n

private theorem nat_finish (n : Nat) :
    Option.map returned (if (0 : Int) ≤ n ∧ (n : Int) < 2^64 then some (n : Int) else none) =
      inWord n := by
  by_cases h : n < 2^64
  · have hi : (n : Int) < 2^64 := by omega
    rw [if_pos ⟨by omega, hi⟩]
    simp [inWord, guard, returned, h]
  · have hi : ¬(n : Int) < 2^64 := by omega
    rw [if_neg (by omega)]
    simp [inWord, guard, h]
    rfl

/-- The word model and the evaluator used in the
complete matrix-driver proof agree on success, failure and the exact value. -/
theorem agrees (op : Op) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    hostSafe op a b ∧ Option.map returned (execute op a b) = binary (gate op) (.word a) (.word b) := by
  refine ⟨host_bounds op a b ha hb, ?_⟩
  rw [execute_exact]
  cases op with
  | add =>
    change Option.map returned (if 0 ≤ (a : Int) + b ∧ (a : Int) + b < 2^64 then some ((a : Int) + b) else none) =
      inWord (a+b)
    exact nat_finish (a+b)
  | mul =>
    change Option.map returned (if 0 ≤ (a : Int) * b ∧ (a : Int) * b < 2^64 then some ((a : Int) * b) else none) =
      inWord (a*b)
    exact nat_finish (a*b)
  | sub =>
    change Option.map returned (if 0 ≤ (a : Int) - b ∧ (a : Int) - b < 2^64 then some ((a : Int) - b) else none) =
      ((guard (b ≤ a) : Option Unit) >>= fun _ => inWord (a-b))
    by_cases h : b ≤ a
    · rw [← Int.ofNat_sub h]
      simpa [guard, h] using nat_finish (a-b)
    · rw [if_neg (by omega)]
      simp [guard, h]
      rfl

theorem changed_operator : execute .add 2 3 = some 5 ∧ mutatedAdd 2 3 = none := by decide

end NativeProof.RuntimeWord

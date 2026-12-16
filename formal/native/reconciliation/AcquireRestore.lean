import AcquireTypes

/-!
Reuse the actual scratch prologue and the common return sequence on
either edge of reservation. Only the 64 saved bytes must agree with
the prologue. The header slots and the allocation result may change.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
open Lifetime.Failure (savedReg setupFrame Preserved leave)
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

def saves (x : Regs) (a : Memory) : Nat → Memory
  | 0 => a
  | n+1 => write64 (saves x a n) (offset (x 31 - 288) (224+8*n)) (x (savedReg n))

theorem saved (x : Regs) (a : Memory) : setupFrame x a = saves x a 8 := by rfl

variable {x y : Regs} {m a : Memory}

theorem kept (a : Memory) (fit : (x 31 - 288).toNat + 288 ≤ 2^64) {q : Word}
    (away : (x 31 - 288).toNat + 288 ≤ q.toNat) : setupFrame x a q = a q := by
  rw [saved]
  suffices ∀ n, n ≤ 8 → saves x a n q = a q from this 8 (by decide)
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [saves,write64,position (Nat.lt_of_lt_of_le (by omega) fit),if_neg (by omega)]
    exact ih (by omega)

private theorem byte (fit : (x 31 - 288).toNat + 288 ≤ 2^64)
    (i j : Nat) (hj : j < 8) (n : Nat) (hi : i < n) (hn : n ≤ 8) :
    saves x a n (offset (x 31 - 288) (224+8*i+j)) = some (lane (x (savedReg i)) j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [saves,write64,position (by omega),position (by omega)]
    by_cases eq : i = n
    · subst n
      rw [if_pos (by omega),← Nat.add_assoc (x 31 - 288).toNat (224+8*i) j,Nat.add_sub_cancel_left]
    · rw [if_neg (by omega)]
      exact ih (by omega) (by omega)

theorem bank (fit : (x 31 - 288).toNat + 288 ≤ 2^64) (sp : y 31 = x 31 - 288)
    (same : Preserved x y a m) (i : Nat) (hi : i < 8) :
    read64 m (offset (y 31) (224+8*i)) = some (x (savedReg i)) := by
  apply littleEndian
  intro j hj
  have join : offset (offset (y 31) (224+8*i)) j = offset (y 31) (224+(8*i+j)) := by
    simp [offset,BitVec.ofNat_add,BitVec.add_assoc]
  rw [join,same _ (by omega),saved,sp,← Nat.add_assoc 224]
  exact byte fit i j hj 8 hi (by decide)

theorem restored (fit : (x 31 - 288).toNat + 288 ≤ 2^64) (sp : y 31 = x 31 - 288)
    (same : Preserved x y a m) :
    ∃ z, leave y m = some z ∧ z.regs 31 = x 31 ∧ z.pc = x 30 ∧
      (∀ i, i < 8 → z.regs (savedReg i) = x (savedReg i)) ∧ z.mem = m := by
  have top : offset (y 31) 288 = x 31 := by rw [sp]; exact BitVec.sub_add_cancel _ _
  obtain ⟨z,done,stack,rest⟩ := Lifetime.Failure.restored y x m (bank fit sp same)
  exact ⟨z,done,stack.trans top,rest⟩

#print axioms saved
#print axioms kept
#print axioms bank
#print axioms restored
end NiuePay.A64.Deferred.Capture.Projection.Acquire

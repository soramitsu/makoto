import DropMemory

namespace NativeProof.StackStore
open DropMemory

-- STR X8 writes eight consecutive bytes, low byte first. The caller
-- separately establishes that the address range lies in its live frame.
def write (mem : Memory) (addr value : Nat) : Memory := fun p =>
  if addr ≤ p ∧ p < addr + 8 then some (UInt8.ofNat (value / 256 ^ (p - addr)))
  else mem p

theorem byte_at (mem : Memory) (addr value i : Nat) (hi : i < 8) :
    write mem addr value (addr + i) = some (UInt8.ofNat (value / 256 ^ i)) := by
  have inside : addr ≤ addr + i ∧ addr + i < addr + 8 := by omega
  rw [write, if_pos inside, Nat.add_sub_cancel_left]

theorem outside (mem : Memory) (addr value p : Nat) (sep : p < addr ∨ addr + 8 ≤ p) :
    write mem addr value p = mem p := by
  have disjoint : ¬ (addr ≤ p ∧ p < addr + 8) := by omega
  rw [write, if_neg disjoint]

theorem load_outside (mem : Memory) (addr value p width : Nat)
    (sep : p + width ≤ addr ∨ addr + 8 ≤ p) :
    load (write mem addr value) p width = load mem p width := by
  induction width generalizing p with
  | zero => rfl
  | succ width ih =>
    simp only [load, outside mem addr value p (by omega), ih (p + 1) (by omega)]

private theorem decode (mem : Memory) (addr value width : Nat) (fits : value < 256 ^ width)
    (bytes : ∀ i < width, mem (addr + i) = some (UInt8.ofNat (value / 256 ^ i))) :
    load mem addr width = some value := by
  induction width generalizing addr value with
  | zero =>
    have h : value = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fits)
    rw [h]; rfl
  | succ width ih =>
    have lo : mem addr = some (UInt8.ofNat value) := by simpa using bytes 0 (by omega)
    have bound : value / 256 < 256 ^ width := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
      exact fits
    have hi : load mem (addr + 1) width = some (value / 256) := by
      apply ih _ _ bound
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', show addr + 1 + i = addr + i.succ by omega]
      exact bytes i.succ (Nat.succ_lt_succ hi)
    rw [load, lo, hi]
    change some ((UInt8.ofNat value).toNat + 256 * (value / 256)) = some value
    rw [UInt8.toNat_ofNat']
    exact congrArg some (Nat.mod_add_div value 256)

theorem read_back (mem : Memory) (addr value : Nat) (fits : value < 2^64) :
    load (write mem addr value) addr 8 = some value :=
  decode _ _ _ _ fits (byte_at mem addr value)

run_cmd do
  checkNativeProofAxioms ``byte_at
  checkNativeProofAxioms ``outside
  checkNativeProofAxioms ``load_outside
  checkNativeProofAxioms ``read_back

end NativeProof.StackStore

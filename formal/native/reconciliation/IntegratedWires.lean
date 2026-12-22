import IntegratedShiftCall
import EffectA32Words

/-! A32 ASR including the amount-zero bypass and carry input. -/
namespace NiuePay.IntegratedWires
open IntegratedShiftCall EffectA32
set_option autoImplicit false
set_option maxHeartbeats 4000000

def expected (n i : Nat) :=
  if i = 32 then if n = 0 then 34 else min (n-1) 31 + 2
  else min (n+i) 31 + 2

def selectors (row n : Nat) :=
  (List.range 33).all (fun i => (row >>> (6*i)) % 64 == expected n i)

def covers (bank : List Nat) :=
  (List.range 256).all fun n => selectors (entry (fromSail bank) 2 n) n

theorem wire (bank : List Nat) (ok : covers bank = true)
    (n i : Nat) (amount : n < 256) (atBit : i < 33) :
    (entry (fromSail bank) 2 n >>> (6*i)) % 64 = expected n i := by
  have row := List.all_eq_true.mp ok n (List.mem_range.mpr amount)
  exact eq_of_beq (List.all_eq_true.mp row i (List.mem_range.mpr atBit))

theorem choose (x : BitVec 32) (ci : Bool) (i : Nat) (le : i ≤ 31) :
    pickS x.toNat ci (i+2) = x.getLsbD i := by
  have ne : (i+2 == 34) = false := by simp; omega
  simp [pickS,ne]

theorem dataBit (x : BitVec 32) (ci : Bool) (n i : Nat) (inside : i < 32) :
    pickS x.toNat ci (expected n i) = (x.sshiftRight n).getLsbD i := by
  rw [expected,if_neg (by omega),choose _ _ _ (Nat.min_le_right _ _),
      BitVec.getLsbD_sshiftRight]
  simp only [show ¬32 ≤ i by omega,decide_false,Bool.not_false,Bool.true_and]
  split
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]
    exact (BitVec.msb_eq_getLsbD_last x).symm

theorem carryBit (x : BitVec 32) (ci : Bool) (n : Nat) :
    pickS x.toNat ci (expected n 32) =
      if n = 0 then ci else IntegratedShiftCall.carry 32 x.toNat n := by
  cases n with
  | zero => simp [pickS,expected]
  | succ n =>
    rw [expected,if_pos rfl,if_neg (by omega),choose _ _ _ (Nat.min_le_right _ _)]
    simp only [IntegratedShiftCall.carry,BitVec.testBit_toNat]
    split
    · contradiction
    split
    · omega
    split
    · rw [Nat.min_eq_right (by omega)]
    · rw [Nat.min_eq_left (by omega)]

def wrapper (x : BitVec 32) (n ci : Nat) :=
  if n = 0 then (x.toNat,bit (ci == 1)) else
  let r := helper 32 x.toNat n
  (r.1,bit r.2)

theorem implemented (bank : List Nat) (ok : covers bank = true) (x : BitVec 32)
    (n ci : Nat) (amount : n < 256) :
    rotate (fromC bank) x.toNat 2 n ci = wrapper x n ci := by
  rw [operations bank bank rfl]
  let sel := fun i => pickS x.toNat (ci==1) ((entry (fromSail bank) 2 n >>> (6*i)) % 64)
  have value : (BitVec.ofBoolListLE ((List.range 32).map sel)).toNat = (x.sshiftRight n).toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [BitVec.testBit_toNat,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE]
    by_cases hi : i < 32
    · simp [List.getD,hi,sel,
        wire bank ok n i amount (by omega),dataBit x _ n i hi]
    · simp [List.getD,hi,
        BitVec.getLsbD_eq_getElem?_getD]
  have carry : sel 32 = if n = 0 then ci==1 else IntegratedShiftCall.carry 32 x.toNat n := by
    rw [show sel 32 = pickS x.toNat (ci==1) (expected n 32) by
        unfold sel; rw [wire _ ok _ _ amount (by decide)],carryBit]
  change ((BitVec.ofBoolListLE ((List.range 32).map sel)).toNat,bit (sel 32)) = _
  rw [value,carry,wrapper]
  split
  · rename_i zero
    simp [zero]
  · simp [helper,IntegratedShift.converted x n (by omega)]

#print axioms wire
#print axioms choose
#print axioms dataBit
#print axioms carryBit
#print axioms implemented
end NiuePay.IntegratedWires

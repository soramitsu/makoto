
open Norito.Release.LinkSlotMemory
structure Indexed where
  pc : Nat
  word : Nat
  base : Nat
  idx : Nat
  deriving Inhabited, DecidableEq

def storeOK (code : List (Nat × Nat)) (s : Indexed) : Bool :=
  code.contains (s.pc,s.word) && s.word &&& 0xffe0fc00 == 0x38206800 &&
  decodeWrite s.word == some (.indexed s.base s.idx 1)

def roomClass (cursor capacity : Nat) : Nat :=
  if cursor < capacity then 0 else if cursor == capacity then 1 else 2

theorem room {pos cap : Nat} (classed : roomClass pos cap = 0) : pos < cap := by
  unfold roomClass at classed
  split at classed <;> first | assumption | (split at classed <;> contradiction)

theorem addressIntact {ptr pos cap top : Nat} (fits : pos < cap) (mapped : ptr+cap < 2^64)
    (regs : Nat → BitVec 64) (s : Indexed) (base : regs s.base = BitVec.ofNat 64 ptr)
    (cursor : regs s.idx = BitVec.ofNat 64 pos) (a b : Nat → UInt8)
    (write : ∀ p, p ≠ (regs s.base+regs s.idx).toNat → b p = a p)
    (loan : ptr+cap ≤ top-8 ∨ top ≤ ptr) (p : Nat) (lo : top-8 ≤ p) (hi : p < top) :
    b p = a p := by
  have byAddr : (regs s.base+regs s.idx).toNat = ptr+pos := by
    rw [base,cursor,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  apply write
  rw [byAddr]
  omega

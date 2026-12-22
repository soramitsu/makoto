import HeapPrefix
import HeapBankData

/-! Heap reads in the Darwin entry observer's inlined pair of GMP
mpz_getlimbn calls. Code begins at the BL to step_vector in step_save.
Assume that call returns normally with X0 pointing to the observed,
unchanged header, _mp_size nonnegative, and output stores disjoint
from the header and data. This projection stops before advancing the
loop. It models the heap reads and the sources of the two output words,
without modeling the observer's stack frame or the called monitor. -/
namespace NiuePay.HeapBank
open HeapTransient HeapPrefix
set_option autoImplicit false
set_option maxHeartbeats 6000000

def code (i : Nat) := (HeapBankData.text >>> (32*i)) % (2^32)
def call (pc insn : Nat) := pc + (insn % 2^26)*4
def delta (insn : Nat) := (insn >>> 5) % 2^19

/-- The call and the return-side sign test in the sampled step_vector.
The two forward BLs in that callee target the heap index and bits hooks. -/
theorem linked :
    code 0 = 0x94000121 ∧ call 0x144c (code 0) = 0x18d0 ∧
    code (21+12) = 0x9400017f ∧ call 0x1900 (code (21+12)) = 0x1efc ∧
    code (21+18) = 0x940001f4 ∧ call 0x1918 (code (21+18)) = 0x20e8 ∧
    code (21+23) = 0xb9400408 ∧ code (21+24) = 0x37f80088 ∧
    code (21+27) = 0xd65f03c0 := by decide +kernel

/-- SUB W8,W8,#2 followed by CMN W8,#4 and B.HI. HI means that
the addition carries out of bit 31 and its truncated result is nonzero. -/
def high (n : Nat) :=
  let x := (n+2^32-2) % 2^32
  decide (2^32 ≤ x+4 ∧ (x+4) % 2^32 ≠ 0)

theorem branch {n : Nat} (positive : 0 < n) (sign : n < 2^31) : high n = true ↔ n = 1 := by
  unfold high
  simp only [decide_eq_true_eq]
  omega

inductive Read where
  | size
  | pointer
  | limb (index : Nat)
  deriving DecidableEq

/-- A result of none in one of the output positions is a zero word.
The indexed operands are loads from the indirect GMP limb array.
Each admitted instruction has fixed registers and addressing mode. -/
structure Result where
  loads : List Read
  low : Option Nat
  upper : Option Nat
  deriving DecidableEq

def run (insn : Nat → Nat) (n : Nat) : Option Result := do
  guard (insn 0 == 0x94000121 && insn 1 == 0xb9400408 && insn 2 == 0x340001c8 &&
         insn 10 == 0xf90006a8)
  if n = 0 then
    let z := 2 + delta (insn 2)
    guard (insn z == 0xd2800008 && insn (z+1) == 0xf90002bf && insn (z+2) == 0x17fffff8)
    return ⟨[.size],none,none⟩
  guard (insn 3 == 0xf9400409 && insn 4 == 0xf940012a && insn 5 == 0xf90002aa &&
         insn 6 == 0x51000908 && insn 7 == 0x3100111f && insn 8 == 0x54000168)
  if high n then
    let z := 8 + delta (insn 8)
    guard (insn z == 0xd2800008 && insn (z+1) == 0x17fffff6)
    return ⟨[.size,.pointer,.limb 0],some 0,none⟩
  guard (insn 9 == 0xf9400528)
  return ⟨[.size,.pointer,.limb 0,.limb 1],some 0,some 1⟩

def expected (n : Nat) : Result :=
  if n = 0 then ⟨[.size],none,none⟩
  else if n = 1 then ⟨[.size,.pointer,.limb 0],some 0,none⟩
  else ⟨[.size,.pointer,.limb 0,.limb 1],some 0,some 1⟩

theorem reads {n : Nat} (sign : n < 2^31) : run code n = some (expected n) := by
  by_cases z : n = 0
  · subst n
    decide +kernel
  by_cases one : n = 1
  · subst n
    decide +kernel
  have low : high n = false := Bool.eq_false_iff.mpr (fun eq => one ((branch (by omega) sign).mp eq))
  unfold run expected
  simp only [if_neg z, if_neg one, low]
  rfl

variable {h : History} {w : Wire} {r i k : Nat}

private theorem field {t id p off n : Nat} (hit : Permit h t id p 16)
    (nz : 0 < n) (bound : off+n ≤ 16) : Permit h t id (p+off) n := by
  obtain ⟨j,hj,a,eq,_,lo,up⟩ := hit
  exact ⟨j,hj,a,eq,nz,by omega,by omega⟩

theorem sizeLoad (safe : acceptTrace h = true) (ok : valid h w = true) (a : At h w r i)
    (op : (observed h w r i).op = 4) :
    let e := observed h w r i
    Permit h (tick h w r i) e.id (e.base+4) 4 :=
  field (HeapPrefix.header safe ok a (.inr op)).1 (by decide) (by decide)

theorem pointerLoad (safe : acceptTrace h = true) (ok : valid h w = true) (a : At h w r i)
    (op : (observed h w r i).op = 4) :
    let e := observed h w r i
    Permit h (tick h w r i) e.id (e.base+8) 8 :=
  field (HeapPrefix.header safe ok a (.inr op)).1 (by decide) (by decide)

/-- Every limb read by the projected machine path fits the active
allocation at the raw guard, including nonzero values in other states. -/
theorem significant (safe : acceptTrace h = true) (ok : valid h w = true) (a : At h w r i)
    (op : (observed h w r i).op = 4) (sign : (observed h w r i).b < 2^31)
    {result : Result} (exec : run code (observed h w r i).b = some result)
    (load : Read.limb k ∈ result.loads) :
    let e := observed h w r i
    Permit h (tick h w r i) e.c (e.d+k*8) 8 ∧ e.c ≠ e.id ∧ e.d % 8 = 0 := by
  rw [reads sign] at exec
  cases exec
  have lt : k < (observed h w r i).b := by
    unfold expected at load
    split at load
    · simp at load
    · split at load <;> simp at load <;> omega
  apply HeapPrefix.limb safe ok a op
  have signed := BitVec.toInt_eq_toNat_cond (BitVec.ofNat 32 (observed h w r i).b)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (observed h w r i).b < 2^32 by omega)] at signed
  split at signed <;> omega

theorem empty : run code 0 = some ⟨[.size],none,none⟩ := by decide +kernel

theorem controls :
    run (fun i => if i = 2 then 0x340001a8 else code i) 0 = none ∧
    run (fun i => if i = 8 then 0x54000169 else code i) 1 = none ∧
    run (fun i => if i = 9 then 0xf9400928 else code i) 2 = none := by decide +kernel

#print axioms linked
#print axioms branch
#print axioms reads
#print axioms sizeLoad
#print axioms pointerLoad
#print axioms significant
#print axioms empty
#print axioms controls
end NiuePay.HeapBank

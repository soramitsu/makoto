import IntegratedMemory

/-! MOPS setup. One view uses the generated unsigned shifts and masks, the
    other natural size bounds and 56-bit addition. The unknown direction
    choice is fixed to the generated false. Abort denotes rejection of the
    SETG alignment checks before any loop iteration. -/
namespace NiuePay.IntegratedMemory
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Writeback where
  dst : BitVec 64
  src : BitVec 64
  size : BitVec 64
  nzcv : BitVec 4
  deriving DecidableEq, Repr

def registers (a : Args) : Writeback :=
  ⟨a.dst,a.src,a.total,match a.mode with
    | .signedForward | .signedReverse => 0
    | .unsignedForward => 2
    | .unsignedReverse => 10⟩

def saturate (i : Input) : BitVec 64 :=
  match i.kind with
  | .cpy => if (i.size >>> 55) &&& 511 != 0 then 0x007fffffffffffff else i.size
  | .setg => if (i.size >>> 63) &&& 1 == 1 then 0x7ffffffffffffff0 else i.size
  | _ => if (i.size >>> 63) &&& 1 == 1 then 0x7fffffffffffffff else i.size

def low (x : BitVec 64) := x &&& 0x00ffffffffffffff

def walkForward (i : Input) (n : BitVec 64) : Bool :=
  if i.kind = .cpy then
    low i.src > low i.dst && low i.src < low (low i.dst + low n)
  else true

def fault (i : Input) (n : BitVec 64) : Bool :=
  i.kind == .setg && ((n != 0 && (i.dst &&& 15) != 0) || (n &&& 15) != 0)

def prologue (i : Input) : Option Writeback :=
  let n := saturate i
  if fault i n then none else
  let f := walkForward i n
  let d := i.dst + n
  let s := if copy i.kind then i.src + n else i.src
  if i.optionA then
    if f then some ⟨d,s,0-n,0⟩ else some ⟨i.dst,i.src,n,0⟩
  else
    if !f then some ⟨d,s,n,10⟩ else some ⟨i.dst,i.src,n,2⟩


theorem masked (x y : BitVec 64) (w : Nat) (h : y.toNat = 2^w-1) :
    (x &&& y).toNat = x.toNat % 2^w := by
  rw [BitVec.toNat_and,h,Nat.and_two_pow_sub_one_eq_mod]

theorem slice55 (x : BitVec 64) :
    ((x >>> 55) &&& 511 != 0) = decide (x.toNat ≥ 2^55) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,←BitVec.toNat_inj,masked _ _ 9 (by decide),
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,decide_eq_true_eq]
  change ¬x.toNat / 2^55 % 2^9 = 0 ↔ _
  have := x.isLt
  omega

theorem slice63 (x : BitVec 64) :
    ((x >>> 63) &&& 1 == 1) = decide (x.toNat ≥ 2^63) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,←BitVec.toNat_inj,masked _ _ 1 (by decide),
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,decide_eq_true_eq]
  change x.toNat / 2^63 % 2^1 = 1 ↔ _
  have := x.isLt
  omega

theorem sameSize (i : Input) : saturate i = limit i := by
  cases h : i.kind <;> simp only [saturate,h,limit,slice55,slice63,decide_eq_true_eq]

theorem sameDirection (i : Input) : walkForward i (limit i) = forward i := by
  have cmp (d s n : BitVec 64) :
      (low s > low d && low s < low (low d + low n)) =
      decide (s.setWidth 56 > d.setWidth 56 ∧
              s.setWidth 56 < d.setWidth 56 + n.setWidth 56) := by
    have mask (x : BitVec 64) : (low x).toNat = x.toNat % 2^56 :=
      masked x _ 56 (by decide)
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq,gt_iff_lt,BitVec.lt_def,
      mask,BitVec.toNat_setWidth,BitVec.toNat_add]
    omega
  by_cases h : i.kind = .cpy
  · simp [walkForward,forward,h,cmp]
  · simp [walkForward,forward,h]

theorem sameAlignment (i : Input) : fault i (limit i) = false ↔ Valid i := by
  have a (x : BitVec 64) : x &&& 15#64 = 0#64 ↔ x.toNat % 16 = 0 := by
    rw [←BitVec.toNat_inj,masked _ _ 4 (by decide)]
    rfl
  simp [fault,Valid,a]
  grind

theorem setup (i : Input) (ok : Valid i) :
    prologue i = some (registers (prepare i)) := by
  simp only [prologue,sameSize,sameDirection,(sameAlignment i).mpr ok,prepare]
  cases i.optionA <;> cases forward i <;> simp [registers]

theorem alignmentFault (i : Input) : prologue i = none ↔ ¬Valid i := by
  simp only [prologue,sameSize,←sameAlignment]
  cases fault i (limit i) <;> cases i.optionA <;> cases walkForward i (limit i) <;> simp

#print axioms masked
#print axioms slice55
#print axioms slice63
#print axioms sameSize
#print axioms sameDirection
#print axioms sameAlignment
#print axioms setup
#print axioms alignmentFault
end NiuePay.IntegratedMemory

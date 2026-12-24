import SailAddSites

/-! Normal effects for the non-addition integer calls in the retail slice.
The inputs are the decoder's group, SEE tag and argument vector in source
order. These are hand projections of the pinned AArch64 Sail operations,
not translations of the whole Sail evaluator. Read/write conventions for
XZR, stream PC and NZCV are those of the trajectory model. Only 32-bit
logical immediates with one 32-bit element occur. No non-flag-setting
logical immediate here writes SP. Only two 64-bit UBFM aliases occur. -/
namespace NiuePay.SailScalar
open SailFields (Call)
open RetailDecode (Registers Memory Effect cut xreg putX)
open Trajectory.Dispatch (Origin Group classify sourceCall cCall)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

inductive Plan where
  | csinc (d n m cond : Nat) (wide : Bool)
  | ccmp (nzcv n cond m : Nat) (immediate wide : Bool)
  | move (d value bits keepMask : Nat) (keep : Bool)
  | logical (d n imm : Nat) (useOr setFlags : Bool)
  | orr (d n m : Nat) (wide : Bool)
  | orn (d n m : Nat)
  | left (d n : Nat)
  | right (d n : Nat)
  deriving DecidableEq

def width (wide : Bool) := if wide then 64 else 32

/-- DecodeBitMasks with N=0, len=5, immediate=true. Reject an all-ones
element, replicated shorter elements and rotations outside this slice. -/
def logical (d n s rot : Nat) (useOr flags : Bool) : Option Plan := do
  guard (d < 32 && n < 32 && (d != 31 || flags) && s < 31 && rot < 32)
  let element := BitVec.ofNat 32 (2^(s+1)-1)
  return .logical d n (element.rotateRight rot).toNat useOr flags

def move (d imm half sf : Nat) (keep : Bool) : Option Plan := do
  let bits := width (sf == 1)
  guard (d < 32 && imm < 65536 && sf < 2 && half < bits / 16)
  let pos := 16 * half
  let preserve := ~~~((BitVec.ofNat bits 65535) <<< pos)
  return .move d (imm * 2^pos) bits preserve.toNat keep

def compare (flags n cond m sf : Nat) (imm : Bool) : Option Plan := do
  guard (flags < 16 && n < 32 && cond < 4 && m < 32 && sf < 2)
  return .ccmp flags n cond m imm (sf == 1)

/-- Both tags and fixed argument bits must match. Registers are data
operands. A CCMP immediate is supplied directly in the Rm position. -/
def lower : Group → Call → Option Plan
  | .immediate, (40,[d,n,s,r,0,0,0]) => logical d n s r false false
  | .immediate, (41,[d,n,s,r,0,3,0]) => logical d n s r false true
  | .immediate, (43,[d,n,s,r,0,1,0]) => logical d n s r true false
  | .immediate, (78,[d,n,60,61,1,2,1]) =>
    if d < 32 && n < 32 then some (.left d n) else none
  | .immediate, (78,[d,n,63,16,1,2,1]) =>
    if d < 32 && n < 32 then some (.right d n) else none
  | .immediate, (696,[d,imm,hw,3,0]) => move d imm hw 0 true
  | .immediate, (698,[d,imm,hw,2,sf]) => move d imm hw sf false
  | .reg, (54,[d,n,0,m,1,0,1,1]) =>
    if d < 32 && n < 32 && m < 32 then some (.orn d n m) else none
  | .reg, (55,[d,n,0,m,0,0,1,sf]) =>
    if d < 32 && n < 32 && m < 32 && sf < 2 then some (.orr d n m (sf == 1)) else none
  | .reg, (120,[f,n,c,m,1,sf]) => compare f n c m sf false
  | .reg, (122,[f,n,c,imm,1,sf]) => compare f n c imm sf true
  | .reg, (188,[d,n,1,c,m,0,sf]) =>
    if d < 32 && n < 32 && c < 4 && m < 32 && sf < 2 then
      some (.csinc d n m c (sf == 1)) else none
  | _, _ => none

def decoded (o : Origin) (w : Nat) : Option Plan := do
  let g ← classify w
  let args ← match o with
    | .sail => sourceCall g w
    | .generated => cCall g w
  lower g args

/-- UBFM with N=1, len=6, inzero=true, extend=false. After reducing
the zero terms, first mask the rotated source, then apply tmask. -/
def ubfm (x : BitVec 64) (s r : Nat) : BitVec 64 :=
  let wmask := (BitVec.ofNat 64 (2^(s+1)-1)).rotateRight r
  let tmask := BitVec.ofNat 64 (2^((s+64-r)%64+1)-1)
  (x.rotateRight r &&& wmask) &&& tmask

theorem ubfm_left (x : BitVec 64) : ubfm x 60 61 = x <<< 3 := by
  have masks :
      (BitVec.ofNat 64 (2^(60+1)-1)).rotateRight 61 = BitVec.allOnes 64 <<< 3 ∧
      BitVec.ofNat 64 (2^((60+64-61)%64+1)-1) = BitVec.allOnes 64 := by decide +kernel
  simp only [ubfm,masks.1,masks.2]
  ext i hi
  simp only [BitVec.getElem_and,BitVec.getElem_shiftLeft,BitVec.getElem_allOnes,
    BitVec.getElem_rotateRight,Bool.and_true]
  by_cases h : i < 3
  · simp [h]
  · simp [h,Bool.and_comm]

theorem ubfm_right (x : BitVec 64) : ubfm x 63 16 = x >>> 16 := by
  have masks :
      (BitVec.ofNat 64 (2^(63+1)-1)).rotateRight 16 = BitVec.allOnes 64 ∧
      BitVec.ofNat 64 (2^((63+64-16)%64+1)-1) = BitVec.allOnes 64 >>> 16 := by decide +kernel
  simp only [ubfm,masks.1,masks.2]
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes,BitVec.getLsbD_rotateRight]
  by_cases h : i < 48
  · simp [h,hi,show 16 + i < 64 by omega]
  · simp [h,show ¬16 + i < 64 by omega,BitVec.getLsbD_of_ge x (16+i) (by omega : 64 ≤ 16+i)]

/-- The retail model takes raw Nat registers. For overwide inputs only,
preserve its saturating complement and pre-truncation shift. These two
extensions are outside the 64-bit architectural state space. -/
def complement (x : Nat) : Nat :=
  if x < 2^64 then (~~~(BitVec.ofNat 64 x)).toNat else 0

def right (x : Nat) : Nat :=
  if x < 2^64 then (ubfm (BitVec.ofNat 64 x) 63 16).toNat else x >>> 16

theorem complement_eq (x : Nat) : complement x = RetailDecode.mask 64 - x := by
  unfold complement
  change _ = 2^64 - 1 - x
  split
  · next h => rw [BitVec.toNat_not,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  · omega

theorem right_eq (x : Nat) : right x = x >>> 16 := by
  unfold right
  split
  · next h => rw [ubfm_right,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  · rfl

theorem left_eq (d x : Nat) :
    putX d (ubfm (BitVec.ofNat 64 x) 60 61).toNat = putX d (x <<< 3) := by
  rw [ubfm_left,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat]
  simp only [putX,SailControl.trunc,Nat.mod_mod,Nat.shiftLeft_eq,Nat.mod_mul_mod]

def writes (r : Registers) : Plan → Option (List (Nat × Nat))
  | .csinc d n m cond wide => do
    let yes ← SailControl.holds (r 32) cond
    return putX d (cut (if yes then xreg r n else xreg r m + 1) (width wide))
  | .ccmp flags n cond m immediate wide => do
    let yes ← SailControl.holds (r 32) cond
    let rhs := if immediate then m else xreg r m
    let z := SailAddition.alu wide (xreg r n) rhs 1 true
    return [(32,if yes then z.2 else flags)]
  | .move d value bits keepMask keep =>
    let old := if keep then xreg r d &&& keepMask else 0
    some (putX d (cut (old ||| value) bits))
  | .logical d n imm useOr flags =>
    let v := if useOr then cut (xreg r n ||| imm) 32 else xreg r n &&& imm
    let nzcv := (if v.testBit 31 then 8 else 0) + if v = 0 then 4 else 0
    some (if flags then (32,nzcv) :: putX d v else putX d v)
  | .orr d n m wide => some (putX d (cut (xreg r n ||| xreg r m) (width wide)))
  | .orn d n m => some (putX d (xreg r n ||| complement (xreg r m)))
  | .left d n => some (putX d (ubfm (BitVec.ofNat 64 (xreg r n)) 60 61).toNat)
  | .right d n => some (putX d (right (xreg r n)))

def handler (o : Origin) (r : Registers) (pc w : Nat) : Option Effect := do
  let p ← decoded o w
  let updates ← writes r p
  return ⟨cut (pc+4) 64, updates, none⟩

#print axioms ubfm_left
#print axioms ubfm_right
#print axioms complement_eq
#print axioms left_eq
#print axioms right_eq
end NiuePay.SailScalar

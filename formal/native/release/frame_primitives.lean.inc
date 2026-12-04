import Lean
namespace Norito.Release.FramePrimitives
NATIVE_PROJECTIONS

def offsetValue (l : BitVec 32) (a : BitVec 64) :=
  if a = 0 ∨ a &&& (a-1) ≠ 0 then 0 else
  if l = 2 ∨ a ≤ 8 then 40 else if a = 16 then 48 else if a = 32 then 64 else a

-- Keep concrete bitvector widths visible to the SAT reflection. The equations
-- are definitionally identical to Makoto.Crc64.advance and its reflected bit step.
def crcAdvance : Nat → BitVec 64 → BitVec 64
  | 0,s => s
  | n+1,s => let x := crcAdvance n s; (x >>> (1 : Nat)) ^^^ (if x.getLsbD 0 then 0xc96c5795d7870f42 else 0)
NATIVE_GOALS
theorem offsetCorrect (arg a : BitVec 64) (domain : arg.setWidth 32 < (3 : BitVec 32)) :
    ((offsetNative arg a).1 && ((offsetNative arg a).2 == offsetValue (arg.setWidth 32) a)) = true := by
  unfold offsetNative offsetValue
  bv_decide (config := {binaryProofs := false,trimProofs := false})
SECOND_GOAL
theorem crcCorrect (s arg : BitVec 64) (b : BitVec 8) (domain : arg.setWidth 32 = b.setWidth 32) :
    ((crcNative s arg).1 && ((crcNative s arg).2 == ~~~(Makoto.Crc64Fold.byteUpdate (~~~s) b))) = true := by
  change ((crcNative s arg).1 && ((crcNative s arg).2 == ~~~(crcAdvance 8 (~~~s ^^^ b.setWidth 64)))) = true
  simp only [crcNative,crcAdvance]
  bv_decide (config := {binaryProofs := false,trimProofs := false})
SOURCE_JOIN
import NativeOffset
import NativeCrc
import audit.Norito.Crc64Contract
namespace Norito.Release.FramePrimitives
open MakotoPkg.m_frame MakotoPkg.m_payload

def layout : T_Layout → BitVec 32
  | .v_Fixed => 0 | .v_Compact => 1 | .v_Dense => 2

private theorem alignBits (a : BitVec 64) :
    Makoto.band 64 false a.toNat ((a.toNat-1 : Int) % 18446744073709551616) = ((a &&& (a-1)).toNat : Int) := by
  have co : BitVec.ofInt 64 ((a.toNat-1 : Int) % 18446744073709551616) = a-1 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt,BitVec.toNat_sub]
    have bound := a.isLt; change a.toNat < 18446744073709551616 at bound
    omega
  simp [Makoto.band,Makoto.ofBits,co]

private theorem offsetSource (l : T_Layout) (a : BitVec 64) :
    sf_offset l a.toNat = ((offsetValue (layout l) a).toNat : Int) := by
  unfold sf_offset offsetValue
  rw [alignBits]
  have z (n : BitVec 64) : ((n.toNat : Int) = 0) ↔ n = 0 := by
    constructor
    · intro e; apply BitVec.eq_of_toNat_eq; change n.toNat = 0; omega
    · rintro rfl; rfl
  have v (n : Nat) (h : n < 2^64) : ((a.toNat : Int) = n) ↔ a = BitVec.ofNat 64 n := by
    simp only [Int.ofNat_inj]; constructor
    · intro e; rw [← e]; simp
    · rintro rfl; simp [Nat.mod_eq_of_lt h]
  have le : ((a.toNat : Int) ≤ 8) ↔ a ≤ (8 : BitVec 64) := by change _ ↔ a.toNat ≤ 8; omega
  have a16 : ((a.toNat : Int) = 16) ↔ a = 16 := v 16 (by decide)
  have a32 : ((a.toNat : Int) = 32) ↔ a = 32 := v 32 (by decide)
  have badEq := or_congr (z a) (not_congr (z (a &&& (a-1))))
  by_cases bad : a = 0 ∨ a &&& (a-1) ≠ 0
  · rw [if_pos (badEq.mpr bad),if_pos bad]; rfl
  rw [if_neg (fun h => bad (badEq.mp h)),if_neg bad]
  have dl : l = .v_Dense ↔ layout l = 2 := by cases l <;> decide
  have smallEq := or_congr dl le
  by_cases small : layout l = 2 ∨ a ≤ 8
  · rw [if_pos (smallEq.mpr small),if_pos small]; rfl
  rw [if_neg (fun h => small (smallEq.mp h)),if_neg small]
  by_cases x16 : a = 16
  · rw [if_pos (a16.mpr x16),if_pos x16]; rfl
  rw [if_neg (fun h => x16 (a16.mp h)),if_neg x16]
  by_cases x32 : a = 32
  · rw [if_pos (a32.mpr x32),if_pos x32]; rfl
  rw [if_neg (fun h => x32 (a32.mp h)),if_neg x32]

theorem linkedPayloadStart (l : T_Layout) (arg a : BitVec 64) (abi : arg.setWidth 32 = layout l) :
    (offsetNative arg a).1 = true ∧ ((offsetNative arg a).2.toNat : Int) = sf_offset l a.toNat := by
  have valid : arg.setWidth 32 < (3 : BitVec 32) := by rw [abi]; cases l <;> decide
  obtain ⟨ok,out⟩ := Bool.and_eq_true_iff.mp (offsetCorrect arg a valid)
  rw [beq_iff_eq] at out
  exact ⟨ok,by rw [out,abi,offsetSource]⟩

theorem linkedExtendCrc (s arg : BitVec 64) (b : BitVec 8) (abi : arg.setWidth 32 = b.setWidth 32) :
    (crcNative s arg).1 = true ∧ ((crcNative s arg).2.toNat : Int) = sf_step s.toNat b.toNat := by
  obtain ⟨ok,out⟩ := Bool.and_eq_true_iff.mp (crcCorrect s arg b abi)
  rw [beq_iff_eq] at out
  have eq := Norito.Crc64Contract.step_correct (~~~s) b
  rw [BitVec.not_not] at eq
  exact ⟨ok,by rw [out]; exact eq.symm⟩
end Norito.Release.FramePrimitives
open Lean in
run_cmd do
  for th in [``Norito.Release.FramePrimitives.linkedPayloadStart,``Norito.Release.FramePrimitives.linkedExtendCrc] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Quot.sound,`Classical.choice].contains ax ||
          ax.toString.startsWith "Norito.Release.FramePrimitives.crcCorrect._native.bv_decide.ax_" ||
          ax.toString.startsWith "Norito.Release.FramePrimitives.offsetCorrect._native.bv_decide.ax_" do
        throwError "unexpected axiom {ax}"
#print axioms Norito.Release.FramePrimitives.linkedPayloadStart
#print axioms Norito.Release.FramePrimitives.linkedExtendCrc

import Makoto.Proof.Auto

namespace MakotoPkg
noncomputable section

def m_mask.sf_toggle (x0_x : Int) (x0_m : Int) : Int :=
  Makoto.bxor (32 : Nat) false x0_x x0_m

end
end MakotoPkg

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_x : Int) (x0_m : Int) (t0_0 : Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (4294967295 : Int))) →
    (h2 : ((0 : Int) ≤ x0_m) ∧ (x0_m ≤ (4294967295 : Int))) →
    (h3 : t0_0 = (Makoto.bxor (32 : Nat) false x0_x x0_m)) →
    (h4 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (4294967295 : Int))) →
    t0_0 = (MakotoPkg.m_mask.sf_toggle x0_x x0_m)

def G2 : Prop :=
  ∀ (x0_x : Int) (x0_m : Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (4294967295 : Int))) →
    (h2 : ((0 : Int) ≤ x0_m) ∧ (x0_m ≤ (4294967295 : Int))) →
    (MakotoPkg.m_mask.sf_toggle (MakotoPkg.m_mask.sf_toggle x0_x x0_m) x0_m) = x0_x

def G3 : Prop :=
  (240 : Int) = (MakotoPkg.m_mask.sf_toggle (255 : Int) (15 : Int))

def G4 : Prop :=
  ¬ ((255 : Int) = (MakotoPkg.m_mask.sf_toggle (255 : Int) (15 : Int)))

def G5 : Prop :=
  ∀ (x0_x : Int) (x0_m : Int) (t0_0 : Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (4294967295 : Int))) →
    (h2 : ((0 : Int) ≤ x0_m) ∧ (x0_m ≤ (4294967295 : Int))) →
    (h3 : t0_0 = (Makoto.bor (32 : Nat) false x0_x x0_m)) →
    (h4 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (4294967295 : Int))) →
    t0_0 = (MakotoPkg.m_mask.sf_toggle x0_x x0_m)

end MakotoPkg.Goals

open MakotoPkg.Goals
namespace MaskEvidence

theorem toggle : G1 := by unfold G1; ukehi_auto
theorem involution : G2 := by unfold G2; ukehi_auto
theorem positiveExample : G3 := by unfold G3; ukehi_auto
theorem negativeExample : G4 := by unfold G4; ukehi_auto

-- Mutation: the executable uses OR while the model uses XOR.
theorem rejectOr : ¬ G5 := by
  fail_if_success have : G5 := by unfold G5; ukehi_auto
  intro h
  exact (by decide : (1 : Int) ≠ MakotoPkg.m_mask.sf_toggle 1 1)
    (h 1 1 1 (by decide) (by decide) rfl (by decide))

end MaskEvidence

-- Operator coverage beyond the u32 package. A literal shift prints the
-- multiplier or divisor directly. A variable shift keeps the pow2 call.
namespace WordEvidence

theorem signedAllOnes (x : Int) (h : -128 ≤ x ∧ x ≤ 127) :
    Makoto.bxor 8 true x (-1) = -x - 1 := by ukehi_auto

theorem unsignedAllOnes (x : Int) (h : 0 ≤ x ∧ x ≤ 255) :
    Makoto.band 8 false x 255 = x := by ukehi_auto

theorem signedResultRange (x m : Int) :
    -128 ≤ Makoto.bor 8 true x m ∧ Makoto.bor 8 true x m ≤ 127 := by ukehi_auto

theorem signedWrap (x : Int) :
    Makoto.ofBits true (BitVec.ofInt 16 x) = (x + 32768) % 65536 - 32768 :=
  Makoto.Word.signed_wrap 15 x

theorem shiftAmount (k : Int) (h : 0 ≤ k ∧ k < 8) :
    0 < Makoto.pow2 k ∧ Makoto.pow2 k < 256 :=
  ⟨Makoto.Word.pow2_pos k, Makoto.Word.pow2_lt_two_pow (n := 8) h.1 h.2⟩

theorem variableShift (b : BitVec 16) (k : Int) :
    Makoto.ofBits true b / Makoto.pow2 k = Makoto.ofBits true (b.sshiftRight k.toNat) :=
  Makoto.Word.shr_signed b k

end WordEvidence

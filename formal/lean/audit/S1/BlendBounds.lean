import BlendIndex

/-! The two endpoint computations characterize arithmetic safety on the
whole interval. For an actual cut, show how to recover those computations
from the five validity checks when its prefix admits those endpoints. -/
namespace Makoto.S1.Blend
open Projection
open SignedSlice (Bounds)
open Cross (Vars Facts)

def InRange (k n : Nat) (c : Int) :=
  SignedScale.Word k ∧ SignedScale.Word n ∧ SignedScale.Word (↑n*c) ∧
  SignedScale.Word (↑k+↑n*c) ∧ Projection.Word 64 (↑k+↑n*c)

variable {u : Band} {cap : Nat} {b : Bounds}

theorem Band.of_limits (lo : InRange u.lo (cap-1) b.lo)
    (hi : InRange u.hi (cap-1) b.hi) : u.Fits cap b := by
  unfold InRange SignedScale.Word Projection.Word at lo hi
  unfold Fits down up SignedScale.Word
  omega

theorem Band.fits_iff (ord : u.lo ≤ u.hi) (valid : b.Ordered) (pos : 0 < cap) :
    u.Fits cap b ↔ ∀ k n c, u.Has k → n < cap → b.Has c → InRange k n c := by
  constructor
  · intro good k n c parent count factor
    obtain ⟨a,d,w,h,lo,_⟩ := Band.eval good parent count factor
    refine ⟨a,d,w,h,?_⟩
    unfold SignedScale.Word at h
    unfold Projection.Word
    omega
  intro good
  apply of_limits
  · exact good _ _ _ ⟨Nat.le_refl _,ord⟩ (by omega) ⟨valid.1,Int.le_refl _,valid.2.2⟩
  exact good _ _ _ ⟨ord,Nat.le_refl _⟩ (by omega) ⟨valid.2.1,valid.2.2,Int.le_refl _⟩

namespace Cut

-- This valuation assigns the mathematical values to fresh binders.
-- No machine range assumption on an intermediate is part of the probe.
def Probe (a : Cut) (hs : Facts) (k : Nat) (c : Int) :=
  ∃ ρ, Holds ρ hs ∧ Holds ρ a.toCut.body ∧
    ρ.ints a.parent = ↑k ∧ ρ.ints (a.r+3) = ↑(a.cap-1) ∧
    ρ.ints (a.ns.length+3+a.f) = c ∧
    ρ.ints (a.r+4) = ↑k ∧ ρ.ints (a.r+5) = ↑(a.cap-1) ∧
    ρ.ints (a.r+6) = ↑(a.cap-1)*c ∧ ρ.ints (a.r+7) = ↑k+↑(a.cap-1)*c

variable {a : Cut} {p : Forest.Piece} {hs : Facts} {vs : Vars}

theorem checked_probe {k : Nat} {c : Int} (h : a.Probe hs k c)
    (valid : Valid ((a.block p).emit vs hs)) : InRange k (a.cap-1) c := by
  simp only [block,ArrayCall.valid_append,valid_cons,valid_nil,and_true] at valid
  obtain ⟨⟨_,_,_,_,first,second,multiply,add,cast⟩,_⟩ := valid
  obtain ⟨ρ,prior,down,idx,count,coeff,par,d,w,sum⟩ := h
  have one : SignedScale.Word k := by
    have ok := SignedSlice.signed_iff.mp (first ρ (holds_append.mpr ⟨prior,down⟩))
    simpa only [E.eval,idx] using ok
  have parent : Holds ρ a.fromParent := by
    refine holds_append.mpr ⟨down,SignedSlice.bind_iff.mpr ?_⟩
    simp only [par,idx,E.eval,one,and_self]
  have two : SignedScale.Word (a.cap-1 : Nat) := by
    have ok := SignedSlice.signed_iff.mp (second ρ (holds_append.mpr ⟨prior,parent⟩))
    simpa only [E.eval,count] using ok
  have counter : Holds ρ a.fromCount := by
    refine holds_append.mpr ⟨parent,SignedSlice.bind_iff.mpr ?_⟩
    simp only [d,count,E.eval,two,and_self]
  have prod : SignedScale.Word (↑(a.cap-1)*c) := by
    have ok := SignedSlice.signed_iff.mp (multiply ρ (holds_append.mpr ⟨prior,counter⟩))
    simpa only [product,E.eval,d,coeff] using ok
  have mul : Holds ρ a.weighted := by
    refine holds_append.mpr ⟨counter,SignedSlice.bind_iff.mpr ?_⟩
    simp only [product,E.eval,w,d,coeff,prod,and_self]
  have total : SignedScale.Word (↑k+↑(a.cap-1)*c) := by
    have ok := SignedSlice.signed_iff.mp (add ρ (holds_append.mpr ⟨prior,mul⟩))
    simpa only [Cut.sum,E.eval,par,w] using ok
  have last : Holds ρ a.total := by
    refine holds_append.mpr ⟨mul,SignedSlice.bind_iff.mpr ?_⟩
    simp only [Cut.sum,E.eval,sum,par,w,total,and_self]
  have ok := (word_iff _ _ _).mp (cast ρ (holds_append.mpr ⟨prior,last⟩))
  exact ⟨one,two,prod,total,by simpa only [E.eval,sum] using ok⟩

theorem fits_of_rows (low : a.Probe hs u.lo b.lo) (high : a.Probe hs u.hi b.hi)
    (valid : Valid ((a.block p).emit vs hs)) : u.Fits a.cap b :=
  Band.of_limits (checked_probe low valid) (checked_probe high valid)

end Cut
end Makoto.S1.Blend

import DualMixSyntax
import ForestRunStep
import SignedSliceRun

/-! After a grant, compute both additions and bind the results of the
three RangeCheck instructions. Each check must leave the allocation
slot, the moved box, the inputs and earlier range aliases undisturbed. -/
namespace Makoto.S1.DualMix
open Forest (State Roots Delta)
open Loans
open Chain (Ends)
open SignedSlice (atU)

set_option maxHeartbeats 1300000

def checkRange (root dst site : Nat) (s : Frame) : Option Frame := do
  let t ← (execute ⟨6,site⟩ s (.bind dst (.binary .add (.copy 14)
    (.const (.num .usize 0))))).toOption
  let u ← (execute ⟨6,site+1⟩ t (.bind (dst+1) (.binary .add (.copy 15)
    (.const (.num .usize 0))))).toOption
  (execute ⟨6,site+2⟩ u (.range ⟨root,[]⟩ (.copy dst) (.copy (dst+1))
    (dst+2) (dst+3))).toOption

def ranges (s : Frame) : Option Frame := do
  let a ← checkRange 0 18 8 s
  let b ← checkRange 1 22 11 a
  checkRange 2 26 14 b

variable {r dst l h n : Nat} {s : Frame} {a : Roots}

theorem checkRange_ok (site : Nat)
    (base : State [n,n,n] s a) (root : r < 3) (far : 18 ≤ dst)
    (size : (a r).length = n) (small : n ≤ 65535) (ord : l < h) (bound : h ≤ n)
    (lo : s 14 = some (.num .usize l)) (hi : s 15 = some (.num .usize h)) :
    ∃ t, checkRange r dst site s = some t ∧ State [n,n,n] t a ∧
      Ends t (dst+2) l h ∧ Delta 3 dst (dst+4) s t := by
  let t := atU s dst l
  let u := atU t (dst+1) h
  let v := atU u (dst+2) l
  let w := atU v (dst+3) h
  have first := Forest.compute (d := 0) (dst := dst) ⟨6,site⟩ lo (by omega)
  have second := Forest.compute (d := 0) (s := t) (dst := dst+1) ⟨6,site+1⟩
    ((slot_frame _ _ (show 15 ≠ dst by omega)).trans hi) (by omega)
  have between : State [n,n,n] u a :=
    (base.slot _ (show 3 ≤ dst by omega)).slot _ (show 3 ≤ dst+1 by omega)
  have read := Forest.copied_range (s := u) (dst := dst) (r := r) (l := l) (h := h)
    ⟨6,site+2⟩ ((slot_frame _ _ (show dst ≠ dst+1 by omega)).trans (if_pos rfl))
    (if_pos rfl) (between.root _ root) (base.typed _ root) ord (by rwa [size])
  refine ⟨w,?_,(between.slot _ (show 3 ≤ dst+2 by omega)).slot _ (show 3 ≤ dst+3 by omega),?_,?_⟩
  · unfold t at second
    unfold u t at read
    simp only [atU,Int.natCast_zero,Nat.add_zero] at first second read
    simp only [checkRange,first,second,read,Except.toOption,Bind.bind,Option.bind]
    rfl
  · have lf : l < 2^64 := by omega
    have hf : h < 2^64 := by omega
    simp [Ends,index,w,v,atU,setSlot,Value.num,Forest.fits lf,Forest.fits hf,guard]
  exact (Delta.slot s _ (by omega) (by omega)).trans ((Delta.slot t _ (by omega) (by omega)).trans
    ((Delta.slot u _ (by omega) (by omega)).trans (Delta.slot v _ (by omega) (by omega))))

theorem ranges_ok (base : State [n,n,n] s a)
    (small : n ≤ 65535) (ord : l < h) (bound : h ≤ n)
    (lo : s 14 = some (.num .usize l)) (hi : s 15 = some (.num .usize h)) :
    ∃ t, ranges s = some t ∧ State [n,n,n] t a ∧
      Forest.Checked (windows l h) t 16 0 ∧ Delta 3 18 30 s t := by
  obtain ⟨p,r₁,b₁,e₁,f₁⟩ := checkRange_ok (r := 0) (dst := 18) 8 base
    (by decide) (by decide) (base.len 0 (by simp)) small ord bound lo hi
  obtain ⟨q,r₂,b₂,e₂,f₂⟩ := checkRange_ok (r := 1) (dst := 22) 11 b₁
    (by decide) (by decide) (base.len 1 (by simp)) small ord bound
    ((f₁.off 14 (by decide) (by decide)).trans lo)
    ((f₁.off 15 (by decide) (by decide)).trans hi)
  have f : Delta 3 18 26 s q :=
    (f₁.widen (by decide) (by decide)).trans (f₂.widen (by decide) (by decide))
  obtain ⟨u,r₃,b₃,e₃,f₃⟩ := checkRange_ok (r := 2) (dst := 26) 14 b₂
    (by decide) (by decide) (base.len 2 (by simp)) small ord bound
    ((f.off 14 (by decide) (by decide)).trans lo)
    ((f.off 15 (by decide) (by decide)).trans hi)
  have g : Delta 3 22 30 p u :=
    (f₂.widen (by decide) (by decide)).trans (f₃.widen (by decide) (by decide))
  refine ⟨u,by simp [ranges,r₁,r₂,r₃],b₃,?_,
    (f.widen (by decide) (by decide)).trans (f₃.widen (by decide) (by decide))⟩
  constructor <;> simp only [windows,Nat.zero_add]
  · exact e₁.agree (g.off _ (by decide) (by decide)) (g.off _ (by decide) (by decide))
  · exact e₂.agree (f₃.off _ (by decide) (by decide)) (f₃.off _ (by decide) (by decide))
  exact e₃

end Makoto.S1.DualMix

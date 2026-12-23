import SplitMixSafe
import GridRunCountdown
import SignedSliceRun

/-! The helper plans name the three pairs of range aliases. Each operand
of each addition is loaded from a slot at runtime. -/
namespace Makoto.S1.SplitMix
open Forest (State Roots Delta)
open Chain (Ends)
open SignedSlice (atU)
open Loans

set_option maxHeartbeats 1200000

def Values.offset (p : Values) : Nat → Int
  | 0 => p.a
  | 1 => p.b
  | 2 => p.d
  | 3 => p.e
  | 4 => p.f
  | _ => p.g

def Offsets (p : Values) (s : Frame) :=
  ∀ i < 6, s (12+i) = some (.num .usize (p.offset i).toNat)

def checkRange (root src dst site : Nat) (s : Frame) : Option Frame := do
  let t ← (execute ⟨6,site⟩ s (.bind dst (.binary .add (.copy 24) (.copy src)))).toOption
  let u ← (execute ⟨6,site+1⟩ t (.bind (dst+1) (.binary .add (.copy 24) (.copy (src+1))))).toOption
  (execute ⟨6,site+2⟩ u (.range ⟨root,[]⟩ (.copy dst) (.copy (dst+1))
    (dst+2) (dst+3))).toOption

def ranges (s : Frame) : Option Frame := do
  let a ← checkRange 0 12 27 19 s
  let b ← checkRange 1 14 31 22 a
  checkRange 2 16 35 25 b

variable {q : Shape} {p : Values} {r dst l h n k src : Nat} {s t : Frame} {a : Roots}

theorem Offsets.keep {lo hi : Nat} (old : Offsets p s)
    (d : Delta 3 lo hi s t) (high : 18 ≤ lo) : Offsets p t :=
  fun i lt => (d.off _ (by omega) (by omega)).trans (old i lt)

theorem add_ok (site dst : Nat) (left : s src = some (.num .usize k))
    (right : s r = some (.num .usize l)) (ok : k+l < 2^64) :
    execute ⟨6,site⟩ s (.bind dst (.binary .add (.copy src) (.copy r))) =
      .ok (atU s dst (k+l)) := by
  simp only [execute,eval,Forest.copied left,Forest.copied right,need,Bind.bind,Except.bind]
  change (do
    let (v,u) ← (do
      let y ← checked ⟨6,site⟩ .usize ((k : Int) + l)
      pure (Value.scalar y,s))
    pure (setSlot u dst (some v))) = _
  rw [← Int.natCast_add,checked,if_pos (Forest.fits ok)]
  rfl

theorem checkRange_ok (site : Nat) (base : State q.sizes s a) (root : r < 3)
    (far : 27 ≤ dst) (early : src < 17) (size : (a r).length = n)
    (small : n ≤ 65535) (ord : l < h) (bound : k+h ≤ n)
    (idx : s 24 = some (.num .usize k))
    (lo : s src = some (.num .usize l)) (hi : s (src+1) = some (.num .usize h)) :
    ∃ t, checkRange r src dst site s = some t ∧ State q.sizes t a ∧
      Ends t (dst+2) (k+l) (k+h) ∧ Delta 3 dst (dst+4) s t := by
  let t := atU s dst (k+l)
  let u := atU t (dst+1) (k+h)
  let v := atU u (dst+2) (k+l)
  let w := atU v (dst+3) (k+h)
  have first := add_ok site dst idx lo (by omega)
  have second := add_ok (s := t) (site+1) (dst+1)
    ((slot_frame _ _ (show 24 ≠ dst by omega)).trans idx)
    ((slot_frame _ _ (show src+1 ≠ dst by omega)).trans hi) (by omega)
  have between : State q.sizes u a :=
    (base.slot _ (show 3 ≤ dst by omega)).slot _ (show 3 ≤ dst+1 by omega)
  have read := Forest.copied_range (s := u) (dst := dst) (r := r) (l := k+l) (h := k+h)
    ⟨6,site+2⟩ ((slot_frame _ _ (show dst ≠ dst+1 by omega)).trans (if_pos rfl))
    (if_pos rfl) (between.root _ root) (base.typed _ root) (by omega) (by rwa [size])
  refine ⟨w,?_,(between.slot _ (show 3 ≤ dst+2 by omega)).slot _ (show 3 ≤ dst+3 by omega),?_,?_⟩
  · unfold t at second
    unfold u t at read
    simp only [checkRange,first,second,read,Except.toOption,Bind.bind,Option.bind]
    rfl
  · have lf : k+l < 2^64 := by omega
    have hf : k+h < 2^64 := by omega
    simp [-Int.natCast_add,Ends,index,w,v,atU,setSlot,Value.num,Forest.fits lf,Forest.fits hf,guard]
  exact (Delta.slot s _ (by omega) (by omega)).trans ((Delta.slot t _ (by omega) (by omega)).trans
    ((Delta.slot u _ (by omega) (by omega)).trans (Delta.slot v _ (by omega) (by omega))))

theorem ranges_ok (base : State q.sizes s a) (b : q.Bounded) (ok : p.call.Fits q.sizes k)
    (idx : s 24 = some (.num .usize k)) (ps : Offsets p s) :
    ∃ t, ranges s = some t ∧ State q.sizes t a ∧
      Forest.Checked p.call t 25 k ∧ Delta 3 27 39 s t := by
  obtain ⟨v,r₁,b₁,e₁,f₁⟩ := checkRange_ok (r := 0) (src := 12) (dst := 27) 19 base
    (by decide) (by decide) (by decide) (base.len 0 (by simp [Shape.sizes])) b.1
    ok.1.1 ok.1.2 idx (ps 0 (by decide)) (ps 1 (by decide))
  have p₁ := ps.keep f₁ (by decide)
  obtain ⟨w,r₂,b₂,e₂,f₂⟩ := checkRange_ok (r := 1) (src := 14) (dst := 31) 22 b₁
    (by decide) (by decide) (by decide) (base.len 1 (by simp [Shape.sizes])) b.2.1
    ok.2.1.1 ok.2.1.2 ((f₁.off 24 (by decide) (by decide)).trans idx)
    (p₁ 2 (by decide)) (p₁ 3 (by decide))
  have f : Delta 3 27 35 s w :=
    (f₁.widen (by decide) (by decide)).trans (f₂.widen (by decide) (by decide))
  have p₂ := ps.keep f (by decide)
  obtain ⟨u,r₃,b₃,e₃,f₃⟩ := checkRange_ok (r := 2) (src := 16) (dst := 35) 25 b₂
    (by decide) (by decide) (by decide) (base.len 2 (by simp [Shape.sizes])) b.2.2.1
    ok.2.2.1 ok.2.2.2 ((f.off 24 (by decide) (by decide)).trans idx)
    (p₂ 4 (by decide)) (p₂ 5 (by decide))
  have g : Delta 3 31 39 v u :=
    (f₂.widen (by decide) (by decide)).trans (f₃.widen (by decide) (by decide))
  refine ⟨u,by simp [ranges,r₁,r₂,r₃],b₃,?_,
    (f.widen (by decide) (by decide)).trans (f₃.widen (by decide) (by decide))⟩
  exact ⟨e₁.agree (g.off _ (by decide) (by decide)) (g.off _ (by decide) (by decide)),
    e₂.agree (f₃.off _ (by decide) (by decide)) (f₃.off _ (by decide) (by decide)),e₃⟩

end Makoto.S1.SplitMix

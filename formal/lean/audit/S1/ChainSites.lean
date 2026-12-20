import ChainRun
import ChainStep

/-! Advance through every allocation, including skips. The next site
gets both the updated roots and proof that its own option and box slots
are still vacant. Its later writes cannot revive an earlier owner. -/
namespace Makoto.S1.Chain

variable {q : Shape} {s : Frame} {a : Roots} {gs : List Call} {grants : Grants}
    {k src site dst limit : Nat} {sizes : Nat → Nat} {x : Int}

theorem Shape.sizes_small (bound : q.Bounded) (j : Nat) (lt : j < 3) : q.sizes j < 2^64 := by
  obtain ⟨p,t,r,_⟩ := bound
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp only [sizes,triple] <;> omega

theorem Shape.limit_small (bound : q.Bounded) : q.limit < 2^64 := by
  have h := bound.2.2.2.1
  unfold Shape.limit
  cases form : q.form <;> rw [form] at h
  · exact h.2
  · exact h.2.2.2.1
  · exact h.2.1

theorem sequence_ok (small : ∀ j, j < 3 → sizes j < 2^64)
    (ord : ∀ g ∈ gs, g.Bounded) (fits : ∀ g ∈ gs, g.Fits sizes limit)
    (base : State sizes s a) (idx : s src = some (.num .usize k))
    (arg : s 4 = some (.num .u8 x)) (lo : 4 < dst) (early : 2 < src)
    (before : src < dst) (inside : k < limit) (free : Vacant s dst gs) :
    ∃ t, sequence (grants k) src gs site dst s = some t ∧
      State sizes t (effect grants k x gs site a) ∧
      Stable dst (dst + 8 * gs.length) s t ∧ Vacant t dst gs ∧ ScalarTemps s t := by
  induction gs generalizing a site dst s with
  | nil => exact ⟨s,rfl,base,fun _ _ _ => rfl,trivial,fun _ _ => .inl rfl⟩
  | cons g gs ih =>
    rw [Vacant] at free
    obtain ⟨t,ran,mid,keep,opt,box,ends⟩ := Call.step_with_locals site (grants k site) base idx arg
      before lo small (ord g List.mem_cons_self).1 (fits g List.mem_cons_self) inside free.1
    have temps : ScalarTemps s t := by
      intro j pos
      rcases ends j pos with eq | ⟨n,scalar⟩
      · exact .inl eq
      · exact .inr ⟨.num .usize n,scalar⟩
    have vacant : Vacant t (dst+8) gs := free.2.keep fun j off => keep j (by omega) (.inr off)
    obtain ⟨u,tail,out,rest,clear,later⟩ := ih (site := site+6) (dst := dst+8)
      (fun _ mem => ord _ (List.mem_cons_of_mem _ mem))
      (fun _ mem => fits _ (List.mem_cons_of_mem _ mem)) mid
      ((keep src early (.inl before)).trans idx) ((keep 4 (by decide) (.inl lo)).trans arg)
      (by omega) (by omega) vacant
    refine ⟨u,by simp [sequence,ran,tail],out,?_,?_,temps.trans later⟩
    · intro j pos off
      rw [List.length_cons,Nat.mul_succ] at off
      exact (rest j pos (by omega)).trans (keep j pos (by omega))
    · exact ⟨⟨(rest dst (by omega) (.inl (by omega))).trans opt,
        (rest (dst+1) (by omega) (.inl (by omega))).trans box⟩,clear⟩

theorem Shape.atIndex_ok (bounded : q.Bounded) (safe : q.Safe)
    (base : State q.sizes s a) (idx : s src = some (.num .usize k))
    (arg : s 4 = some (.num .u8 x)) (lo : 4 < dst) (early : 2 < src)
    (before : src < dst) (inside : k < q.limit) (free : Vacant s dst q.calls) :
    ∃ t, atIndex q.calls grants site src dst s = some t ∧
      State q.sizes t (effect grants k x q.calls site a) ∧
      Stable dst (dst + 8 * q.calls.length) s t ∧ Vacant t dst q.calls ∧ ScalarTemps s t := by
  have fit : Ty.usize.Fits k := by
    have small := Shape.limit_small bounded
    change (0 : Int) ≤ k ∧ (k : Int) ≤ 18446744073709551615
    omega
  have read : index s src = some k := by simp [index,idx,Value.num,guard,fit]
  unfold atIndex
  rw [read]
  exact sequence_ok (Shape.sizes_small bounded) bounded.2.2.2.2.2 safe.2.2.2.1
    base idx arg lo early before inside free

end Makoto.S1.Chain

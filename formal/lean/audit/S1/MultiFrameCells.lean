import MultiFrameRows

/-! Compare the fixed address of each snapshot to the actual computed
range bounds. Arbitrary returned slices are allowed on the grant path. -/
namespace Makoto.S1.MultiFrame
open Projection

variable {ρ : Env} {r : Nat} {q : Shape}

-- On the grant edge read disjointness follows from operand equalities
-- of that edge. The refusal edge simply restores the incoming version.
theorem frame_cell {s : Forest.Cursor} {g : Forest.Call} {n i : Nat} {j : Int}
    (off : (r = g.a.root → j < ρ.ints i + g.a.lo ∨ ρ.ints i + g.a.hi ≤ j) ∧
      (r = g.c.root → j < ρ.ints i + g.c.lo ∨ ρ.ints i + g.c.hi ≤ j))
    (post : Holds ρ (s.after n i g)) :
    Makoto.Seq.get (ρ.lists ((s.step g).root r)) j =
      Makoto.Seq.get (ρ.lists (s.root r)) j := by
  obtain ⟨⟨_,yes⟩,a,c⟩ := Forest.after_iff.mp post
  have granted (ok : ρ.options (s.base+1) ≠ none) := by
    obtain ⟨before,after⟩ := holds_append.mp (yes ok)
    have ranges := (holds_append.mp before).2
    simp only [Forest.Cursor.ranges,holds_append,Forest.arg_iff] at ranges
    simp only [Forest.Cursor.restore,holds_cons,holds_nil,and_true] at after
    exact And.intro ranges after
  simp only [Forest.Cursor.step]
  split
  · rename_i root
    have sep := off.1 root
    rw [root]
    refine Blend.joined_get (lo := ρ.ints (s.base+5)) (hi := ρ.ints (s.base+6))
      (reply := ρ.lists (s.base+15)) (Classical.em _).symm ?_ a.1 a.2 ?_
    · exact fun ok => (granted ok).2.2.2.2.2.2.2.1
    intro ok
    obtain ⟨⟨⟨rng,_⟩,_⟩,_,_,_,_,len,_⟩ := granted ok
    have left : ρ.ints (s.base+5) = _ := rng.2.1.1.trans rng.1.1.1
    have right : ρ.ints (s.base+6) = _ := rng.2.2.1.1.trans rng.1.2.1
    exact ⟨rng.2.1.2.1,rng.2.2.2.1,rng.2.2.2.2,len,by rw [left,right]; omega⟩
  split
  · rename_i root
    have sep := off.2 root
    rw [root]
    refine Blend.joined_get (lo := ρ.ints (s.base+13)) (hi := ρ.ints (s.base+14))
      (reply := ρ.lists (s.base+16)) (Classical.em _).symm ?_ c.1 c.2 ?_
    · exact fun ok => (granted ok).2.2.2.2.2.2.2.2
    intro ok
    obtain ⟨⟨_,rng⟩,_,_,_,_,_,len,_⟩ := granted ok
    have left : ρ.ints (s.base+13) = _ := rng.2.1.1.trans rng.1.1.1
    have right : ρ.ints (s.base+14) = _ := rng.2.2.1.1.trans rng.1.2.1
    exact ⟨rng.2.1.2.1,rng.2.2.2.1,rng.2.2.2.2,len,by rw [left,right]; omega⟩
  rfl

theorem preserved (safe : q.Safe) (h : Holds ρ q.back) :
    Snap q ρ 41 42 := by
  obtain ⟨body,after⟩ := holds_append.mp h
  have down := (body_iff.mp body).1.1
  have snap := (from_down down).2.1
  have len := Forest.after_lengths (down_lengths down) after
  obtain ⟨live,_,_,lo,hi⟩ := sum_bounds body
  obtain ⟨left,right⟩ := (safe.2.2.2.1 live).2
  refine ⟨len 0 (by change 0 < 3; decide),len 2 (by change 2 < 3; decide),?_,?_⟩
  · refine (frame_cell (r := 0) (j := ρ.ints 3 + q.left) ?_ after).trans snap.2.2.1
    simp [Shape.call]
    omega
  refine (frame_cell (r := 2) (j := ρ.ints 3 + q.right) ?_ after).trans snap.2.2.2
  simp [Shape.call]
  omega

theorem max_bound (bound : q.Bounded) (safe : q.Safe) (live : q.Live) :
    q.l + q.span ≤ 65535 := by
  have fit : q.l + q.span + q.b ≤ q.n0 := (safe.2.2.2.1 live).1.1.2
  have := bound.1 q.n0 (by simp [Shape.sizes])
  omega

theorem sums_valid (bound : q.Bounded) (safe : q.Safe) : Valid q.sums := by
  simp only [Shape.sums,valid_cons,valid_nil,and_true]
  constructor
  · intro τ h
    obtain ⟨entry,_,_,_,k,m,ek,lk,_,lm⟩ := from_down h
    obtain ⟨_,⟨lo,_⟩,_,_,hi,_⟩ := entry_iff.mp entry
    have up := max_bound bound safe ⟨by omega,by omega⟩
    unfold Shape.span at up
    apply (word_iff _ _ _).mpr
    change Word 64 (τ.ints 3 + τ.ints 12)
    unfold Word
    omega
  intro τ h
  obtain ⟨down,add⟩ := holds_append.mp h
  have eq : τ.ints 20 = τ.ints 3 + τ.ints 12 := (Cross.asNum_iff.mp add).1
  obtain ⟨entry,_,_,_,k,m,ek,lk,em,lm⟩ := from_down down
  obtain ⟨_,⟨lo,_⟩,_,_,hi,_⟩ := entry_iff.mp entry
  have up := max_bound bound safe ⟨by omega,by omega⟩
  unfold Shape.span at up
  apply (word_iff _ _ _).mpr
  change Word 64 (τ.ints 20 + τ.ints 19)
  unfold Word
  omega

theorem call_valid (bound : q.Bounded) (safe : q.Safe) :
    Valid (cursor.rows 3 21 q.call bodyVars q.body) := by
  apply Forest.rows_valid (ns := q.sizes) bound.1 bound.2.2.2.2.2.1
  intro τ h
  obtain ⟨live,lo,hi,le,up⟩ := sum_bounds h
  refine ⟨down_lengths (body_iff.mp h).1.1,(τ.ints 21).toNat,by omega,?_⟩
  exact Dispatch.fits_mono (safe.2.2.2.1 live).1 (by omega)

end Makoto.S1.MultiFrame

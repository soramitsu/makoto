import BlendBounds

/-! At a leading countdown the cut can take its full cap while the
parent and the selected signed parameter take either pair of endpoints.
Construct each valuation without assuming any arithmetic result fits. -/
namespace Makoto.S1.Blend
open Projection

def Shape.firstCut (q : Shape) (js : List Nat) (flag : Bool) (cap f : Nat) : Cut :=
  ⟨⟨q.sizes,js,startCursor q.sizes.length q.factors.length,flag,cap,0⟩,q.sizes.length,f⟩

private def model (q : Shape) (a : Cut) (k : Nat) (cs : Nat → Int) : Env :=
  let n := q.sizes.length
  let v := a.cap-1
  let p := (v : Int) * cs a.f
  { ints := fun j =>
      if j = n then k
      else if j = n+1 then 0
      else if j = n+2 then q.m
      else if j < a.s.base then cs (j-(n+3))
      else if j = a.s.base then seed a.second k q.m
      else if j = a.r then a.cap
      else if j = a.r+4 then k
      else if j = a.r+6 then p
      else if j = a.r+7 then k+p
      else v
    lists := fun j =>
      let root := if j < n then j else a.js[j-(a.s.base+1)]?.getD 0
      Multi.zeros (Forest.size q.sizes root)
    flags := fun _ => true }

variable {q : Shape} {js : List Nat} {cap f k : Nat} {flag : Bool} {cs : Nat → Int}

private theorem by_index {j : Nat} (mem : j ∈ js) : js[js.idxOf j]? = some j := by
  induction js with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : x = j
    · simp [e]
    simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr e,ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))]

set_option maxHeartbeats 1500000 in
theorem Shape.first_probe (bound : q.Bounded) (slot : f < q.factors.length)
    (lim : cap < 2^64) (pos : 0 < cap) (low : q.low ≤ k) (high : k ≤ q.l)
    (input : q.Input cs) : (q.firstCut js flag cap f).Probe q.entry k (cs f) := by
  let a := q.firstCut js flag cap f
  let ρ := model q a k cs
  let n := q.sizes.length
  have base : a.s.base = n+3+q.factors.length := rfl
  have start : a.r = a.s.base+1+js.length := rfl
  have i : ρ.ints n = ↑k := by simp [ρ,model,n]
  have x : ρ.ints (n+1) = 0 := by simp [ρ,model,n]
  have j : ρ.ints (n+2) = ↑q.m := by simp [ρ,model,n]
  have cf (r : Nat) (hr : r < q.factors.length) : ρ.ints (n+3+r) = cs r := by
    change a.s.base = q.sizes.length+3+q.factors.length at base
    have before : n+3+r < a.s.base := by unfold n; omega
    simp only [ρ,model,← show n = q.sizes.length from rfl,
      if_neg (show n+3+r ≠ n by omega),if_neg (show n+3+r ≠ n+1 by omega),
      if_neg (show n+3+r ≠ n+2 by omega),if_pos before,Nat.add_sub_cancel_left]
  have pre : Holds ρ q.entry := by
    simp only [Shape.entry,holds_append,Forest.arrays_iff,holds_cons,holds_nil,
      word_iff,Cross.less,E.eval,and_true]
    refine ⟨⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,?_,?_,?_⟩,?_⟩
    · intro r hr
      simpa [ρ,model,hr] using Multi.array_zero (Forest.size q.sizes r)
    · rw [i]; exact Multi.fit (Nat.lt_of_le_of_lt high bound.2.1)
    · rw [x]
      unfold Word
      decide
    · rw [j]; exact Multi.fit bound.2.2.1
    · intro t ht
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
      have lt := List.mem_range.mp hr
      apply SignedSlice.signed_iff.mpr
      change SignedScale.Word (ρ.ints (n+3+r))
      rw [cf r lt]
      exact (input _ lt).1
    · rw [i]; exact Int.ofNat_le.mpr low
    · rw [i]; exact Int.ofNat_le.mpr high
    · rw [j]
      exact Int.le_refl _
    intro t ht
    obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp ht
    have lt := List.mem_range.mp hr
    have b : Holds ρ (SignedSlice.bounds (q.factor r) (n+3+r)) := by
      simp only [SignedSlice.bounds,holds_cons,holds_nil,and_true,E.eval,
        SignedSlice.eval_literal,cf r lt]
      exact (input _ lt).2
    exact b t ht
  have after (d : Nat) (late : a.s.base ≤ d) : ρ.ints d =
      if d = a.s.base then ↑(seed flag k q.m)
      else if d = a.r then ↑cap
      else if d = a.r+4 then ↑k
      else if d = a.r+6 then ↑(cap-1)*cs f
      else if d = a.r+7 then ↑k+↑(cap-1)*cs f
      else ↑(cap-1) := by
    have big : q.sizes.length+2 < d := by unfold n at base; omega
    simp only [ρ,model,if_neg (show d ≠ q.sizes.length by omega),
      if_neg (show d ≠ q.sizes.length+1 by omega),if_neg (show d ≠ q.sizes.length+2 by omega),
      if_neg (Nat.not_lt.mpr late)]
    rfl
  have init : ρ.ints a.s.base = ↑(seed flag k q.m) := by
    rw [after _ (Nat.le_refl _),if_pos rfl]
  have live : ρ.ints a.r = ↑cap := by
    rw [after _ (by omega),if_neg (by omega),if_pos rfl]
  have slots :
      ρ.ints (a.r+2) = ↑(cap-1) ∧ ρ.ints (a.r+3) = ↑(cap-1) ∧
      ρ.ints (a.r+4) = ↑k ∧ ρ.ints (a.r+5) = ↑(cap-1) ∧
      ρ.ints (a.r+6) = ↑(cap-1)*cs f ∧ ρ.ints (a.r+7) = ↑k+↑(cap-1)*cs f := by
    rw [after _ (by omega),after _ (by omega),after _ (by omega),
        after _ (by omega),after _ (by omega),after _ (by omega)]
    simp only [if_neg (show a.r+2 ≠ a.s.base by omega),if_neg (show a.r+3 ≠ a.s.base by omega),
      if_neg (show a.r+4 ≠ a.s.base by omega),if_neg (show a.r+5 ≠ a.s.base by omega),
      if_neg (show a.r+6 ≠ a.s.base by omega),if_neg (show a.r+7 ≠ a.s.base by omega)]
    simp
  refine ⟨ρ,pre,?_,i,slots.2.1,cf _ slot,slots.2.2⟩
  change Holds ρ a.toCut.body
  rw [Dispatch.Cut.body,holds_append,Dispatch.Cut.cut,holds_append,holds_append,
    Dispatch.Cut.init,Cross.asNum_iff,Grid.cutFacts_iff,Grid.counter_iff,Grid.down_iff]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · change ρ.ints a.s.base = ρ.ints (seed flag n (n+2)) ∧ Word 64 (ρ.ints a.s.base)
    rw [init]
    cases flag
    · exact ⟨i.symm,Multi.fit (Nat.lt_of_le_of_lt high bound.2.1)⟩
    exact ⟨j.symm,Multi.fit bound.2.2.1⟩
  · intro r hr
    change r ∈ js at hr
    change Projection.Array (Forest.size q.sizes r) (ρ.lists (a.s.base+1+js.idxOf r))
    have big : ¬ a.s.base+1+js.idxOf r < q.sizes.length := by unfold n at base; omega
    simpa [ρ,model,big,show a.js = js from rfl,by_index hr] using
      Multi.array_zero (Forest.size q.sizes r)
  · rw [live]
    exact ⟨Multi.fit lim,Int.le_refl _,(decide_eq_true (Int.ofNat_lt.mpr pos)).symm,rfl⟩
  rw [live,slots.1,slots.2.1]
  unfold Word
  omega

theorem Shape.factor_ordered (bound : q.Bounded) (slot : f < q.factors.length) :
    (q.factor f).Ordered := by
  simp only [factor,List.getElem?_eq_getElem slot,Option.getD_some]
  exact bound.2.2.2.2.1 _ (List.getElem_mem slot)

theorem Shape.leading_fits {body more : Code} (bound : q.Bounded)
    (first : q.code = .loop flag cap f body more) (pos : 0 < cap)
    (valid : Valid q.goals) : (Band.mk q.low q.l).Fits cap (q.factor f) := by
  have ord := bound.2.2.2.2.2.1
  rw [first,Code.Bounded] at ord
  obtain ⟨lim,slot,_⟩ := ord
  let a := q.firstCut (cuts q.sizes.length body) flag cap f
  have code := (ArrayCall.valid_append.mp (ArrayCall.valid_append.mp valid).1).2
  rw [piece,first,Code.gen,Forest.Piece.seq] at code
  have leading := (ArrayCall.valid_append.mp code).1
  apply Cut.fits_of_rows (a := a) _ _ leading
  · exact first_probe (cs := fun j => (q.factor j).lo) bound slot lim pos
      (Nat.le_refl _) bound.2.2.2.1 fun j hj =>
        let h := factor_ordered bound hj
        ⟨h.1,Int.le_refl _,h.2.2⟩
  exact first_probe (cs := fun j => (q.factor j).hi) bound slot lim pos
    bound.2.2.2.1 (Nat.le_refl _) fun j hj =>
      let h := factor_ordered bound hj
      ⟨h.2.1,h.2.2,Int.le_refl _⟩

end Makoto.S1.Blend

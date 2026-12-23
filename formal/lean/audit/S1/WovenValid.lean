import WovenProbe
import WovenSufficient

/-! A nonempty slice needs its range checks and the later precondition.
Realize the arithmetic binders before using either loan. -/
namespace Makoto.S1.Woven
open Projection
open Cross (Vars Facts)
open Forest (Lengths)
open SignedSlice (bind_iff signed_iff cast_iff)

variable {q : Shape} {τ : Env} {a b j : Nat} {c : Int} {hs : Facts} {vs : Vars}

theorem Shape.small (bound : q.Bounded) (i : Nat) : q.stop i < 2^64 := by
  unfold stop Forest.size
  cases h : q.ends[i]? with
  | none => decide
  | some n => exact bound.2.2.2.2.2.2.2 n (List.mem_of_getElem? h)

theorem Model.probed (m : Model q τ a b c) (bound : q.Bounded)
    (good : Valid (q.before.rows vs hs)) (ready : Holds τ hs) (word : Word 64 (place a b c))
    (le : j ≤ q.n) : Holds τ (q.before.prior hs j) := by
  induction j with
  | zero => exact Site.prior_iff.mpr ⟨ready,m.grant,fun _ h => False.elim (by omega)⟩
  | succ j ih =>
    have pre := ih (by omega)
    obtain ⟨first,second⟩ := valid_cons.mp ((Site.rows_iff.mp good).1 j le)
    refine Site.prior_iff.mpr ⟨ready,m.grant,?_⟩
    intro i lt
    by_cases eq : i = j
    · subst i
      have low : τ.ints (q.u0+4) ≤ ↑(q.stop j) := first τ pre
      have high : (q.stop j : Int) ≤ ↑(τ.lists (q.before.s.root j)).length :=
        (valid_cons.mp second).1 τ pre
      obtain ⟨x,y⟩ := m.aliases j le
      apply Cross.bounds_iff.mpr
      rw [x,y]
      exact ⟨⟨m.k.symm,word⟩,⟨rfl,Multi.fit (Shape.small bound j)⟩,m.k ▸ low,high⟩
    exact (Site.prior_iff.mp pre).2.2 i (by omega)

theorem Model.room (m : Model q τ a b c) (bound : q.Bounded)
    (good : Valid q.goals) : Room q (place a b c) := by
  rw [body_iff] at good
  simp only [Shape.compute,SignedTree.prepend,valid_cons,Row.valid,row] at good
  obtain ⟨one,two,three,four,five,six,rest⟩ := good
  have aa := signed_iff.mp (one τ m.context)
  have xa : Holds τ (SignedSlice.bind q.u0 (.iv (q.outer.r+3))) :=
    bind_iff.mpr ⟨m.x.trans m.first.symm,by rw [m.x,← m.first]; exact aa⟩
  have x := holds_append.mpr ⟨m.context,xa⟩
  have bb := signed_iff.mp (two τ x)
  have xb : Holds τ (SignedSlice.bind (q.u0+1) (.iv (q.inner.r+3))) :=
    bind_iff.mpr ⟨m.y.trans m.second.symm,by rw [m.y,← m.second]; exact bb⟩
  have y := holds_append.mpr ⟨x,xb⟩
  have dd := signed_iff.mp (three τ y)
  have d : Holds τ (SignedSlice.bind (q.u0+2) (.sub (.iv q.u0) (.iv (q.u0+1)))) := by
    apply bind_iff.mpr
    simp only [E.eval,m.x,m.y,m.diff] at dd ⊢
    exact ⟨trivial,dd⟩
  have z := holds_append.mpr ⟨y,d⟩
  have hh := signed_iff.mp (four τ z)
  have h : Holds τ (SignedSlice.bind (q.u0+3) (.add (.iv (q.u0+2)) (.iv (q.n+3)))) := by
    apply bind_iff.mpr
    simp only [E.eval,m.diff,m.bias,m.sum,place] at hh ⊢
    exact ⟨trivial,hh⟩
  have u := holds_append.mpr ⟨z,h⟩
  have lo : Word 64 (τ.ints (q.u0+3)) := (word_iff _ _ _).mp (five τ u)
  rw [m.sum] at lo
  have k : Holds τ (SignedSlice.castTo (q.u0+4) (q.u0+3)) :=
    cast_iff.mpr ⟨m.k.trans m.sum.symm,by rw [m.k]; exact lo⟩
  have v := holds_append.mpr ⟨u,k⟩
  have hi : Word 64 (τ.ints (q.n+3)) := (word_iff _ _ _).mp (six τ v)
  have r : Holds τ (SignedSlice.castTo (q.u0+5) (q.n+3)) :=
    cast_iff.mpr ⟨m.m.trans m.bias.symm,by rw [m.m,← m.bias]; exact hi⟩
  have ok := (ArrayCall.valid_append.mp rest).1
  have full := m.probed bound ok (holds_append.mpr ⟨v,r⟩) lo (Nat.le_refl _)
  refine ⟨lo.1,?_⟩
  intro j lt
  have alias := (Site.prior_iff.mp full).2.2 j lt
  have left : τ.ints (q.u0+4) < ↑(q.stop j) :=
    (Site.nonempty alias).mp ((Site.rows_iff.mp ok).2 j lt τ full)
  have right := (Cross.bounds_iff.mp alias).2.2.2
  rw [m.k] at left
  rw [(m.aliases j lt).2] at right
  have len : Lengths τ q.sizes q.before.s.root := (inside m.context).1
  rw [len j lt] at right
  exact ⟨left,Int.ofNat_le.mp right⟩

theorem Shape.necessary (bound : q.Bounded) (good : Valid q.goals) : q.Safe := by
  intro u v
  have ord : q.low ≤ q.high := bound.2.2.2.2.1.2.2
  obtain ⟨_,lo⟩ := realize bound u (show q.v-1 < q.v by omega) (Int.le_refl _) ord
  obtain ⟨_,hi⟩ := realize bound (show q.u-1 < q.u by omega) v ord (Int.le_refl _)
  have left := (lo.room bound good).nonneg
  unfold place at left
  refine ⟨by omega,?_⟩
  intro j mem
  have right := (hi.room bound good).fits j (List.mem_range.mp mem)
  unfold place at right
  omega

theorem Shape.valid_iff (bound : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨necessary bound,sufficient bound⟩

end Makoto.S1.Woven

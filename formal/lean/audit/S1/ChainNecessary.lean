import ChainModels
import ChainSufficient

/-! Probe the largest index admitted by each cut. At a positive
counter the overflow and descent rows together force a unit step. -/
namespace Makoto.S1.Chain
open Projection
open Cross (Vars Facts test someTest lengthEq array less asNum dec rank bounds part required)

variable {q : Shape}

theorem last_base (s : Cursor) (gs : List Call) : s.base ≤ (s.last gs).base := by
  induction gs generalizing s with
  | nil => exact Nat.le_refl _
  | cons g gs ih => exact Nat.le_trans (Nat.le_add_right _ 15) (ih (s.next g))

theorem zero_iff {ρ : Env} {rs : Nat → Nat} :
    Zero ρ q.sizes rs ↔ ρ.lists (rs 0) = Multi.zeros q.n ∧
      ρ.lists (rs 1) = Multi.zeros q.m ∧ ρ.lists (rs 2) = Multi.zeros q.r := by
  constructor
  · exact fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩
  · rintro ⟨x,y,z⟩ i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact x
    · exact y
    · exact z

set_option maxHeartbeats 2200000

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.goals) : q.Safe := by
  have lim := bound.2.2.2.1
  have rows := (ArrayCall.valid_append.mp valid).2
  unfold Shape.caller at rows
  unfold Shape.Safe Shape.limit
  cases f : q.form <;> rw [f] at rows lim
  case branch l =>
    obtain ⟨pos,small⟩ := lim
    obtain ⟨checks,post⟩ := ArrayCall.valid_append.mp rows
    have off : 2 < (branch.last q.calls).base :=
      Nat.lt_of_lt_of_le (by decide : 2 < branch.base) (last_base branch q.calls)
    obtain ⟨p,t,r⟩ := exit_sizes (i := l) off (posts_iff.mp post) (holds_append.mpr
      ⟨inputs_iff.mpr (sample_input off small),Cross.holds_one.mpr
        (show false = decide ((l : Int) < l) by simp)⟩)
    have fits := (Shape.reach bound checks (k := l-1) (xs := branchCells q (l-1))
      (by omega) rfl (branch_facts (by omega) small) rfl rfl
      (zero_iff.mpr ⟨rfl,rfl,rfl⟩)).1
    rw [show l-1+1 = l by omega] at fits
    exact ⟨p,t,r,fits,trivial⟩
  case loop l v d =>
    obtain ⟨_,small,pos,limit,_⟩ := lim
    simp only [ArrayCall.valid_append,posts_iff,valid_cons,valid_nil,and_true] at rows
    obtain ⟨⟨⟨start,preserve,down,over⟩,checks⟩,post⟩ := rows
    have entry : (l : Int) ≤ v := start (sample q 6 l 0 false)
      (init_iff.mpr (sample_init small (Nat.le_refl l)))
    have sub : Word 64 (1 - ↑d) :=
      (word_iff _ _ _).mp (over _ (loop_cut (k := 1) pos (by decide) true rfl))
    have step : d ≤ 1 := by unfold Word at sub; omega
    obtain ⟨fits,u,after⟩ := Shape.reach bound checks (k := v-d) (xs := loopCells q v (v-d))
      (by omega) rfl (loop_facts pos (Nat.le_refl v) limit (by omega)) rfl rfl
      (zero_iff.mpr ⟨rfl,rfl,rfl⟩)
    have dec : 0 ≤ (v : Int) ∧ (↑(v-d) : Int) < ↑v :=
      down _ (holds_append.mpr ⟨after,Cross.holds_one.mpr (preserve _ after)⟩)
    rw [show v-d+1 = v by omega] at fits
    have done := lengths_iff.mp (post _ (loop_cut (Nat.zero_le v) (by decide) false rfl))
    simp [sample,Multi.zeros] at done
    exact ⟨done.1.symm,done.2.1.symm,done.2.2.symm,fits,Int.ofNat_le.mp entry,by omega⟩
  case recur l d =>
    obtain ⟨pos,small,_⟩ := lim
    simp only [ArrayCall.valid_append,posts_iff,valid_cons,valid_nil,and_true] at rows
    obtain ⟨⟨⟨over,checks⟩,_,down⟩,post⟩ := rows
    have one : Holds (sample q 6 1 0 true) (recTest q l) :=
      rec_iff.mpr ⟨⟨⟨sample_input (by decide) (by decide),Int.ofNat_le.mpr pos⟩,rfl⟩,rfl⟩
    have sub : Word 64 (1 - ↑d) := (word_iff _ _ _).mp (over _ one)
    have step : d ≤ 1 := by unfold Word at sub; omega
    obtain ⟨fits,u,after⟩ := Shape.reach bound checks (k := l-d) (xs := recCells q l (l-d))
      (by omega) rfl (rec_facts pos (Nat.le_refl l) small (by omega)) rfl rfl
      (zero_iff.mpr ⟨rfl,rfl,rfl⟩)
    have dec : 0 ≤ (l : Int) ∧ (↑(l-d) : Int) < ↑l := down _ after
    rw [show l-d+1 = l by omega] at fits
    have off : 2 < (recur.last q.calls).base+6 := by omega
    obtain ⟨p,t,r⟩ := exit_sizes (i := 0) off post (holds_append.mpr
      ⟨holds_append.mpr ⟨inputs_iff.mpr (sample_input off (by decide)),
        Cross.holds_one.mpr (Int.natCast_nonneg l)⟩,Cross.holds_one.mpr rfl⟩)
    exact ⟨p,t,r,fits,by change d = 1; omega⟩

theorem Shape.iff_safe (bound : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨Shape.necessary bound,Shape.sufficient bound⟩

end Makoto.S1.Chain

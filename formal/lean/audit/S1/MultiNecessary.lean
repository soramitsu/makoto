import MultiModels
import MultiSufficient

/-! The zero-index probe reaches every guarded site. The last index
admitted by the guard or loop invariant tests both roots independently.
For countdowns the smallest positive counter first forces a unit step. -/
namespace Makoto.S1.Multi
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

variable {q : Shape}
set_option maxHeartbeats 2200000

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.goals) : q.Safe := by
  have lim := bound.2.2.1
  unfold Shape.goals at valid
  unfold Shape.Safe
  cases f : q.form <;> rw [f] at valid lim
  case branch l =>
    obtain ⟨pos,small⟩ := lim
    obtain ⟨rows,post⟩ := ArrayCall.valid_append.mp valid
    have off : 1 < (q.code.gen 2 branch).next.base := by
      rw [Code.layout q.code branch q.n q.m 0]
      simp only [branch]
      omega
    obtain ⟨p,t⟩ := exit_sizes (i := l) off (posts_iff.mp post) (holds_append.mpr
      ⟨inputs_iff.mpr (sample_input off small),Cross.holds_one.mpr
        (show false = decide ((l : Int) < l) by simp)⟩)
    have reach (k : Nat) (lt : k < l) := Shape.reach bound rows
      (k := k) (xs := branchCells q k) (by omega) rfl (branch_facts lt small) rfl ⟨rfl,rfl⟩
    obtain ⟨_,_,left,right⟩ := reach (l-1) (by omega)
    exact ⟨p,t,(reach 0 pos).2.1 rfl,by omega,by omega⟩
  case loop l v d =>
    obtain ⟨_,small,pos,limit,_⟩ := lim
    simp only [ArrayCall.valid_append,posts_iff,valid_cons,valid_nil,and_true] at valid
    obtain ⟨⟨⟨start,preserve,down,over⟩,rows⟩,post⟩ := valid
    have entry : (l : Int) ≤ v := start (sample q 5 l 0 false)
      (init_iff.mpr (sample_init small (Nat.le_refl l)))
    have sub : Word 64 (1 - ↑d) :=
      (word_iff _ _ _).mp (over _ (loop_cut (k := 1) pos (by decide) true rfl))
    have step : d ≤ 1 := by unfold Word at sub; omega
    have reach (a : Nat) (gt : 0 < a) (le : a ≤ v) := Shape.reach bound rows
      (k := a-d) (xs := loopCells q a (a-d)) (by omega) rfl
      (loop_facts gt le limit (by omega)) rfl ⟨rfl,rfl⟩
    obtain ⟨after,fits,_⟩ := reach 1 (by decide) pos
    have dec : 0 ≤ (1 : Int) ∧ (↑(1-d) : Int) < 1 :=
      down _ (holds_append.mpr ⟨after,Cross.holds_one.mpr (preserve _ after)⟩)
    obtain ⟨_,_,left,right⟩ := reach v pos (Nat.le_refl _)
    have done := post _ (loop_cut (Nat.zero_le v) (by decide) false rfl)
    have p : (zeros q.n).length = q.sizeP := done.1
    have t : (zeros q.m).length = q.sizeQ := done.2
    rw [zeros,List.length_replicate] at p t
    exact ⟨p.symm,t.symm,fits (by omega),Int.ofNat_le.mp entry,by omega,by omega,by omega⟩
  case recur l d =>
    obtain ⟨pos,small,_⟩ := lim
    simp only [ArrayCall.valid_append,posts_iff,valid_cons,valid_nil,and_true] at valid
    obtain ⟨⟨⟨over,rows⟩,_,down⟩,post⟩ := valid
    have one : Holds (sample q 5 1 0 true) (recTest q l) :=
      rec_iff.mpr ⟨⟨⟨sample_input (by decide) (by decide),Int.ofNat_le.mpr pos⟩,rfl⟩,rfl⟩
    have sub : Word 64 (1 - ↑d) := (word_iff _ _ _).mp (over _ one)
    have step : d ≤ 1 := by unfold Word at sub; omega
    have reach (a : Nat) (gt : 0 < a) (le : a ≤ l) := Shape.reach bound rows
      (k := a-d) (xs := recCells q a (a-d)) (by omega) rfl
      (rec_facts gt le small (by omega)) rfl ⟨rfl,rfl⟩
    obtain ⟨after,fits,_⟩ := reach 1 (by decide) pos
    have dec : 0 ≤ (1 : Int) ∧ (↑(1-d) : Int) < 1 := down _ after
    obtain ⟨_,_,left,right⟩ := reach l pos (Nat.le_refl _)
    have off : 1 < (q.code.gen 5 recur).next.base+4 := by omega
    obtain ⟨p,t⟩ := exit_sizes (i := 0) off post (holds_append.mpr
      ⟨holds_append.mpr ⟨inputs_iff.mpr (sample_input off (by decide)),
        Cross.holds_one.mpr (Int.natCast_nonneg l)⟩,Cross.holds_one.mpr rfl⟩)
    exact ⟨p,t,fits (by omega),by omega,by omega,by omega⟩

theorem Shape.iff_safe (bound : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨Shape.necessary bound,Shape.sufficient⟩

end Makoto.S1.Multi

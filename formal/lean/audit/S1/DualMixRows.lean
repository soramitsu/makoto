import DualMixGoals
import DualSliceValid

/-! Reuse the two-endpoint arithmetic by selecting the original input
and result slots. The additional roots and boxed-byte argument remain
present at every arithmetic step. -/
namespace Makoto.S1.DualMix
open Projection
open Cross (asNum_iff bounds_iff array_ok add)
open SignedSlice (bounds Bounds signed_iff bind_iff cast_iff eval_literal)

set_option maxHeartbeats 1600000
variable {ρ : Env} {q : Shape} {r u : Nat}

def select (ρ : Env) : Env :=
  { ρ with ints := fun i => ρ.ints (if i = 1 then 3 else i+3) }

def Extra (q : Shape) (ρ : Env) :=
  Projection.Array q.n (ρ.lists 1) ∧ Projection.Array q.n (ρ.lists 2) ∧ Word 8 (ρ.ints 4)

theorem entry_iff : Holds ρ q.entry ↔ Holds (select ρ) q.domain.entry ∧ Extra q ρ := by
  rw [DualSlice.entry_iff]
  simp only [Shape.entry,holds_append,bounds,holds_cons,holds_nil,array_ok,signed_iff,word_iff,
    E.eval,eval_literal,Extra,DualSlice.args,DualSlice.Shape.Input,Shape.domain,select,Bounds.Has,
    Nat.reduceAdd,if_true,and_true]
  grind

theorem scaled_iff : Holds ρ q.scaled ↔ Holds (select ρ) q.domain.scaled ∧ Extra q ρ := by
  rw [Shape.scaled,holds_append,entry_iff,bind_iff,DualSlice.scaled_iff]
  exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm

theorem low_iff : Holds ρ q.low ↔ Holds (select ρ) q.domain.low ∧ Extra q ρ := by
  rw [Shape.low,holds_append,scaled_iff,bind_iff,DualSlice.low_iff]
  exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm

theorem extended_iff : Holds ρ q.extended ↔ Holds (select ρ) q.domain.extended ∧ Extra q ρ := by
  rw [Shape.extended,holds_append,low_iff,bind_iff,DualSlice.extended_iff]
  exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm

theorem high_iff : Holds ρ q.high ↔ Holds (select ρ) q.domain.high ∧ Extra q ρ := by
  rw [Shape.high,holds_append,extended_iff,bind_iff,DualSlice.high_iff]
  exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm

theorem first_iff : Holds ρ q.first ↔ Holds (select ρ) q.domain.first ∧ Extra q ρ := by
  rw [Shape.first,holds_append,high_iff,cast_iff,DualSlice.first_iff]
  exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm

theorem both_iff : Holds ρ q.both ↔ Holds (select ρ) q.domain.both ∧ Extra q ρ := by
  rw [Shape.both,holds_append,first_iff,cast_iff,DualSlice.both_iff]
  exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm

theorem arithmetic_iff : Valid q.arithmetic ↔
    (∀ e, Holds e q.entry → SignedScale.Word (e.ints 5 * e.ints 6)) ∧
    (∀ e, Holds e q.scaled → SignedScale.Word (e.ints 3 + e.ints 10)) ∧
    (∀ e, Holds e q.low → SignedScale.Word (e.ints 8 * e.ints 9)) ∧
    (∀ e, Holds e q.extended → SignedScale.Word (e.ints 7 + e.ints 12)) ∧
    (∀ e, Holds e q.high → Word 64 (e.ints 11)) ∧
    (∀ e, Holds e q.first → Word 64 (e.ints 13)) := by
  simp only [Shape.arithmetic,valid_cons,valid_nil,and_true,Row.valid,row,signed_iff,word_iff,
    lowerMul,lower,upperMul,upper,E.eval]

theorem arithmetic_ok (b : q.Bounded) (s : q.Safe) : Valid q.arithmetic := by
  have c := DualSlice.conditions.mp (DualSlice.Shape.sufficient b s)
  exact arithmetic_iff.mpr ⟨fun e h => c.mul _ (entry_iff.mp h).1,
    fun e h => c.low _ (scaled_iff.mp h).1,fun e h => c.mul' _ (low_iff.mp h).1,
    fun e h => c.high _ (extended_iff.mp h).1,fun e h => c.first _ (high_iff.mp h).1,
    fun e h => c.second _ (first_iff.mp h).1⟩

theorem arg_iff :
    Holds ρ (argFacts r u) ↔
      ((ρ.ints u = ρ.ints 14 ∧ Word 64 (ρ.ints u)) ∧
       (ρ.ints (u+1) = ρ.ints 15 ∧ Word 64 (ρ.ints (u+1)))) ∧
      (ρ.ints (u+2) = ρ.ints u ∧ Word 64 (ρ.ints (u+2))) ∧
      (ρ.ints (u+3) = ρ.ints (u+1) ∧ Word 64 (ρ.ints (u+3))) ∧
      ρ.ints (u+2) ≤ ρ.ints (u+3) ∧ ρ.ints (u+3) ≤ (ρ.lists r).length := by
  simp only [argFacts,holds_append,asNum_iff,bounds_iff,add,E.eval,Int.natCast_zero,Int.add_zero]

end Makoto.S1.DualMix

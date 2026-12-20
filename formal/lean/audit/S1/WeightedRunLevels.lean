import WeightedRunArithmetic
import WeightedRunBranch
import WeightedRunSchedule

/-! Before entering the next countdown the preceding sum and current
counter occupy the two slots used by Grid. Every inner loop starts
again from its original parameter, regardless of the outer index. -/
namespace Makoto.S1.Weighted
open Forest (Roots)
open Grid (Counters Ready Complete)

def budget (i j : Nat) : List Layer → Nat
  | [] => 0
  | l::ls => max (l.seed i j) (budget i j ls)

theorem budget_le (i j : Nat) (ls : List Layer) : budget i j ls ≤ max i j := by
  induction ls with
  | nil => simp [budget]
  | cons l ls ih =>
    rw [budget,Layer.seed]
    split <;> omega

variable {q : Shape} {s : Frame} {a : Roots} {x : Int} {oracle : Heap.Oracle}
  {last sum i j r d cursor : Nat} {ls : List Layer}

theorem Shape.levels_ok (bounded : q.Bounded) (safe : q.Accept sum last ls)
    (caps : ∀ l ∈ ls, l.Bounded) (depth : d + ls.length = q.layers.length) (ready : Ready q.sizes s a x q.gap)
    (outer : s q.sizes.length = some (.num .usize i))
    (inner : s (q.sizes.length+2) = some (.num .usize j))
    (init : s (q.sizes.length+7*d+3) = some (.num .usize sum))
    (count : 0 < d → s (q.sizes.length+7*d) = some (.num .usize last))
    (small : Ty.u8.Fits x) (pre : i ≤ q.l) (pre' : j ≤ q.m) :
    Complete q.sizes oracle x (q.sizes.length+7*d+4) (budget i j ls)
      (fun fuel => levels q.sizes.length (q.action oracle) fuel ls d)
      (q.traverse oracle x i j ls sum last cursor a) s cursor a q.gap := by
  let r := q.sizes.length
  induction ls generalizing cursor d sum last s a with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at depth
    subst d
    have pos := List.length_pos_iff.mpr bounded.2.2.2.1
    have idx : Counters s (r+7*q.layers.length-3) last sum := by
      constructor
      · rw [show r+7*q.layers.length-3+3 = r+7*q.layers.length by omega]
        exact count pos
      rw [show r+7*q.layers.length-3+6 = r+7*q.layers.length+3 by omega]
      exact init
    rw [Accept] at safe
    exact branch_ok bounded safe ready idx small
  | cons l ls ih =>
    rw [List.length_cons] at depth
    rw [Accept] at safe
    let pos := r+7*d
    let body := fun fuel => accumulate l r d (levels r (q.action oracle) fuel ls (d+1))
    let visit := fun k => q.traverse oracle x i j ls (l.next sum k) k
    have source : s (if l.second then r+2 else r) = some (.num .usize (l.seed i j)) := by
      unfold Layer.seed
      split <;> assumption
    have high : pos+4+3 ≤ r+q.gap := by unfold gap; omega
    have low : l.seed i j < 2^64 := by
      have hi := Nat.lt_of_le_of_lt pre bounded.2.1
      have hj := Nat.lt_of_le_of_lt pre' bounded.2.2.1
      unfold Layer.seed
      split <;> assumption
    rw [budget,traverse]
    refine Grid.start_ok (body := body) (dst := pos+4) (visit := visit)
      (1+9*d) cursor ready source (by omega) high low ?_
    intro n lt t c b current frame value
    have room := Nat.le_trans (l.seed_le pre pre') safe.1
    obtain ⟨fits,tail⟩ := safe.2 n (Nat.lt_of_lt_of_le lt room)
    have held := (frame.off (pos+3) (by omega) (by omega)).trans init
    obtain ⟨u,advance,stored,change,next,fresh⟩ := accumulate_ok (r := r) (d := d)
      current.base (Nat.le_refl _) held value (caps l List.mem_cons_self).2.1 fits
    have high' : pos+11 ≤ r+q.gap := by unfold gap; omega
    have updated := current.transfer stored change (by omega) (by intros; omega)
    have keep (h : Nat) (lo : r ≤ h) (hi : h < pos+4) : u h = s h :=
      (change.off _ lo (by omega)).trans (frame.off _ lo (by omega))
    rw [show r+7*d+10 = r+7*(d+1)+3 by omega] at fresh
    rw [show r+7*d+7 = r+7*(d+1) by omega] at next
    obtain ⟨out,run,arr,final⟩ := ih (d := d+1) (cursor := c) tail
      (fun v mem => caps v (List.mem_cons_of_mem _ mem)) (by omega) updated
      ((keep r (by omega) (by omega)).trans outer) ((keep (r+2) (by omega) (by omega)).trans inner)
      fresh (fun _ => next)
    refine ⟨out,?_,arr,(change.widen (by omega) (by omega)).trans
      (final.widen (by omega) (by omega))⟩
    intro fuel enough
    unfold body
    rw [advance]
    exact run fuel enough

end Makoto.S1.Weighted

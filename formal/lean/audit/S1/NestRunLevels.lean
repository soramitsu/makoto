import NestRunBranch

/-! At each depth the incoming sum is stored above the previous
counter. Adding the decremented value must fit usize even if the
next loop will execute zero times. -/
namespace Makoto.S1.Nest
open Forest (Roots Action Delta)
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

theorem accumulate_ok (body : Action) (cursor : Nat)
    (init : s (r+4*d+3) = some (.num .usize sum))
    (counter : s (r+4*d+4) = some (.num .usize last)) (fits : sum+last < 2^64) :
    accumulate r d body s cursor =
      body (setSlot s (r+4*d+7) (some (.num .usize (sum+last : Nat)))) cursor := by
  let loc : Site := ⟨6,6+6*d⟩
  let pos := r+4*d
  have add : execute loc s (.bind (pos+7) (.binary .add (.copy (pos+3)) (.copy (pos+4)))) =
      .ok (setSlot s (pos+7) (some (.num .usize (sum+last : Nat)))) := by
    unfold pos
    simp only [execute,eval,Forest.copied init,Forest.copied counter,need,Bind.bind,Except.bind]
    change (do
      let (x,t) ← (do
        let n ← checked loc .usize ((sum : Int) + last)
        pure (Value.scalar n,s))
      pure (setSlot t (r+4*d+7) (some x))) = _
    rw [← Int.natCast_add,checked,if_pos (Forest.fits fits)]
    rfl
  unfold loc pos at add
  simp only [accumulate,add,Except.toOption,Bind.bind,Option.bind]

theorem Shape.levels_ok (bounded : q.Bounded) (safe : q.Accept sum last ls)
    (depth : d + ls.length = q.layers.length) (ready : Ready q.sizes s a x q.gap)
    (outer : s q.sizes.length = some (.num .usize i))
    (inner : s (q.sizes.length+2) = some (.num .usize j))
    (init : s (q.sizes.length+4*d+3) = some (.num .usize sum))
    (count : 0 < d → s (q.sizes.length+4*d) = some (.num .usize last))
    (small : Ty.u8.Fits x) (pre : i ≤ q.l) (pre' : j ≤ q.m) :
    Complete q.sizes oracle x (q.sizes.length+4*d+4) (budget i j ls)
      (fun fuel => levels q.sizes.length (q.action oracle) fuel ls d)
      (q.traverse oracle x i j ls sum last cursor a) s cursor a q.gap := by
  let r := q.sizes.length
  induction ls generalizing cursor d sum last s a with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at depth
    subst d
    have pos := List.length_pos_iff.mpr bounded.2.2.2.1
    have idx : Counters s (r+4*q.layers.length-3) last sum := by
      constructor
      · rw [show r+4*q.layers.length-3+3 = r+4*q.layers.length by omega]
        exact count pos
      rw [show r+4*q.layers.length-3+6 = r+4*q.layers.length+3 by omega]
      exact init
    rw [Accept] at safe
    exact branch_ok bounded safe ready idx small
  | cons l ls ih =>
    rw [List.length_cons] at depth
    rw [Accept] at safe
    let pos := r+4*d
    let body := fun fuel => accumulate r d (levels r (q.action oracle) fuel ls (d+1))
    let visit := fun k => q.traverse oracle x i j ls (sum+k) k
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
      (1+6*d) cursor ready source (by omega) high low ?_
    intro n lt t c b current frame value
    have room := Nat.le_trans (l.seed_le pre pre') safe.1
    obtain ⟨fits,tail⟩ := safe.2 n (Nat.lt_of_lt_of_le lt room)
    have held := (frame.off (pos+3) (by omega) (by omega)).trans init
    let u := setSlot t (pos+7) (some (.num .usize (sum+n : Nat)))
    have change : Delta r (pos+7) (pos+8) t u := Delta.slot t _ (by omega) (by omega)
    have high' : pos+8 ≤ r+q.gap := by unfold gap; omega
    have updated := current.transfer (current.base.slot _ (by omega)) change
      (by omega) (by intros; omega)
    have keep (h : Nat) (lo : r ≤ h) (hi : h < pos+4) : u h = s h :=
      (change.off _ lo (by omega)).trans (frame.off _ lo (by omega))
    have fresh : u (r+4*(d+1)+3) = some (.num .usize (sum+n : Nat)) := by
      rw [show r+4*(d+1)+3 = pos+7 by omega]
      exact if_pos rfl
    have next : u (r+4*(d+1)) = some (.num .usize n) := by
      rw [show r+4*(d+1) = pos+4 by omega]
      exact (change.off _ (by omega) (by omega)).trans value
    obtain ⟨out,run,stored,final⟩ := ih (d := d+1) (cursor := c) tail (by omega) updated
      ((keep r (by omega) (by omega)).trans outer) ((keep (r+2) (by omega) (by omega)).trans inner)
      fresh (fun _ => next)
    refine ⟨out,?_,stored,(change.widen (by omega) (by omega)).trans
      (final.widen (by omega) (by omega))⟩
    intro fuel enough
    unfold body
    rw [accumulate_ok (r := r) (d := d) _ _ held value fits]
    exact run fuel enough

end Makoto.S1.Nest

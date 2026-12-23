import MultiFrameGoals
import BlendCells
import GridCuts

/-! Recover the induction hypotheses, the two current arrays and both
decremented counters. Re-entering the inner loop forgets the arrays,
except for the length and element facts and the two snapshot equations. -/
namespace Makoto.S1.MultiFrame
open Projection
open Cross (Facts less rank)

variable {ρ : Env} {q : Shape} {r n cap : Nat} {b : Bool} {hs : Facts}

theorem entry_iff : Holds ρ q.entry ↔
    Forest.Arrays ρ q.sizes 0 ∧ Word 64 (ρ.ints 3) ∧ Word 8 (ρ.ints 4) ∧
      Word 64 (ρ.ints 5) ∧ ρ.ints 3 ≤ ↑q.l ∧ ρ.ints 5 ≤ ↑q.m := by
  simp only [Shape.entry,holds_append,Forest.arrays_iff,holds_cons,holds_nil,and_true,
    word_iff,Cross.less,E.eval]

theorem input_iff : Holds ρ q.input ↔ Holds ρ q.entry ∧
    (read 0 q.left).eval ρ 0 < ↑q.pre ∧ (read 2 q.right).eval ρ 0 < ↑q.pre' := by
  simp only [Shape.input,holds_append,holds_cons,holds_nil,and_true]
  rfl

theorem cut_iff : Holds ρ (q.cut hs r n cap) ↔ Holds ρ hs ∧
    Projection.Array q.n0 (ρ.lists r) ∧ Projection.Array q.n2 (ρ.lists (r+1)) ∧
    Word 64 (ρ.ints n) ∧ ρ.ints n ≤ ↑cap := by
  simp only [Shape.cut,holds_append,holds_cons,holds_nil,and_true,Cross.array_ok,word_iff,
    less,E.eval]

def Snap (q : Shape) (ρ : Env) (r s : Nat) :=
  (ρ.lists r).length = q.n0 ∧ (ρ.lists s).length = q.n2 ∧
  (inv r 0 q.left).eval ρ 0 ∧ (inv s 2 q.right).eval ρ 0

theorem head_iff : Holds ρ (q.head hs r n cap b) ↔
    Holds ρ (q.cut hs r n cap) ∧
    (inv r 0 q.left).eval ρ 0 ∧ (inv (r+1) 2 q.right).eval ρ 0 ∧
    Holds ρ (Grid.counter n cap b) := by
  simp only [Shape.head,holds_append,holds_cons,holds_nil,and_true,Grid.counter_iff]
  constructor
  · intro pre
    obtain ⟨_,_,_,word,le⟩ := cut_iff.mp pre.1
    exact ⟨pre.1,pre.2.1,pre.2.2.1,word,le,pre.2.2.2⟩
  exact fun pre => ⟨pre.1,pre.2.1,pre.2.2.1,pre.2.2.2.2.2⟩

theorem state (h : Holds ρ (q.head hs r n cap b)) :
    Holds ρ hs ∧ Snap q ρ r (r+1) ∧ Holds ρ (Grid.counter n cap b) := by
  obtain ⟨cut,left,right,counter⟩ := head_iff.mp h
  obtain ⟨pre,a,c,_⟩ := cut_iff.mp cut
  exact ⟨pre,⟨a.1,c.1,left,right⟩,counter⟩

theorem from_init (h : Holds ρ q.init) : Holds ρ q.entry :=
  (input_iff.mp (holds_append.mp h).1).1

theorem from_reset (h : Holds ρ q.reset) : Holds ρ q.entry ∧ Snap q ρ 7 8 ∧
    (less 12 q.u).eval ρ 0 ∧ (rank 9 12).eval ρ 0 ∧
    ∃ k : Nat, ρ.ints 12 = ↑k ∧ k < q.u := by
  obtain ⟨outer,down⟩ := holds_append.mp (holds_append.mp h).1
  obtain ⟨init,snap,ct⟩ := state outer
  exact ⟨from_init init,snap,Grid.decrease ct down⟩

theorem from_down (h : Holds ρ q.down) : Holds ρ q.entry ∧ Snap q ρ 14 15 ∧
    (less 19 q.v).eval ρ 0 ∧ (rank 16 19).eval ρ 0 ∧
    ∃ k m : Nat, ρ.ints 12 = ↑k ∧ k < q.u ∧ ρ.ints 19 = ↑m ∧ m < q.v := by
  obtain ⟨inner,down⟩ := holds_append.mp h
  obtain ⟨reset,snap,ct⟩ := state inner
  obtain ⟨entry,_,_,_,k,first,lt⟩ := from_reset reset
  obtain ⟨le,rank,m,last,lt'⟩ := Grid.decrease ct down
  exact ⟨entry,snap,le,rank,k,m,first,lt,last,lt'⟩

theorem down_lengths (h : Holds ρ q.down) : Forest.Lengths ρ q.sizes cursor.root := by
  obtain ⟨entry,snap,_⟩ := from_down h
  intro j hj
  change j < 3 at hj
  have m : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases m with rfl | rfl | rfl
  · exact snap.1
  · exact ((entry_iff.mp entry).1 1 (by change 1 < 3; decide)).1
  exact snap.2.1

theorem body_iff : Holds ρ q.body ↔
    (Holds ρ q.down ∧ ρ.ints 20 = ρ.ints 3 + ρ.ints 12 ∧ Word 64 (ρ.ints 20)) ∧
    ρ.ints 21 = ρ.ints 20 + ρ.ints 19 ∧ Word 64 (ρ.ints 21) := by
  simp only [Shape.body,Shape.add,holds_append,Cross.asNum_iff]
  rfl

theorem sum_bounds (h : Holds ρ q.body) : q.Live ∧
    0 ≤ ρ.ints 3 ∧ ρ.ints 3 ≤ ↑q.l ∧ ρ.ints 3 ≤ ρ.ints 21 ∧ ρ.ints 21 ≤ ρ.ints 3 + ↑q.span := by
  obtain ⟨⟨down,first,_⟩,second,_⟩ := body_iff.mp h
  obtain ⟨entry,_,_,_,k,m,ek,lk,em,lm⟩ := from_down down
  obtain ⟨_,⟨lo,_⟩,_,_,hi,_⟩ := entry_iff.mp entry
  unfold Shape.Live Shape.span
  omega

theorem checked_read {o len : Nat} (h : Holds ρ q.entry)
    (bound : q.l + o < len) (size : (ρ.lists r).length = len) : (wf r o).eval ρ 0 := by
  obtain ⟨_,⟨lo,_⟩,_,_,le,_⟩ := entry_iff.mp h
  change 0 ≤ ρ.ints 3 + ↑o ∧ ρ.ints 3 + ↑o < (ρ.lists r).length
  omega

theorem old_snap (h : Holds ρ q.entry) : Snap q ρ 0 2 :=
  ⟨((entry_iff.mp h).1 0 (by change 0 < 3; decide)).1,
   ((entry_iff.mp h).1 2 (by change 2 < 3; decide)).1,rfl,rfl⟩

end Makoto.S1.MultiFrame

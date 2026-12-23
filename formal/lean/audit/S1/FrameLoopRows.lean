import FrameLoopGoals
import BlendCells
import GridCuts

/-! The cut gives arbitrary arrays of the declared lengths and a
single equality to the old snapshot. The current array need not
otherwise agree with its old value. -/
namespace Makoto.S1.FrameLoop
open Projection
open Forest (Lengths size)

variable {ρ : Env} {q : Shape} {r : Nat} {b : Bool}

theorem entry_iff : Holds ρ q.entry ↔
    Forest.Arrays ρ q.sizes 0 ∧ Word 64 (ρ.ints 3) ∧ Word 8 (ρ.ints 4) ∧
      Word 64 (ρ.ints 5) ∧ ρ.ints 3 ≤ ↑q.l ∧ ρ.ints 5 ≤ ↑q.m := by
  simp only [Shape.entry,holds_append,Forest.arrays_iff,holds_cons,holds_nil,and_true,
    word_iff,Cross.less,E.eval]

theorem input_iff : Holds ρ q.input ↔
    Holds ρ q.entry ∧ (q.read q.root).eval ρ 0 < ↑q.pre := by
  rw [Shape.input,holds_append,Cross.holds_one]
  rfl

theorem cut_iff : Holds ρ q.cut ↔
    Holds ρ q.init ∧ Projection.Array q.n0 (ρ.lists 7) ∧ Projection.Array q.n2 (ρ.lists 8) ∧
      Word 64 (ρ.ints 9) ∧ ρ.ints 9 ≤ ↑q.cap := by
  simp only [Shape.cut,holds_append,holds_cons,holds_nil,and_true,Cross.array_ok,word_iff,
    Cross.less,E.eval]

theorem head_iff : Holds ρ (q.head b) ↔
    Holds ρ q.cut ∧ (q.inv (cursor.root q.root)).eval ρ 0 ∧ Holds ρ (Grid.counter 9 q.cap b) := by
  simp only [Shape.head,holds_append,holds_cons,holds_nil,and_true,Grid.counter_iff]
  have h (hc : Holds ρ q.cut) := cut_iff.mp hc
  constructor
  · intro pre
    exact ⟨pre.1,pre.2.1,(h pre.1).2.2.2.1,(h pre.1).2.2.2.2,pre.2.2⟩
  exact fun pre => ⟨pre.1,pre.2.1,pre.2.2.2.2⟩

theorem from_init (h : Holds ρ q.init) : Holds ρ q.entry :=
  (input_iff.mp (holds_append.mp h).1).1

theorem cut_lengths (h : Holds ρ q.cut) : Lengths ρ q.sizes cursor.root := by
  obtain ⟨inits,a,c,_⟩ := cut_iff.mp h
  intro j hj
  change j < 3 at hj
  have m : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases m with rfl | rfl | rfl
  · exact a.1
  · exact ((entry_iff.mp (from_init inits)).1 1 (by change 1 < 3; decide)).1
  exact c.1

theorem checked_read (h : Holds ρ q.entry)
    (bound : q.l+q.offset < size q.sizes q.root)
    (len : (ρ.lists r).length = size q.sizes q.root) : (q.wf r).eval ρ 0 := by
  obtain ⟨_,i,_,_,le,_⟩ := entry_iff.mp h
  have := i.1
  change 0 ≤ ρ.ints 3 + ↑q.offset ∧ ρ.ints 3 + ↑q.offset < (ρ.lists r).length
  omega

theorem old_read (h : Holds ρ q.entry) (safe : q.Safe) : (q.wf q.root).eval ρ 0 := by
  apply checked_read h safe.1
  simpa only [Nat.zero_add] using ((entry_iff.mp h).1 q.root q.root_lt).1

theorem active (h : Holds ρ q.body) : Holds ρ q.cut ∧
    (q.inv (cursor.root q.root)).eval ρ 0 ∧ 0 < q.cap ∧
    (Cross.less 12 q.cap).eval ρ 0 ∧ (Cross.rank 9 12).eval ρ 0 := by
  obtain ⟨head,down⟩ := holds_append.mp h
  obtain ⟨cut,inv,counter⟩ := head_iff.mp head
  obtain ⟨small,rank,k,_,lt⟩ := Grid.decrease counter down
  exact ⟨cut,inv,by omega,small,rank⟩

-- On the grant edge read disjointness follows from operand equalities
-- of that edge. The refusal edge simply restores the incoming version.
theorem frame_cell {s : Forest.Cursor} {g : Forest.Call} {n i j : Nat}
    (off : (r = g.a.root → j < g.a.lo ∨ g.a.hi ≤ j) ∧
      (r = g.c.root → j < g.c.lo ∨ g.c.hi ≤ j))
    (post : Holds ρ (s.after n i g)) :
    Makoto.Seq.get (ρ.lists ((s.step g).root r)) (ρ.ints i + j) =
      Makoto.Seq.get (ρ.lists (s.root r)) (ρ.ints i + j) := by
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

theorem preserved (h : Holds ρ q.back) (safe : q.Safe) : (q.inv q.result).eval ρ 0 := by
  obtain ⟨body,post⟩ := holds_append.mp h
  obtain ⟨_,inv,live,_⟩ := active body
  have off := (safe.2.2.1 live).2
  have both : (q.root = q.call.a.root → q.offset < q.call.a.lo ∨ q.call.a.hi ≤ q.offset) ∧
      (q.root = q.call.c.root → q.offset < q.call.c.lo ∨ q.call.c.hi ≤ q.offset) := by
    cases flag : q.box <;> simpa [Shape.root,Shape.call,Shape.Off,Shape.range,flag] using off
  exact (frame_cell both post).trans inv

end Makoto.S1.FrameLoop

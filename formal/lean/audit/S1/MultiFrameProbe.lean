import MultiFrameRows
import FrameLoopProbe

/-! Reach every pair of admissible cut counters, independently of the
entry count. Check the sum rows before using their word hypotheses. -/
namespace Makoto.S1.MultiFrame
open Projection
open Multi (Cell scalar bit envOf Fills)
open FrameLoop (fill uniform replicate_get)

variable {q : Shape} {x y : Int} {k m : Nat} {xs : List Cell}

def initial (q : Shape) (x y : Int) (k m : Nat) :=
  [fill q.n0 x,fill q.n1 0,fill q.n2 y,scalar q.l,scalar 0,scalar q.m,scalar q.m,
   fill q.n0 x,fill q.n2 y,scalar k,bit (decide (k > 0)),scalar (k-1),scalar (k-1),scalar q.m,
   fill q.n0 x,fill q.n2 y,scalar m,bit (decide (m > 0)),scalar (m-1),scalar (m-1),
   scalar (q.l + (k-1)),scalar (q.l + ((k-1)+(m-1)))]

def probe (q : Shape) (x y : Int) (k m : Nat) (xs : List Cell) :=
  Chain.pick (envOf (initial q x y k m ++ xs)) 22

theorem zero : Word 8 0 := by unfold Word; decide

theorem probe_entry (bound : q.Bounded) (ok : Word 8 x) (ok' : Word 8 y) :
    Holds (probe q x y k m xs) q.entry := by
  apply entry_iff.mpr
  refine ⟨?_,Multi.fit bound.2.1,zero,Multi.fit bound.2.2.1,Int.le_refl _,Int.le_refl _⟩
  intro j hj
  change j < 3 at hj
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact uniform q.n0 ok
  · exact uniform q.n1 zero
  exact uniform q.n2 ok'

theorem old_left (room : q.l + q.left < q.n0) :
    (read 0 q.left).eval (probe q x y k m xs) 0 = x :=
  replicate_get (x := x) (n := q.n0) ((q.l : Int) + q.left) (by omega)

theorem old_right (room : q.l + q.right < q.n2) :
    (read 2 q.right).eval (probe q x y k m xs) 0 = y :=
  replicate_get (x := y) (n := q.n2) ((q.l : Int) + q.right) (by omega)

theorem probe_init (bound : q.Bounded) (room : q.Room) (ok : Word 8 x) (ok' : Word 8 y)
    (lt : x < q.pre) (lt' : y < q.pre') : Holds (probe q x y k m xs) q.init := by
  rw [Shape.init,holds_append,input_iff,Cross.asNum_iff,old_left room.1,old_right room.2]
  exact ⟨⟨probe_entry bound ok ok',lt,lt'⟩,rfl,Multi.fit bound.2.2.1⟩

theorem probe_outer (bound : q.Bounded) (room : q.Room) (ok : Word 8 x) (ok' : Word 8 y)
    (lt : x < q.pre) (lt' : y < q.pre') (small : k ≤ q.u) :
    Holds (probe q x y k m xs) (q.outer (decide (k > 0))) := by
  have word := Multi.fit (Nat.lt_of_le_of_lt small bound.2.2.2.1)
  have le := Int.ofNat_le.mpr small
  rw [Shape.outer,head_iff,cut_iff,Grid.counter_iff]
  refine ⟨⟨probe_init bound room ok ok' lt lt',uniform q.n0 ok,uniform q.n2 ok',
    word,le⟩,rfl,rfl,word,le,?_,rfl⟩
  change decide (k > 0) = decide ((↑k : Int) > 0)
  simp

theorem probe_reset (bound : q.Bounded) (room : q.Room) (pos : 0 < k) (le : k ≤ q.u) :
    Holds (probe q 0 0 k m xs) q.reset := by
  have outer := probe_outer (k := k) (m := m) (xs := xs) bound room zero zero
    (Int.ofNat_lt.mpr bound.2.2.2.2.2.2.1) (Int.ofNat_lt.mpr bound.2.2.2.2.2.2.2.2.1) le
  rw [decide_eq_true pos] at outer
  have small := bound.2.2.2.1
  have w := Multi.fit (show k-1 < 2^64 by omega)
  rw [Shape.reset,holds_append,holds_append,Grid.down_iff,Cross.asNum_iff]
  refine ⟨⟨outer,⟨?_,w⟩,rfl,w⟩,rfl,Multi.fit bound.2.2.1⟩
  change (↑(k-1 : Nat) : Int) = ↑k - 1
  omega

theorem probe_down (bound : q.Bounded) (room : q.Room)
    (pos : 0 < k) (le : k ≤ q.u) (pos' : 0 < m) (le' : m ≤ q.v) :
    Holds (probe q 0 0 k m xs) q.down := by
  have small := bound.2.2.2.2.1
  have word := Multi.fit (Nat.lt_of_le_of_lt le' small)
  have w := Multi.fit (show m-1 < 2^64 by omega)
  have lim := Int.ofNat_le.mpr le'
  rw [Shape.down,holds_append,Shape.inner,head_iff,cut_iff,Grid.counter_iff,Grid.down_iff]
  refine ⟨⟨⟨probe_reset bound room pos le,uniform q.n0 zero,uniform q.n2 zero,
    word,lim⟩,rfl,rfl,word,lim,?_,?_⟩,⟨?_,w⟩,rfl,w⟩
  · change decide (m > 0) = decide ((↑m : Int) > 0)
    simp
  · exact decide_eq_true pos'
  change (↑(m-1 : Nat) : Int) = ↑m - 1
  omega

theorem probe_body (bound : q.Bounded) (room : q.Room) (good : Valid q.sums)
    (pos : 0 < k) (le : k ≤ q.u) (pos' : 0 < m) (le' : m ≤ q.v) :
    Holds (probe q 0 0 k m xs) q.body := by
  let τ := probe q 0 0 k m xs
  have down : Holds τ q.down := probe_down bound room pos le pos' le'
  simp only [Shape.sums,valid_cons,valid_nil,and_true] at good
  have eq : τ.ints 20 = offset.eval τ 0 := Int.natCast_add _ _
  have eq' : τ.ints 21 = idx.eval τ 0 := by
    change (↑(q.l + ((k-1)+(m-1)) : Nat) : Int) = ↑(q.l + (k-1) : Nat) + ↑(m-1 : Nat)
    omega
  have add : Holds τ q.add := holds_append.mpr ⟨down,Cross.asNum_iff.mpr
    ⟨eq,eq.symm ▸ (word_iff _ _ offset).mp (good.1 τ down)⟩⟩
  exact holds_append.mpr ⟨add,Cross.asNum_iff.mpr
    ⟨eq',eq'.symm ▸ (word_iff _ _ idx).mp (good.2 τ add)⟩⟩

def args (q : Shape) (k m : Nat) (tail : List Cell) :=
  probe q 0 0 k m (q.call.probe (q.l + ((k-1)+(m-1))) ++ tail)

theorem args_lay (q : Shape) (k m : Nat) (tail : List Cell) :
    Fills (args q k m tail) 22 (q.call.probe (q.l + ((k-1)+(m-1)))) := by
  have slots := Multi.full (initial q 0 0 k m ++ (q.call.probe (q.l + ((k-1)+(m-1))) ++ tail))
  exact (Multi.fills_append.mp (Multi.fills_append.mp slots).2).1

theorem probe_fits (bound : q.Bounded) (room : q.Room) (live : q.Live) (sums : Valid q.sums)
    (good : Valid (cursor.rows 3 21 q.call bodyVars q.body)) :
    q.call.Fits q.sizes (q.l + q.span) := by
  let τ := args q q.u q.v []
  have body : Holds τ q.body := probe_body bound room sums live.1 (Nat.le_refl _) live.2 (Nat.le_refl _)
  exact Forest.rows_necessary (ρ := τ) (ns := q.sizes) bound.2.2.2.2.2.1 good body rfl rfl
    (down_lengths (body_iff.mp body).1.1) (args_lay q q.u q.v [])

end Makoto.S1.MultiFrame

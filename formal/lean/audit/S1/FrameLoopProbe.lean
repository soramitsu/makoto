import FrameLoopRows
import ForestProbe

/-! Realize the maximal stable index and initial count. The cut
counter can instead be zero or one, independently of that input.
Even a caller with a zero initial count has to justify induction
at one if the declared invariant permits it. -/
namespace Makoto.S1.FrameLoop
open Projection
open Multi (Cell scalar bit envOf Fills)
open Forest (size)

variable {q : Shape} {x : Int} {k n : Nat} {xs : List Cell}

def fill (n : Nat) (x : Int) : Cell := {bytes := List.replicate n x}

def initial (q : Shape) (x : Int) (k : Nat) :=
  [fill q.n0 x,fill q.n1 x,fill q.n2 x,scalar q.l,scalar 0,scalar q.m,scalar q.m,
   fill q.n0 x,fill q.n2 x,scalar k,bit (decide (k > 0)),scalar (k-1),scalar (k-1)]

def probe (q : Shape) (x : Int) (k : Nat) (xs : List Cell) :=
  Chain.pick (envOf (initial q x k ++ xs)) 13

theorem replicate_get (j : Int) (inside : 0 ≤ j ∧ j < n) :
    Makoto.Seq.get (List.replicate n x) j = x := by
  simp [Makoto.Seq.get,inside.1,List.getD_eq_getElem?_getD,
    show j.toNat < n by omega]

theorem uniform (n : Nat) (ok : Word 8 x) :
    Projection.Array n (List.replicate n x) := by
  refine ⟨List.length_replicate,?_⟩
  intro j pos lt
  rw [List.length_replicate] at lt
  rw [replicate_get j ⟨pos,lt⟩]
  exact ok

theorem probe_entry (bound : q.Bounded) (ok : Word 8 x) :
    Holds (probe q x k xs) q.entry := by
  apply entry_iff.mpr
  refine ⟨?_,Multi.fit bound.2.1,by change Word 8 0; unfold Word; decide,Multi.fit bound.2.2.1,
    Int.le_refl _,Int.le_refl _⟩
  intro j hj
  change j < 3 at hj
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact uniform q.n0 ok
  · exact uniform q.n1 ok
  exact uniform q.n2 ok

theorem old_bytes :
    (probe q x k xs).lists q.root = List.replicate (size q.sizes q.root) x := by
  unfold Shape.root
  split <;> rfl

theorem load_old (room : q.l + q.offset < size q.sizes q.root) :
    (q.read q.root).eval (probe q x k xs) 0 = x := by
  change Makoto.Seq.get ((probe q x k xs).lists q.root) (↑q.l + ↑q.offset) = x
  rw [old_bytes]
  exact replicate_get _ (by omega)

theorem probe_init (bound : q.Bounded) (room : q.l + q.offset < size q.sizes q.root)
    (ok : Word 8 x) (lt : x < q.pre) : Holds (probe q x k xs) q.init := by
  rw [Shape.init,holds_append,input_iff,Cross.asNum_iff,load_old room]
  exact ⟨⟨probe_entry bound ok,lt⟩,rfl,Multi.fit bound.2.2.1⟩

theorem probe_head (bound : q.Bounded) (room : q.l + q.offset < size q.sizes q.root)
    (ok : Word 8 x) (lt : x < q.pre) (small : k ≤ q.cap) :
    Holds (probe q x k xs) (q.head (decide (k > 0))) := by
  have word := Multi.fit (Nat.lt_of_le_of_lt small bound.2.2.2.1)
  have le := Int.ofNat_le.mpr small
  rw [head_iff,cut_iff,Grid.counter_iff]
  refine ⟨⟨probe_init bound room ok lt,uniform q.n0 ok,uniform q.n2 ok,word,le⟩,?_,
    word,le,?_,rfl⟩
  · change (q.read (cursor.root q.root)).eval (probe q x k xs) 0 =
      (q.read q.root).eval (probe q x k xs) 0
    unfold Shape.root
    split <;> rfl
  change decide (k > 0) = decide ((↑k : Int) > 0)
  simp

theorem probe_body (bound : q.Bounded) (room : q.l + q.offset < size q.sizes q.root)
    (cap : 0 < q.cap) : Holds (probe q 0 1 xs) q.body := by
  have z : Word 64 (↑(0 : Nat)) := by unfold Word; decide
  rw [Shape.body,holds_append,Grid.down_iff]
  exact ⟨probe_head (k := 1) bound room (by unfold Word; decide) (Int.ofNat_lt.mpr bound.2.2.2.2.2.1) cap,
    ⟨rfl,z⟩,rfl,z⟩

def args (q : Shape) (tail : List Cell) := probe q 0 1 (q.call.probe q.l ++ tail)

theorem args_lay (q : Shape) (tail : List Cell) : Fills (args q tail) 13 (q.call.probe q.l) := by
  have slots := Multi.full (initial q 0 1 ++ (q.call.probe q.l ++ tail))
  exact (Multi.fills_append.mp (Multi.fills_append.mp slots).2).1

theorem probe_fits (bound : q.Bounded) (room : q.l + q.offset < size q.sizes q.root)
    (cap : 0 < q.cap) (good : Valid (cursor.rows 3 3 q.call bodyVars q.body)) :
    q.call.Fits q.sizes q.l := by
  let τ := args q []
  have body : Holds τ q.body := probe_body bound room cap
  exact Forest.rows_necessary (ρ := τ) (ns := q.sizes) bound.2.2.2.2.1 good body rfl rfl
    (cut_lengths (active body).1) (args_lay q [])

end Makoto.S1.FrameLoop

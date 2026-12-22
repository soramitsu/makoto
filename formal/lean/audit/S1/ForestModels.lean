import ForestReach
import ForestOuter
import MultiModels

/-! Every permitted index is realizable, including values allowed at
the loop cut but excluded by the entry contract. -/
namespace Makoto.S1.Forest
open Projection
open Multi (Cell Fills fills_append fills_cons scalar bit zeros envOf full fit array_zero)
open Chain (pick)

variable {ns : List Nat} {s : Cursor} {i k u l v : Nat} {ρ : Env} {xs : List Cell}
  {hs : Cross.Facts}

def rootsOf (ns : List Nat) := blanks ns (List.range ns.length)

theorem roots_length : (rootsOf ns).length = ns.length := by simp [rootsOf,blanks]

theorem roots_at (h : Fills ρ u (rootsOf ns)) : Zero ρ ns (fun i => u+i) := by
  intro j lt
  exact (h j {bytes := zeros (size ns j)}
    (by simp [rootsOf,blanks,lt])).2.2

theorem Zero.arrays (h : Zero ρ ns (fun i => u+i)) :
    Arrays (pick ρ k) ns u := by
  intro j lt
  change Projection.Array _ (ρ.lists (u+j))
  rw [h j lt]
  exact array_zero _

theorem roots_zero (h : Fills ρ 0 (rootsOf ns)) : Zero ρ ns id := by
  simpa only [Nat.zero_add,id] using roots_at h

theorem model (width : xs.length = s.base)
    (real : ∀ τ, Fills τ 0 xs → τ.ints i = ↑k ∧ τ.ints (ns.length+1) = 0 ∧
      Zero τ ns s.root ∧ ∀ u, Holds (pick τ u) hs) : Reach ns i k s hs := by
  intro ys
  let τ := envOf (xs ++ ys)
  obtain ⟨a,b⟩ := fills_append.mp (full (xs ++ ys))
  rw [Nat.zero_add,width] at b
  obtain ⟨idx,x,zero,h⟩ := real τ a
  exact ⟨τ,b,idx,x,zero,fun j _ => h j⟩

theorem input_ok (h : Fills ρ 0 (rootsOf ns))
    (idx : ρ.ints ns.length = ↑k) (x : ρ.ints (ns.length+1) = 0)
    (small : k < 2^64) (le : k ≤ l) : Entry (pick ρ u) ns l := by
  refine ⟨(roots_at h).arrays,?_,?_,?_⟩
  · change Word 64 (ρ.ints ns.length)
    rw [idx]; exact fit small
  · change Word 8 (ρ.ints (ns.length+1))
    rw [x]; unfold Word; decide
  · change ρ.ints ns.length ≤ ↑l
    rw [idx]; exact Int.ofNat_le.mpr le

theorem straight_reach (le : k ≤ l) (lim : l < 2^64) :
    Reach ns ns.length k (start ns.length) (entry ns l) := by
  apply model (xs := rootsOf ns ++ [scalar k,scalar 0])
    (by simp [start,roots_length])
  intro τ h
  rw [fills_append,roots_length,Nat.zero_add,fills_cons,fills_cons] at h
  obtain ⟨r,a,b,_⟩ := h
  exact ⟨a.1,b.1,roots_zero r,fun _ =>
    entry_iff.mpr (input_ok r a.1 b.1 (Nat.lt_of_le_of_lt le lim) le)⟩

def before (ns : List Nat) (k : Nat) := rootsOf ns ++ [scalar k,scalar 0,scalar k]

theorem before_length : (before ns k).length = ns.length+3 := by simp [before,roots_length]

theorem before_facts (h : Fills ρ 0 (before ns k)) (le : k ≤ l) (lim : l < 2^64) :
    ρ.ints (ns.length+1) = 0 ∧ ρ.ints (ns.length+2) = ↑k ∧ ∀ u, Init (pick ρ u) ns l := by
  simp only [before,fills_append,roots_length,Nat.zero_add,fills_cons] at h
  obtain ⟨r,a,b,c,_⟩ := h
  have lt := Nat.lt_of_le_of_lt le lim
  have x : ρ.ints (ns.length+2) = ↑k := c.1
  exact ⟨b.1,x,fun _ => ⟨input_ok r a.1 b.1 lt le,x.trans a.1.symm,
    show Word 64 (ρ.ints (ns.length+2)) from x.symm ▸ fit lt⟩⟩

theorem loop_reach {js : List Nat} (lt : k < v) (lim : v < 2^64) (small : l < 2^64) :
    Reach ns (countSlot ns.length js+3) k (loop ns.length js) (body ns l v js) := by
  apply model (xs := before ns 0 ++ blanks ns js ++
    [scalar (k+1),bit true,scalar k,scalar k])
    (by simp [loop,countSlot,before_length,blanks,Nat.add_assoc])
  intro τ h
  simp only [fills_append,before_length,List.length_append,show (blanks ns js).length = js.length by simp [blanks],Nat.zero_add,
    fills_cons] at h
  obtain ⟨⟨a,b⟩,c,f,d,e,_⟩ := h
  obtain ⟨x,_,init⟩ := before_facts a (Nat.zero_le l) small
  have roots : Zero τ ns (loop ns.length js).root := by
    have inputs := roots_zero (fills_append.mp a).1
    intro j hj
    simp only [loop]
    split
    · exact blanks_at b (by assumption)
    · exact inputs j hj
  refine ⟨e.1,x,roots,fun u => loop_iff.mpr ?_⟩
  have val : τ.ints (countSlot ns.length js) = ↑(k+1) := c.1
  have cutOk : Cut (pick τ u) ns l v js := by
    refine ⟨init u,?_,?_,?_,?_,f.2.1⟩
    · intro j mem
      change Projection.Array (size ns j) (τ.lists (ns.length+3+js.idxOf j))
      rw [blanks_at b mem]
      exact array_zero _
    · change Word 64 (τ.ints (countSlot ns.length js))
      rw [val]; exact fit (by omega)
    · change τ.ints (countSlot ns.length js) ≤ ↑v
      rw [val]; omega
    · change τ.flags (countSlot ns.length js+1) = decide (τ.ints (countSlot ns.length js) > 0)
      rw [show τ.flags (countSlot ns.length js+1) = true from f.2.1,val]
      exact (decide_eq_true (by omega)).symm
  have y : τ.ints (countSlot ns.length js+2) = ↑k := d.1
  have z : τ.ints (countSlot ns.length js+3) = ↑k := e.1
  have typed := fit (k := k) (by omega)
  refine ⟨⟨cutOk,?_,show Word 64 (τ.ints _) from y.symm ▸ typed⟩,
    z.trans y.symm,show Word 64 (τ.ints _) from z.symm ▸ typed⟩
  change τ.ints (countSlot ns.length js+2) = τ.ints (countSlot ns.length js) - 1
  omega

theorem rec_reach (lt : k < l) (lim : l < 2^64) :
    Reach ns (ns.length+3) k (recur ns.length) (callBody ns l) := by
  apply model (xs := rootsOf ns ++ [scalar (k+1),scalar 0,bit true,scalar k])
    (by simp [recur,roots_length])
  intro τ h
  simp only [fills_append,roots_length,Nat.zero_add,fills_cons] at h
  obtain ⟨r,a,x,f,d,_⟩ := h
  refine ⟨d.1,x.1,roots_zero r,fun _ => recur_iff.mpr ?_⟩
  have arg : τ.ints ns.length = ↑(k+1) := a.1
  have idx : τ.ints (ns.length+3) = ↑k := d.1
  refine ⟨⟨input_ok r arg x.1 (by omega) (by omega),?_,f.2.1⟩,?_,?_⟩
  · change τ.flags (ns.length+2) = decide (τ.ints ns.length > 0)
    rw [show τ.flags (ns.length+2) = true from f.2.1,arg]
    exact (decide_eq_true (by omega)).symm
  · change τ.ints (ns.length+3) = τ.ints ns.length - 1
    omega
  · change Word 64 (τ.ints (ns.length+3))
    rw [idx]; exact fit (by omega)

end Makoto.S1.Forest

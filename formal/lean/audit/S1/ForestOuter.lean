import ForestChecks

/-! Read the array interval at entry and at an arbitrary loop cut,
together with the arithmetic performed before each body. -/
namespace Makoto.S1.Forest
open Projection
open Cross (test less dec)

variable {ρ : Env} {ns js : List Nat} {l v d : Nat}

def Arrays (ρ : Env) (ns : List Nat) (d : Nat) :=
  ∀ j, j < ns.length → Projection.Array (size ns j) (ρ.lists (d+j))

def Entry (ρ : Env) (ns : List Nat) (l : Nat) :=
  Arrays ρ ns 0 ∧ Word 64 (ρ.ints ns.length) ∧ Word 8 (ρ.ints (ns.length+1)) ∧
    ρ.ints ns.length ≤ ↑l

def Init (ρ : Env) (ns : List Nat) (l : Nat) :=
  Entry ρ ns l ∧ ρ.ints (ns.length+2) = ρ.ints ns.length ∧ Word 64 (ρ.ints (ns.length+2))

def CutArrays (ρ : Env) (ns js : List Nat) :=
  ∀ j ∈ js, Projection.Array (size ns j) (ρ.lists (ns.length+3+js.idxOf j))

def Cut (ρ : Env) (ns : List Nat) (l v : Nat) (js : List Nat) :=
  let r := countSlot ns.length js
  Init ρ ns l ∧ CutArrays ρ ns js ∧ Word 64 (ρ.ints r) ∧ ρ.ints r ≤ ↑v ∧
    ρ.flags (r+1) = decide (ρ.ints r > 0) ∧ ρ.flags (r+1) = true

def LoopBody (ρ : Env) (ns : List Nat) (l v : Nat) (js : List Nat) :=
  let r := countSlot ns.length js
  (Cut ρ ns l v js ∧ ρ.ints (r+2) = ρ.ints r - 1 ∧ Word 64 (ρ.ints (r+2))) ∧
    ρ.ints (r+3) = ρ.ints (r+2) ∧ Word 64 (ρ.ints (r+3))

def RecTest (ρ : Env) (ns : List Nat) (l : Nat) :=
  Entry ρ ns l ∧ ρ.flags (ns.length+2) = decide (ρ.ints ns.length > 0) ∧
    ρ.flags (ns.length+2) = true

theorem arrays_iff : Holds ρ (arrays ns d) ↔ Arrays ρ ns d := by
  unfold arrays
  constructor
  · intro h j hj
    exact Cross.array_ok.mp (h _ (List.mem_map_of_mem (List.mem_range.mpr hj)))
  · intro h a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact Cross.array_ok.mpr (h j (List.mem_range.mp hj))

theorem entry_iff : Holds ρ (entry ns l) ↔ Entry ρ ns l := by
  simp only [entry,Entry,holds_append,arrays_iff,holds_cons,holds_nil,and_true,word_iff,less,E.eval]

theorem init_iff : Holds ρ (setup ns l) ↔ Init ρ ns l := by
  simp only [setup,Init,holds_append,entry_iff,Cross.asNum_iff,E.eval]

theorem cut_arrays_iff : Holds ρ (cutArrays ns js) ↔ CutArrays ρ ns js := by
  unfold cutArrays
  constructor
  · intro h j hj
    exact Cross.array_ok.mp (h _ (List.mem_map_of_mem hj))
  · intro h a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact Cross.array_ok.mpr (h j hj)

theorem cut_iff : Holds ρ (cut ns l v js) ↔ Cut ρ ns l v js := by
  simp only [cut,Cut,holds_append,init_iff,cut_arrays_iff,holds_cons,holds_nil,and_true,word_iff,
    less,test,E.eval,and_assoc]
  rfl

theorem loop_iff : Holds ρ (body ns l v js) ↔ LoopBody ρ ns l v js := by
  simp only [body,LoopBody,holds_append,cut_iff,Cross.asNum_iff,dec,E.eval]
  rfl

theorem rec_iff : Holds ρ (recTest ns l) ↔ RecTest ρ ns l := by
  simp only [recTest,RecTest,holds_append,entry_iff,holds_cons,holds_nil,and_true,test,E.eval]
  rfl

theorem recur_iff : Holds ρ (callBody ns l) ↔
    RecTest ρ ns l ∧ ρ.ints (ns.length+3) = ρ.ints ns.length - 1 ∧ Word 64 (ρ.ints (ns.length+3)) := by
  simp only [callBody,holds_append,rec_iff,Cross.asNum_iff,dec,E.eval]
  rfl

theorem Entry.lengths (h : Entry ρ ns l) : Lengths ρ ns id := by
  intro j hj
  simpa only [id,Nat.zero_add] using (h.1 j hj).1

theorem Cut.lengths (h : Cut ρ ns l v js) : Lengths ρ ns (loop ns.length js).root := by
  intro j hj
  simp only [loop]
  split
  · rename_i mem
    exact (h.2.1 j mem).1
  exact h.1.1.lengths j hj

end Makoto.S1.Forest

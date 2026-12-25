import DataGoalReturn

/-! A computed check that calls form no cycle except direct recursion. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false

/-- The other functions that each function calls. One that may diverge has none. -/
def links (p : Program) : List (List Nat) := p.fns.zipIdx.map fun (f,i) =>
  match f.body with
  | some code => if f.mayDiverge then [] else (calleesIn code).filter fun j => j ≠ i
  | none => []

/-- One more than the highest level of a called function. -/
def lift (ls : List (List Nat)) (xs : List Nat) : List Nat :=
  ls.map fun js => js.foldl (fun m j => max m (xs.getD j 0 + 1)) 0

/-- The length of the longest chain of calls from each function, if there is no cycle. -/
def levels (p : Program) : List Nat := (List.range p.fns.length).foldl (fun xs _ => lift (links p) xs) []

/-- Each function calls only itself and functions of a lower level. -/
def layered (p : Program) : Bool :=
  let xs := levels p
  (links p).zipIdx.all fun (js,i) => js.all fun j => decide (xs.getD j 0 < xs.getD i 0)

theorem layeredSound {p : Program} (ok : layered p = true) : Layered p fun i => (levels p).getD i 0 := by
  intro i f code found body finite j inside
  by_cases same : j = i
  · exact .inl same
  · have here : ((calleesIn code).filter (fun j => j ≠ i),i) ∈ (links p).zipIdx := by
      rw [List.mk_mem_zipIdx_iff_getElem?,links,List.getElem?_map,List.getElem?_zipIdx,found]
      simp [body,finite]
    have := List.all_eq_true.mp (List.all_eq_true.mp ok _ here) j (List.mem_filter.mpr ⟨inside,by simpa using same⟩)
    exact .inr (of_decide_eq_true this)

#print axioms layeredSound
end Makoto.S1.Raw.Full.Goal

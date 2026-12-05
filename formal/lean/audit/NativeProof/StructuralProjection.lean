import audit.NativeProof.ScalarConstruction

namespace NativeProof.StructuralProjection

open ScalarNodes ScalarConstruction ScalarSource

def nodeMap (f : A → B) : Node A → Node B
  | .literal v => .literal v
  | .atom a => .atom (f a)
  | .neg i => .neg i
  | .binary k i j => .binary k i j

def choiceMap (f : A → B) : Choice A → Choice B
  | .keep i => .keep i
  | .node n => .node (nodeMap f n)

abbrev graphMap (f : A → B) (g : Graph A) : Graph B := g.map (nodeMap f)

theorem refs_map (f : A → B) (n : Node A) : refs (nodeMap f n) = refs n := by
  cases n <;> rfl

theorem get_map (f : A → B) (g : Graph A) (i : Nat) :
    ScalarConstruction.get (graphMap f g) i = nodeMap f (ScalarConstruction.get g i) := by
  simp only [graphMap, ScalarConstruction.get, List.getElem?_map]
  cases h : g[i]? <;> rfl

theorem negate_map (f : A → B) (read : Nat → Node A) (i : Nat) :
    negate (fun j => nodeMap f (read j)) i = choiceMap f (negate read i) := by
  cases h : read i <;> simp [negate, h, nodeMap, choiceMap]

theorem opposite_map (f : A → B) (n : Node A) (i : Nat) :
    opposite (nodeMap f n) i = opposite n i := by
  cases n <;> rfl

theorem known_map (f : A → B) (read : Nat → Node A) (i j : Nat) :
    known (fun a => nodeMap f (read a)) i j = known read i j := by
  cases hi : read i <;> cases hj : read j <;> simp [known, hi, hj, nodeMap]

theorem from_constant_map (f : A → B) (read : Nat → Node A) (k : Bin) (v : Bool) (i : Nat) :
    fromConstant (fun j => nodeMap f (read j)) k v i = choiceMap f (fromConstant read k v i) := by
  simp only [fromConstant]
  split
  · exact negate_map f read i
  · split <;> rfl

theorem simplified_map (f : A → B) (read : Nat → Node A) (k : Bin) (i j : Nat) :
    simplified (fun a => nodeMap f (read a)) k i j = choiceMap f (simplified read k i j) := by
  simp only [simplified, opposite_map, known_map]
  split
  · split <;> rfl
  · split
    · rfl
    · cases found : known read i j with
      | none => rfl
      | some p => exact from_constant_map f read k p.1 p.2

theorem choose_map (f : A → B) (g : Graph A) (n : Node A) :
    choose (graphMap f g) (nodeMap f n) = choiceMap f (choose g n) := by
  have lookup : ScalarConstruction.get (graphMap f g) = fun i => nodeMap f (ScalarConstruction.get g i) := funext (get_map f g)
  cases n with
  | literal | atom => rfl
  | neg i => simpa only [nodeMap, choose, lookup] using (negate_map f (ScalarConstruction.get g) i)
  | binary k i j => simpa only [nodeMap, choose, lookup] using (simplified_map f (ScalarConstruction.get g) k i j)

/-- An atom map may send different stored atoms to the same value. Structural
hits continue to resolve at the original index, and fresh insertions append
at the same index, even if the mapped graph now has equal nodes. -/
theorem map_store (f : A → B) {g out : Graph A} {c : Choice A} {i : Nat}
    (s : Store g c out i) :
    Store (graphMap f g) (choiceMap f c) (graphMap f out) i := by
  cases s with
  | keep bound => exact Store.keep (by simpa only [graphMap, List.length_map] using bound)
  | hit found =>
    apply Store.hit
    simp [graphMap, List.getElem?_map, found]
  | @fresh n g backward =>
    have bound : ∀ j ∈ refs (nodeMap f n), j < (graphMap f g).length := by
      simpa only [graphMap, List.length_map, refs_map] using backward
    simpa only [choiceMap,graphMap,List.map_append,List.map_cons,List.map_nil,List.length_map] using
      (Store.fresh (g := graphMap f g) (n := nodeMap f n) bound)

theorem map_add (f : A → B) {g out : Graph A} {n : Node A} {i : Nat}
    (s : ScalarConstruction.Add g n out i) :
    ScalarConstruction.Add (graphMap f g) (nodeMap f n) (graphMap f out) i := by
  unfold ScalarConstruction.Add
  rw [choose_map]
  exact map_store f s

end NativeProof.StructuralProjection

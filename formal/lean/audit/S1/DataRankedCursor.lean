import DataRankedFiniteIndex

/-! A recursive occurrence preserves all the other arguments and
    substitutes an integer for the index. This gives one chain per
    collection of other arguments. Original calls can have arbitrary
    argument lists and need not supply an integer at that position. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Args := List Image

structure Cursor where
  index : Args → Image
  put : Args → Int → Args
  zero : Args → Image
  combine : Args → Image → Image
  finite : ∀ xs, ∃ ys : List Image, ∀ y, combine xs y ∈ ys
  get : ∀ xs i, index (put xs i) = .int i
  set : ∀ xs i j, put (put xs i) j = put xs j

namespace Cursor
variable (c : Cursor)

def rule (xs : Args) : Rule Image where
  base := c.zero (c.put xs 0)
  step := fun i => c.combine (c.put xs i)
  finite := fun _ => c.finite _

theorem stable (xs : Args) (i : Int) : c.rule (c.put xs i) = c.rule xs := by
  simp only [rule,c.set]

open Classical in
noncomputable def body (f : Args → Image) (xs : Args) : Image :=
  if c.index xs = .int 0 then c.zero xs else
    c.combine xs (f (c.put xs ((c.index xs).num-1)))

open Classical in
noncomputable def result (xs : Args) : Image :=
  if c.index xs = .int 0 then c.zero xs else
    c.combine xs (solution (c.rule xs) ((c.index xs).num-1))

theorem canonical (xs : Args) (n : Int) :
    c.result (c.put xs n) = solution (c.rule xs) n := by
  have valid := solves (c.rule xs)
  rw [result,c.stable,c.get]
  by_cases z : n = 0
  · subst n
    rw [if_pos rfl,valid.1]
    rfl
  · have neq : Image.int n ≠ Image.int 0 := fun h => z (congrArg Image.num h)
    rw [if_neg neq,Image.numInt,valid.2 n z]
    rfl

theorem solvesBody (xs : Args) : c.result xs = c.body c.result xs := by
  rw [body,c.canonical]
  rfl

theorem forced {f : Args → Image} (ok : ∀ xs, f xs = c.body f xs)
    (xs : Args) {n : Int} (lo : 0 ≤ n) : f (c.put xs n) = c.result (c.put xs n) := by
  have all : Solves (c.rule xs) (fun i => f (c.put xs i)) := by
    constructor
    · change f (c.put xs 0) = _
      rw [ok,body,c.get,if_pos rfl]
      rfl
    intro i ne
    have neq : Image.int i ≠ Image.int 0 := fun h => ne (congrArg Image.num h)
    change f (c.put xs i) = _
    rw [ok (c.put xs i),body,c.get,if_neg neq,Image.numInt,c.set]
    rfl
  rw [c.canonical]
  exact agree all (solves _) lo

#print axioms stable
#print axioms canonical
#print axioms solvesBody
#print axioms forced
end Cursor
end Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain

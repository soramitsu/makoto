import BlendCells

/-! Semantic steps of the prepared branch read rule. The two continuations
of a split have separate hypotheses. A chain may pass through several
levels of branch and allocation joins, in either order. -/
namespace Makoto.S1.Blend

variable {α : Type} {old current : List α} {j : Int}

inductive ReadPath (old : List α) (j : Int) : List α → Prop
  | root : ReadPath old j old
  | alias {x y} : x = y → ReadPath old j y → ReadPath old j x
  | write {x y reply : List α} {lo hi : Int} :
      x = V2.list_splice y lo hi reply →
      0 ≤ lo → lo ≤ hi → hi ≤ y.length → (reply.length : Int) = hi-lo →
      (j < lo ∨ hi ≤ j) → ReadPath old j y → ReadPath old j x
  | fork {x : List α} {G H : Prop} :
      G ∨ H → (G → ReadPath old j x) → (H → ReadPath old j x) → ReadPath old j x

-- Only one of the two boundaries must resolve to the same base as the read.
theorem ReadPath.disjoint {base offset lo hi : Int}
    (index : j = base + offset)
    (off : (∃ n, lo = base + n ∧ offset < n) ∨ (∃ n, hi = base + n ∧ n ≤ offset)) :
    j < lo ∨ hi ≤ j := by
  rcases off with ⟨_,h,k⟩ | ⟨_,h,k⟩ <;> omega

theorem ReadPath.sound [Inhabited α] (path : ReadPath old j current) :
    Makoto.Seq.get current j = Makoto.Seq.get old j := by
  induction path with
  | root => rfl
  | alias eq _ ih => rw [eq,ih]
  | write eq pos ord lim len off _ ih =>
    rw [eq]
    exact (splice_get pos ord lim len off).trans ih
  | fork cover _ _ yes no => exact cover.elim yes no

namespace Controls

-- A successful allocation in one arm may write above the read. In
-- the other arm, the range ends at the read itself. Declines do neither.
theorem read_nested {p q r : Prop} {left right : List α}
    (large : 4 ≤ old.length) (a : left.length = 1) (b : right.length = 2)
    (sides : p ∨ ¬p) (upper : p → q ∨ ¬q) (lower : ¬p → r ∨ ¬r)
    (first : p → q → current = V2.list_splice old 3 4 left)
    (second : ¬p → r → current = V2.list_splice old 0 2 right)
    (skip : p → ¬q → current = old) (decline : ¬p → ¬r → current = old) :
    ReadPath old 2 current := by
  apply ReadPath.fork sides
  · intro yes
    apply ReadPath.fork (upper yes)
    · intro h
      exact .write (first yes h) (by decide) (by decide) (by omega) (by omega) (by decide) .root
    exact fun h => .alias (skip yes h) .root
  intro no
  apply ReadPath.fork (lower no)
  · intro h
    exact .write (second no h) (by decide) (by decide) (by omega) (by omega) (by decide) .root
  exact fun h => .alias (decline no h) .root

-- An overlapping window can change the byte. A shorter reply can
-- move the suffix even when the read is at the exclusive end.
theorem read_rejected :
    ¬ ReadPath ([1,2,3,4] : List Int) 2 (V2.list_splice [1,2,3,4] 0 3 [1,2,7]) ∧
    ¬ ReadPath ([1,2,3,4] : List Int) 2 (V2.list_splice [1,2,3,4] 0 2 [1]) := by
  constructor <;> intro path <;> exact (by decide : ¬ _) path.sound

end Controls
end Makoto.S1.Blend

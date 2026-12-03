import Makoto.Prelude

/-! Pinned support for the termination proofs of generated recursive definitions. -/

namespace Makoto.Termination

/-- Embed the source decrease at the last (or only) integer component. -/
theorem embedLast {new old : Int} (raw : 0 ≤ old ∧ new < old) :
    Nat.lt (new + 1).toNat (old + 1).toNat := by
  simp only [Nat.lt_eq]
  omega

/-- Extend a tail embedding by one component. A later decrease requires equality
of the two raw integers, even when both natural ranks are zero. -/
theorem embedLex {new old : Int} {β : Type} {r : β → β → Prop}
    {u v : β} {P : Prop} (tail : P → r u v)
    (raw : (0 ≤ old ∧ new < old) ∨ (new = old ∧ P)) :
    Prod.Lex Nat.lt r ((new + 1).toNat, u) ((old + 1).toNat, v) := by
  rcases raw with strict | ⟨rfl, rest⟩
  · exact Prod.Lex.left _ _ (embedLast strict)
  · exact Prod.Lex.right _ (tail rest)

private theorem lengthUpdate {α : Type} (s : List α) (i : Int) (v : α) :
    (Seq.update s i v).length = s.length := by
  unfold Seq.update
  split <;> simp only [List.length_set]

private theorem lengthSubrange {α : Type} (s : List α) (a b : Int) :
    (Seq.subrange s a b).length = min (b.toNat - a.toNat) (s.length - a.toNat) := by
  simp only [Seq.subrange, List.length_take, List.length_drop]

private theorem lengthPush {α : Type} (s : List α) (v : α) :
    (Seq.push s v).length = s.length + 1 := by
  simp only [Seq.push, List.length_append, List.length_cons, List.length_nil]

private theorem lengthConcat {α : Type} (s t : List α) :
    (Seq.concat s t).length = s.length + t.length := List.length_append

-- Infer P from the two tuples by composing the embedding at each tail. This
-- step constructs only the implication; it never examines the edge hypotheses.
local syntax "makoto_tail_embedding" : tactic
macro_rules
  | `(tactic| makoto_tail_embedding) => `(tactic| first
    | exact Makoto.Termination.embedLast
    | refine Makoto.Termination.embedLex (P := ?_) ?tail
      case tail => makoto_tail_embedding)

local syntax "makoto_raw_leaf" : tactic
macro_rules
  | `(tactic| makoto_raw_leaf) => `(tactic|
    simp -failIfUnchanged (disch := omega) only [if_pos, if_neg, dif_pos, dif_neg,
      Makoto.Seq.len, Makoto.Termination.lengthSubrange, Makoto.Termination.lengthUpdate,
      Makoto.Termination.lengthPush, Makoto.Termination.lengthConcat,
      List.length_cons, List.length_nil, Int.toNat_zero, Nat.sub_zero] at * <;> omega)

-- Try the earliest strict component first. Each successful right injection
-- carries an equality of the *raw* components before the search continues.
local syntax "makoto_raw_decrease" : tactic
macro_rules
  | `(tactic| makoto_raw_decrease) => `(tactic| first
    | apply Or.inl; apply And.intro <;> makoto_raw_leaf
    | apply Or.inr; apply And.intro
      · makoto_raw_leaf
      · makoto_raw_decrease
    | apply And.intro <;> makoto_raw_leaf)

/-- Solve every recursive edge by feeding its raw source judgment to the
embedding. Only the raw judgment is passed to simplification and arithmetic. -/
macro "makoto_decreasing" : tactic =>
  `(tactic| all_goals
    first
      | apply Makoto.Termination.embedLex
        case tail => makoto_tail_embedding
      | refine Makoto.Termination.embedLast ?_
    all_goals first
      | makoto_raw_decrease
      | fail "makoto_decreasing could not establish a raw source decrease")

end Makoto.Termination

import audit.NativeProof.PointwiseStoreSource
import Makoto.Proof.Seq

namespace NativeProof.PointwiseStore
open Makoto.Seq

def prefixHolds (s : List Int) (endIndex : Int) (value : Int → Int) : Prop :=
  ∀ k, 0 ≤ k ∧ k < endIndex → get s k = value k

/-- A semantic interpretation of the keys compared by the source matcher.
The common probe must mean equality of expressions for every k. -/
structure Accepted (before old out : List Int) (i previous finish word : Int)
    (target prior : Int → Int) : Prop where
  output : if sameOutput then out = update before i word else True
  successor : finish = i + (if advanceOne then 1 else 2)
  upper : if checkUpper then i < len before else True
  source : if sameSource then old = before else True
  index : if sameIndex then previous = i else True
  expression : if sameExpression then ∀ k, prior k = target k else True
  value : if checkWord then target i = word else True

/-- The newly written cell has the required value. Every other cell inside
the extended prefix was already in the previous prefix. The result includes
negative positions and the empty interval, with the prelude's actual get/update. -/
theorem extends_prefix (before old out : List Int) (i previous finish word : Int)
    (target prior : Int → Int) (rows : Accepted before old out i previous finish word target prior)
    (established : prefixHolds old previous prior) : prefixHolds out finish target := by
  obtain ⟨hOut, step, upper, src, idx, expr, value⟩ := rows
  simp only [sameOutput, advanceOne, checkUpper, sameSource, sameIndex, sameExpression,
    checkWord, ↓reduceIte] at hOut step upper src idx expr value
  subst out old previous finish
  intro k bounds
  by_cases hit : i = k
  · subst k
    exact (get_update_hit before word bounds.1 upper).trans value.symm
  · rw [get_update_miss before word hit]
    exact (established k ⟨bounds.1, by obtain ⟨_, less⟩ := bounds; omega⟩).trans (expr k)

end NativeProof.PointwiseStore

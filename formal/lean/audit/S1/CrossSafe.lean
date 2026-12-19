import CrossSyntax

/-! Bounds for a nonempty pair of projections at every reached counter.
The loop uses the invariant at its cut, which can exceed the initial limit. -/
namespace Makoto.S1.Cross

def Shape.Safe (q : Shape) :=
  q.pos = 0 ∧ (match q.source with | .get _ i => i = 0 | _ => True) ∧
  0 < q.first ∧ q.first ≤ q.gap ∧ q.hi ≤ q.n ∧ q.size = q.n ∧
  (match q.form with
    | .branch l => l + q.gap ≤ q.hi
    | .loop l v d => l ≤ v ∧ v + q.gap ≤ q.hi ∧ d = 1
    | .recur l d => l + q.gap ≤ q.hi ∧ d = 1)

instance (q : Shape) : Decidable q.Safe := by
  unfold Shape.Safe
  split <;> split <;> infer_instance

end Makoto.S1.Cross

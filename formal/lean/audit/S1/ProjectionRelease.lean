import ProjectionRangeProof
import ProjectionExec

/-! From canonical Core and the matching raw and printed rules-2
inventory to execution. Negative results use the reverse implication
on the same decoded shape, independently of native proof search. -/
namespace Makoto.S1.Projection
open Windows

def Shape.Correct : Shape → Prop
  | .fields f => f.Correct
  | .ranges r => r.Correct

variable {s : Shape} {v : Inventory} {bytes : CoreBytes.Bytes}

theorem Matches.unique {other : Inventory} (a : Matches s v) (b : Matches s other) :
    v = other := by
  obtain ⟨left,la⟩ := a
  obtain ⟨right,ra⟩ := b
  have lhs := Inventory.printed la
  have rhs := Inventory.printed ra
  simp only [Inventory.checked,Bool.and_eq_true,beq_iff_eq] at la ra
  cases v
  cases other
  simp only [Inventory.mk.injEq]
  exact ⟨la.1.1.1.trans ra.1.1.1.symm,left.symm.trans right,
    lhs.trans ((congrArg (List.map Row.lines) (left.symm.trans right)).trans rhs.symm)⟩

theorem matches_iff (source : CoreBytes.Projected bytes decode s)
    (seen : Matches s v) : Valid v.rows ↔ s.Safe := by
  obtain ⟨_,_,read,_⟩ := projected source
  rw [← seen.raw]
  exact Shape.iff_safe (bounded read)

theorem released (source : CoreBytes.Projected bytes decode s)
    (seen : Matches s v) (valid : Valid v.rows) :
    ∀ q, CoreBytes.Projected bytes decode q → q.Correct := by
  intro q read
  cases source.unique read
  obtain ⟨_,_,ok,_⟩ := projected source
  have bound := bounded ok
  have safe := (matches_iff source seen).mp valid
  cases s with
  | fields => exact Fields.execute bound safe
  | ranges => exact Ranges.execute bound safe

theorem refused {original : Inventory} {raw : CoreBytes.Bytes} {t : Shape}
    (old : CoreBytes.Projected raw decode t) (passed : Valid original.rows)
    (prior : Matches t original) (source : CoreBytes.Projected bytes decode s)
    (seen : Matches s v) (unsafeShape : ¬ s.Safe) :
    ¬ Valid v.rows ∧ bytes ≠ raw ∧ v.rows ≠ original.rows ∧ ¬ Matches s original := by
  have fail : ¬ Valid v.rows := fun h => unsafeShape ((matches_iff source seen).mp h)
  have rows : v.rows ≠ original.rows := fun eq => fail (eq.symm ▸ passed)
  refine ⟨fail,?_,rows,fun h => rows (seen.raw.symm.trans h.raw)⟩
  intro eq
  subst raw
  cases source.unique old
  exact rows (seen.raw.symm.trans prior.raw)

end Makoto.S1.Projection

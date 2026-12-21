import SignedScaleDecode
import SignedScaleValid
import SignedScaleRun

/-! Source, ordered statements and checked execution share one decoded
shape. A false observed row refutes validity of its own inventory. -/
namespace Makoto.S1.SignedScale
open Windows
open Bridge (Inventory Valid)

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory}

theorem matches_iff (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.goals ↔ q.Safe := by
  rw [← seen.raw,Shape.valid_iff (projected source).1]

theorem checked (source : CoreBytes.Projected bytes decode q) (seen : Matches q v)
    (corners : q.Corners) : Valid v.goals :=
  (matches_iff source seen).mpr (Shape.corners_safe (projected source).1 corners)

theorem released (source : CoreBytes.Projected bytes decode q) (seen : Matches q v)
    (valid : Valid v.goals) :
    ∀ p, CoreBytes.Projected bytes decode p → p.Correct := by
  intro p other
  cases source.unique other
  exact Shape.correct (projected source).1 ((matches_iff source seen).mp valid)

theorem refused {raw : CoreBytes.Bytes} {t : Shape} {prior : Inventory}
    (old : CoreBytes.Projected raw decode t) (before : Matches t prior)
    (passed : Valid prior.goals) (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (invalid : ¬ Valid v.goals) :
    ¬ q.Safe ∧ bytes ≠ raw ∧ v.goals ≠ prior.goals ∧ ¬ Matches q prior := by
  have rows : v.goals ≠ prior.goals := fun eq => invalid (eq.symm ▸ passed)
  refine ⟨fun ok => invalid ((matches_iff source seen).mpr ok),?_,rows,
    fun reuse => rows (seen.raw.symm.trans reuse.raw)⟩
  intro same
  subst raw
  cases source.unique old
  exact rows (seen.raw.symm.trans before.raw)

namespace Controls

private def input (n f b : Int) : Frame
  | 0 => some (.num .i64 n)
  | 1 => some (.num .i64 f)
  | 2 => some (.num .i64 b)
  | _ => none

theorem results :
    run 4 (input 3 (-3) 4) = .ok (.num .i64 (-14)) ∧
    run 4 (input 3 4 (-2)) = .ok (.num .i64 22) ∧
    run 1 (input 0 (-1) (-8)) = .ok (.num .i64 (-8)) ∧
    run 3 (input 3 4 (-2)) = .error ⟨5,2,"fuel",1⟩ := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem overflow :
    run 3 (input 2 (2^62) (-1)) = .error ⟨5,4,"overflow",1⟩ ∧
    run 3 (input 2 (-(2^62)-1) 2) = .error ⟨5,4,"overflow",1⟩ ∧
    run 2 (input 1 (2^63-1) 1) = .error ⟨5,5,"overflow",1⟩ ∧
    run 2 (input 1 (-(2^63)) (-1)) = .error ⟨5,5,"overflow",1⟩ := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Controls
end Makoto.S1.SignedScale

import SignedSliceDecode
import SignedSliceValid
import SignedSliceRun

/-! From the original Core bytes and matching statements to one checked
store, both postconditions, and preservation of all other bytes. -/
namespace Makoto.S1.SignedSlice
open Windows
open Projection (Inventory Valid)

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory}

theorem matches_iff (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.rows ↔ q.Safe := by
  rw [← seen.raw,Shape.valid_iff (projected source).1]

theorem checked (source : CoreBytes.Projected bytes decode q) (seen : Matches q v)
    (corners : q.Corners) : Valid v.rows :=
  (matches_iff source seen).mpr (Shape.corners_safe (projected source).1 corners)

theorem released (source : CoreBytes.Projected bytes decode q) (seen : Matches q v)
    (valid : Valid v.rows) :
    ∀ p, CoreBytes.Projected bytes decode p → p.Correct := by
  intro p other
  cases source.unique other
  exact Shape.correct (projected source).1 ((matches_iff source seen).mp valid)

theorem refused {raw : CoreBytes.Bytes} {t : Shape} {prior : Inventory}
    (old : CoreBytes.Projected raw decode t) (before : Matches t prior)
    (passed : Valid prior.rows) (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (invalid : ¬ Valid v.rows) :
    ¬ q.Safe ∧ bytes ≠ raw ∧ v.rows ≠ prior.rows ∧ ¬ Matches q prior := by
  have rows : v.rows ≠ prior.rows := fun eq => invalid (eq.symm ▸ passed)
  refine ⟨fun ok => invalid ((matches_iff source seen).mpr ok),?_,rows,
    fun reuse => rows (seen.raw.symm.trans reuse.raw)⟩
  intro same
  subst raw
  cases source.unique old
  exact rows (seen.raw.symm.trans before.raw)

namespace Controls

private def frame (x i j d : Int) : Frame
  | 0 => some (.array [.num .u8 8,.num .u8 9,.num .u8 10])
  | 1 => some (.num .i64 x)
  | 2 => some (.num .i64 i)
  | 3 => some (.num .i64 j)
  | 4 => some (.num .i64 d)
  | _ => none

theorem contents :
    ((fill 7 (frame 3 (-2) 1 2)).toOption.bind (fun s => s 0)) =
      some (.array [.num .u8 8,.num .u8 7,.num .u8 10]) := by rfl

theorem faults :
    fill 7 (frame (-(2^63)) 2 (2^62) 1) = .error ⟨6,0,"overflow",1⟩ ∧
    fill 7 (frame (2^63-1) 1 1 1) = .error ⟨6,1,"overflow",1⟩ ∧
    fill 7 (frame 1 0 0 (2^63-1)) = .error ⟨6,2,"overflow",1⟩ ∧
    fill 7 (frame 0 (-1) 1 1) = .error ⟨6,3,"overflow",1⟩ ∧
    fill 7 (frame 0 0 0 (-1)) = .error ⟨6,4,"overflow",1⟩ ∧
    fill 7 (frame 1 0 0 (-1)) = .error ⟨6,5,"bounds",1⟩ ∧
    fill 7 (frame 1 0 0 0) = .error ⟨5,0,"bounds",1⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Makoto.S1.SignedSlice

import MultiNecessary
import MultiTotal
import MultiReplay
import MultiOrder

/-! Relate all decoded sites, including the recursive call, to the same
Core bytes and the complete ordered inventory. -/
namespace Makoto.S1.Multi
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

open Windows

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory} {p : Schema.Program}

theorem matches_iff (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.rows ↔ q.Safe := by
  obtain ⟨_,_,read,_⟩ := projected source
  rw [← seen.raw]
  exact Shape.iff_safe (bounded read)

structure Execution (bytes : CoreBytes.Bytes) (q : Shape) (v : Inventory)
    (p : Schema.Program) : Prop where
  schema : CoreBytes.Projected bytes Schema.decode p
  shape : interpret p = some q
  inventory : Matches q v
  sites : Connected p q
  ordered : boundsIds v.rows = (callSites p).flatMap (fun s => callIds (s.site,Mixed.atCall p s))
  replayed : ∀ s fuel, q.replay p s fuel = q.run s fuel
  correct : q.Correct

theorem decoded_execution (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∃ p, Execution bytes q v p := by
  obtain ⟨p,schema,shape,sites⟩ := connected source
  exact ⟨p,schema,shape,seen,sites,sites.order seen,replay_eq shape sites,
    Shape.correct (bounded shape) ((matches_iff source seen).mp valid)⟩

theorem Execution.completed (h : Execution bytes q v p) (s : Frame) (a : Roots) (i : Nat) (x : Int)
    (base : State q.n q.m s a) (idx : s 2 = some (.num .usize i))
    (arg : s 3 = some (.num .u8 x)) (pre : requires i q.form) :
    let b := q.output i x a
    Complete q (start q.form) s i (q.replay p s) b ∧
      b.1.length = q.sizeP ∧ b.2.length = q.sizeQ ∧ Origin x a b ∧
      ∀ second j, ¬q.writes second i j → (root second b)[j]? = (root second a)[j]? := by
  rw [funext (h.replayed s)]
  exact h.correct s a i x base idx arg pre

theorem released (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∀ t, CoreBytes.Projected bytes decode t → t.Correct := by
  intro t read
  cases source.unique read
  obtain ⟨_,run⟩ := decoded_execution source seen valid
  exact run.correct

theorem refused {original : Inventory} {raw : CoreBytes.Bytes} {t : Shape}
    (old : CoreBytes.Projected raw decode t) (passed : Valid original.rows)
    (prior : Matches t original) (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (fail : ¬ Valid v.rows) :
    ¬ Valid v.rows ∧ bytes ≠ raw ∧ v.rows ≠ original.rows ∧ ¬ Matches q original := by
  have rows : v.rows ≠ original.rows := fun eq => fail (eq.symm ▸ passed)
  refine ⟨fail,?_,rows,fun h => rows (seen.raw.symm.trans h.raw)⟩
  intro eq
  subst raw
  cases source.unique old
  exact rows (seen.raw.symm.trans prior.raw)

end Makoto.S1.Multi

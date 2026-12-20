import ChainNecessary
import ChainTotal
import ChainReplay
import ChainOrder
import ChainAlignment
import ChainSchedule

/-! Relate all decoded sites, including the recursive call, to the same
Core bytes and the complete ordered inventory. -/
namespace Makoto.S1.Chain
open Projection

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
  ordered : accessIds v.rows = helperIds ++
    (callSites p).flatMap (fun s => callIds (s.site,binding p s))
  replayed : ∀ grants s fuel, q.replay p grants s fuel = q.run grants s fuel
  correct : q.Correct

theorem decoded_execution (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∃ p, Execution bytes q v p := by
  obtain ⟨p,schema,shape,sites⟩ := connected source
  exact ⟨p,schema,shape,seen,sites,sites.order seen,replay_eq shape sites,
    Shape.correct (bounded shape) ((matches_iff source seen).mp valid)⟩

theorem Execution.completed (h : Execution bytes q v p) (grants : Grants)
    (s : Frame) (a : Roots) (i : Nat) (x : Int)
    (base : State q.sizes s a) (idx : s 3 = some (.num .usize i))
    (arg : s 4 = some (.num .u8 x)) (free : Vacant s (start q.form) q.calls)
    (pre : requires i q.form) :
    let b := q.output grants i x a
    Complete q (start q.form) s i (q.replay p grants s) b ∧
      (b 0).length = q.sizeP ∧ (b 1).length = q.sizeQ ∧ (b 2).length = q.sizeR ∧ Origin x a b ∧
      ∀ r j, ¬q.writes grants i r j → (b r)[j]? = (a r)[j]? := by
  rw [funext (h.replayed grants s)]
  exact h.correct grants s a i x base idx arg free pre

-- Begin with only the three byte arrays and the two scalar arguments.
-- An allocation failure consumes one oracle entry even when no range is read.
theorem Execution.scheduled (h : Execution bytes q v p) (oracle : Heap.Oracle) (cursor : Nat)
    (a : Roots) (i : Nat) (x : Int)
    (len : ∀ r, r < 3 → (a r).length = q.sizes r) (typed : ∀ r, r < 3 → Bytes (a r))
    (small : Ty.u8.Fits x) (pre : requires i q.form) :
    let grants := q.grants oracle cursor i
    let b := q.output grants i x a
    runSchedule oracle x (q.schedule i) cursor a = some (b,cursor + q.draws i) ∧
      (b 0).length = q.sizeP ∧ (b 1).length = q.sizeQ ∧ (b 2).length = q.sizeR ∧
      (∀ r, r < 3 → Bytes (b r)) ∧
      ∃ t, (∀ fuel, i < fuel → q.replay p grants (initial a i x) fuel = some t) ∧
        State q.sizes t b ∧ Vacant t (start q.form) q.calls ∧
        ∀ j, 4 < j → t j = none ∨ ∃ v : Scalar, t j = some (.scalar v) := by
  obtain ⟨⟨t,run,state,_,free,locals⟩,pLen,qLen,rLen,ok⟩ :=
    h.correct.byte_result (grants := q.grants oracle cursor i) len typed small pre
  rw [replay_fn h.shape h.sites]
  refine ⟨q.schedule_eq oracle cursor i x a,pLen,qLen,rLen,ok,t,run,state,free,?_⟩
  intro j hj
  rcases locals j (by omega) with same | scalar
  · exact .inl (same.trans (initial_free _ _ _ hj))
  · exact .inr scalar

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

end Makoto.S1.Chain

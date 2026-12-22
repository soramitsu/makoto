import ForestInterval
import ForestNecessary
import ForestPosts
import ForestOrder
import ForestReplay
import ForestRun
import ForestRunExamples

/-! Relate the decoded program, the complete compiler inventory and the
execution of the actual mixed-call plans. No validity assumption on a
skipped arm or on an unreachable counter is needed. -/
namespace Makoto.S1.Forest
open Projection Windows

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory} {p : Schema.Program}

theorem matches_iff (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.rows ↔ q.Safe ∧ q.PostsOK := by
  obtain ⟨_,_,read,_⟩ := projected source
  rw [← seen.raw,Shape.goals,ArrayCall.valid_append,Shape.iff_safe (bounded read),
    Shape.exit_iff (bounded read) (posts_bound read)]

theorem matches_interval (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.rows ↔ (q.intervalOK && decide q.PostsOK) = true :=
  (matches_iff source seen).trans q.interval_iff

structure Execution (bytes : CoreBytes.Bytes) (q : Shape) (v : Inventory)
    (p : Schema.Program) : Prop where
  schema : CoreBytes.Projected bytes Schema.decode p
  shape : interpret p = some q
  inventory : Matches q v
  sites : Connected p q
  ordered : v.rows.map Row.id = helperIds ++ (q.form.controlIds ++
    (callSites p).flatMap (fun s => callIds (s.site,binding p s))) ++ q.postIds
  replayed : q.replay p = q.run
  correct : q.Correct
  contracts : q.PostsOK

theorem decoded_execution (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∃ p, Execution bytes q v p := by
  obtain ⟨p,schema,shape,sites⟩ := connected source
  obtain ⟨safe,postsOk⟩ := (matches_iff source seen).mp valid
  exact ⟨p,schema,shape,seen,sites,sites.order seen,replay_fn shape sites,
    Shape.correct (bounded shape) safe,postsOk⟩

theorem Execution.postconditions (h : Execution bytes q v p)
    {t : Frame} {b : Roots} (out : State q.sizes t b) :
    ∀ item ∈ q.posts, (b item.1).length = item.2 := by
  intro item mem
  exact (out.len _ (posts_bound h.shape item mem)).trans (h.contracts item mem)

theorem Execution.untouched (h : Execution bytes q v p) {l w r : Nat}
    (form : q.form = .loop l w) (root : r < q.sizes.length)
    (off : (callSites p).any (fun s => exclusiveAt r (s.site,binding p s)) = false)
    (oracle : Heap.Oracle) (cursor i : Nat) (a : Roots) (x : Int) :
    effect oracle x (q.schedule i) cursor a r = a r := by
  apply Shape.untouched root
  rw [h.sites.cuts_eq form]
  simp [off]

theorem Execution.initial (h : Execution bytes q v p) (oracle : Heap.Oracle) (cursor : Nat)
    (a : Roots) (i : Nat) (x : Int)
    (len : ∀ r, r < q.sizes.length → (a r).length = size q.sizes r)
    (bytesOk : ∀ r, r < q.sizes.length → Bytes (a r)) (small : Ty.u8.Fits x)
    (pre : i ≤ q.form.limit) :
    let xs := q.schedule i
    let b := effect oracle x xs cursor a
    ∃ t, (∀ fuel, i < fuel → q.replay p oracle fuel (Forest.initial q.sizes.length a i x) cursor =
        some (t,cursor+xs.length)) ∧ State q.sizes t b ∧ Provenance xs oracle cursor x a b ∧
      Vacant t q.start q.code ∧
      ∀ j, q.sizes.length+1 < j → t j = none ∨ ∃ v : Scalar, t j = some (.scalar v) := by
  rw [h.replayed]
  exact h.correct.initial len bytesOk small pre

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

end Makoto.S1.Forest

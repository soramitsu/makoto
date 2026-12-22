import BlendSufficient
import BlendDecodeOrder
import BlendDecodeReplay
import BlendRunExamples
import BlendEndpoints
import BlendFeasible

/-! The checked interval and path conditions imply both the full
ordered row inventory and execution of the decoded program. This
criterion is sufficient even when an arm cannot be reached. -/
namespace Makoto.S1.Blend
open Projection Windows
open Forest (callSites binding exclusiveAt effect Roots State size Provenance)

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory} {p : Schema.Program}

theorem guarded_checked (source : CoreBytes.Projected bytes decode q) (seen : Matches q v)
    (safe : q.Guarded) (posts : q.PostsOK) : Valid v.rows := by
  obtain ⟨_,_,read,_⟩ := projected source
  rw [← seen.raw]
  exact Shape.Guarded.sufficient (bounded read) safe posts

theorem checked (source : CoreBytes.Projected bytes decode q) (seen : Matches q v)
    (safe : q.Safe) (posts : q.PostsOK) : Valid v.rows :=
  guarded_checked source seen safe.guarded posts

-- In the other direction, the five rows alone give the checked
-- arithmetic of a leading loop for every admitted runtime coefficient.
theorem leading_step {flag : Bool} {cap f k n : Nat} {body more : Code}
    {s : Frame} {a : Roots} {c : Int} (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) (first : q.code = .loop flag cap f body more)
    (low : q.low ≤ k) (high : k ≤ q.l) (count : n < cap) (coef : (q.factor f).Has c)
    (state : State q.sizes s a) (parent : s q.sizes.length = some (.num .usize k))
    (slot : s (q.sizes.length+3+f) = some (.num .i64 c))
    (counter : s (q.sizes.length+3+q.factors.length) = some (.num .usize n)) :
    let r := q.sizes.length
    let dst := r+3+q.factors.length
    ∃ t, prepare r f r dst 0 s = .ok t ∧ t (dst+7) = some (.num .usize (index k n c)) ∧
      ((Band.mk q.low q.l).next cap (q.factor f)).Has (index k n c) ∧
      State q.sizes t a ∧ Forest.Delta r (dst+3) (dst+8) s t := by
  obtain ⟨_,_,read,_⟩ := projected source
  have bound := bounded read
  have ord := bound.2.2.2.2.2.1
  rw [first,Code.Bounded] at ord
  rw [← seen.raw] at valid
  have fits := Shape.leading_fits bound first (by omega) valid
  exact prepare_ok 0 fits ⟨low,high⟩ count coef state parent counter slot
    (Nat.add_lt_add_left ord.2.1 _)

structure Execution (bytes : CoreBytes.Bytes) (q : Shape) (v : Inventory)
    (p : Schema.Program) : Prop where
  schema : CoreBytes.Projected bytes Schema.decode p
  shape : interpret p = some q
  inventory : Matches q v
  valid : Valid v.rows
  sites : Connected p q
  ordered : v.rows.map Row.id = Forest.helperIds ++ (bodySites p).flatMap Check.ids ++ q.postIds
  replayed : q.replay p = q.run
  correct : q.Correct
  contracts : q.PostsOK

theorem guarded_execution (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (safe : q.Guarded) (posts : q.PostsOK) :
    ∃ p, Execution bytes q v p := by
  obtain ⟨p,schema,shape,sites⟩ := connected source
  exact ⟨p,schema,shape,seen,guarded_checked source seen safe posts,sites,sites.order seen,replay_fn shape sites,
    Shape.Guarded.correct (bounded shape) safe,posts⟩

theorem decoded_execution (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (safe : q.Safe) (posts : q.PostsOK) :
    ∃ p, Execution bytes q v p :=
  guarded_execution source seen safe.guarded posts

theorem Execution.postconditions (h : Execution bytes q v p)
    {t : Frame} {b : Roots} (out : State q.sizes t b) :
    ∀ item ∈ q.posts, (b item.1).length = item.2 := by
  intro item mem
  exact (out.len _ (Shape.post_roots (bounded h.shape) item mem)).trans (h.contracts item mem)

theorem Execution.untouched (h : Execution bytes q v p) {r : Nat}
    (root : r < q.sizes.length)
    (off : (callSites p).any (fun s => exclusiveAt r (s.site,binding p s)) = false)
    (oracle : Heap.Oracle) (cursor i j : Nat) (a : Roots) (x : Int) (cs : Nat → Int) :
    effect oracle x (q.schedule oracle x i j cs cursor a) cursor a r = a r := by
  apply Shape.untouched root
  rw [h.sites.cuts_eq]
  simp [off]

theorem Execution.initial (h : Execution bytes q v p) (oracle : Heap.Oracle) (cursor : Nat)
    (a : Roots) (i j : Nat) (x : Int) (cs : Nat → Int)
    (len : ∀ r, r < q.sizes.length → (a r).length = size q.sizes r)
    (bytesOk : ∀ r, r < q.sizes.length → Forest.Bytes (a r)) (small : Ty.u8.Fits x)
    (low : q.low ≤ i) (pre : i ≤ q.l) (pre' : j ≤ q.m) (coeff : q.Input cs) :
    let xs := q.schedule oracle x i j cs cursor a
    let b := effect oracle x xs cursor a
    ∃ t, (∀ fuel, max i j < fuel →
      q.replay p oracle fuel (Blend.initial q.sizes.length q.factors.length a i x j cs) cursor =
        some (t,cursor+xs.length)) ∧ State q.sizes t b ∧ Provenance xs oracle cursor x a b ∧
      Code.Free t (q.sizes.length+3+q.factors.length) q.code ∧
      ∀ d, q.sizes.length+3+q.factors.length ≤ d → t d = none ∨ ∃ v : Scalar, t d = some (.scalar v) := by
  rw [h.replayed]
  exact h.correct.initial len bytesOk small low pre pre' coeff

theorem guarded_released (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (safe : q.Guarded) (posts : q.PostsOK) :
    ∀ t, CoreBytes.Projected bytes decode t → t.Correct := by
  intro t read
  cases source.unique read
  obtain ⟨_,run⟩ := guarded_execution source seen safe posts
  exact run.correct

theorem released (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (safe : q.Safe) (posts : q.PostsOK) :
    ∀ t, CoreBytes.Projected bytes decode t → t.Correct :=
  guarded_released source seen safe.guarded posts

theorem invalid (source : CoreBytes.Projected bytes decode q) (seen : Matches q v)
    (fail : ¬ Valid v.rows) : ¬ (q.Safe ∧ q.PostsOK) :=
  fun h => fail (checked source seen h.1 h.2)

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

end Makoto.S1.Blend

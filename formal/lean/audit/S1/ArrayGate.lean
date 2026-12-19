import ArrayBind
import ArrayBody
import ArrayDecode

/-! The ordinary schema adapter and the array interpreter must agree
on the actual call. Static checks constrain wiring and scope only. In
particular they do not check any arithmetic or assume disjointness. -/
namespace Makoto.S1.ArrayCall
open Windows Projection

def Shape.Ready (q : Shape) : Prop :=
  q.Wired ∧ q.bodyChecks = true ∧ ordered q.start q.steps = true ∧
  distinct q.plan.loans = true ∧ (q.plan.loans.all (uses q.finalCtx)) = true ∧
  (q.plan.values.all (available q q.finalCtx)) = true

instance (q : Shape) : Decidable q.Ready := by unfold Shape.Ready; infer_instance

def read (j : NativeProof.CoreJson.J) : Option Shape := do
  let p ← Schema.decode j
  let q ← interpret p
  guard (Shape.connected p q && decide q.Ready)
  return q

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals q.plan.loans = v.rows
  printed : v.checked = true

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory}

theorem connected (source : CoreBytes.Projected bytes read q) :
    q.Ready ∧ q.Bounded ∧ CoreBytes.Projected bytes decode q ∧
    ∃ p stmt, CoreBytes.Projected bytes Schema.decode p ∧ interpret p = some q ∧
      Shape.site p q = some stmt ∧ Mixed.atCall p stmt = some q.plan := by
  obtain ⟨depth,j,encoded,h⟩ := source
  obtain ⟨p,seen,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,ok,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,admitSite,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have checks : Shape.connected p q = true ∧ q.Ready := by simpa [guard] using admitSite
  obtain ⟨stmt,site,plan⟩ := Shape.connected_iff.mp checks.1
  exact ⟨checks.2,bounded ok,⟨depth,j,encoded,by simp [decode,seen,ok]⟩,
    p,stmt,⟨depth,j,encoded,seen⟩,ok,site,plan⟩

theorem refused {original : Inventory} {raw : CoreBytes.Bytes} {t : Shape}
    (old : CoreBytes.Projected raw read t) (passed : Valid original.rows)
    (prior : Matches t original) (source : CoreBytes.Projected bytes read q)
    (seen : Matches q v) (fail : ¬ Valid v.rows) :
    ¬ Valid v.rows ∧ bytes ≠ raw ∧ v.rows ≠ original.rows ∧ ¬ Matches q original := by
  have rows : v.rows ≠ original.rows := fun eq => fail (eq.symm ▸ passed)
  refine ⟨fail,?_,rows,fun h => rows (seen.raw.symm.trans h.raw)⟩
  intro eq
  subst raw
  cases source.unique old
  exact rows (seen.raw.symm.trans prior.raw)

end Makoto.S1.ArrayCall

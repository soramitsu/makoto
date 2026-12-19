import CrossTotal
import CrossDecode
import CrossAlignment
import CrossNecessary

/-! The observed inventory determines whether this decoded control
structure is safe. The call sites are decoded from the same Core bytes
as the control structure. Their plans provide the actual arguments for
the frame computation and the projection disjointness row. -/
namespace Makoto.S1.Cross
open Windows Projection

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory}

theorem matches_iff (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.rows ↔ q.Safe := by
  obtain ⟨_,_,read,_⟩ := projected source
  rw [← seen.raw]
  exact Shape.iff_safe (bounded read)

def Shape.callBlock (q : Shape) : Block :=
  match q.form with
  | .branch l => branch q.n l
  | .loop l v d => loop q.n l v d
  | .recur l d => recur q.n l d

private theorem call_rows (ok : Valid q.goals) : Valid (q.callBlock.rows q) := by
  have caller := (ArrayCall.valid_append.mp ok).2
  unfold Shape.caller at caller
  unfold Shape.callBlock
  cases form : q.form with
  | branch l =>
    rw [form] at caller
    exact (ArrayCall.valid_append.mp caller).1
  | loop l v d | recur l d =>
    rw [form] at caller
    exact (ArrayCall.valid_append.mp (ArrayCall.valid_append.mp caller).1).2

private theorem call_site (q : Shape) : q.callBlock.beginSite q.boxed + 4 = q.callSite := by
  unfold Shape.callBlock Shape.callSite
  cases q.form <;> cases q.boxed <;> rfl

structure Execution (bytes : CoreBytes.Bytes) (q : Shape) (v : Inventory)
    (p : Schema.Program) (put : Schema.Stmt) : Prop where
  schema : CoreBytes.Projected bytes Schema.decode p
  shape : interpret p = some q
  inventory : Matches q v
  helper : Shape.putSite p q = some put
  adapter : Mixed.atCall p put = some (q.arg q.dst).plan
  recursive : ∀ l d, q.form = .recur l d →
    ∃ stmt, Shape.recSite p q = some stmt ∧ Mixed.atCall p stmt = some recPlan
  paths : Mixed.Paths.terms (q.callBlock.slot q) (q.arg q.dst).plan.loans =
    some [apart (q.callBlock.offset q.boxed)]
  disjoint : Valid (ArrayCall.numbered (q.callBlock.ctx q) q.callSite "disjoint"
    [apart (q.callBlock.offset q.boxed)])
  checked : ∀ (ρ : Env) (s : Frame) (k src : Nat) (xs : List Value),
    Holds ρ (q.callBlock.start q.boxed) → (ρ.lists q.callBlock.root).length = q.n →
    ρ.ints q.callBlock.index = k → Slots ρ q (q.callBlock.offset q.boxed) k →
    s src = some (.num .usize k) → src < q.dst →
    s 0 = some (.array xs) → xs.length = q.n → (∀ a ∈ xs, a.allowed .read = true) →
    ∃ u, q.bounds (q.callBlock.beginSite q.boxed) src q.dst s = some u ∧
      Mixed.Paths.Aligned (q.callBlock.slot q) ρ u (q.arg q.dst).plan.loans ∧
      Loans.pairs (Mixed.caller u (q.arg q.dst).plan) (q.arg q.dst).plan.loans = true
  correct : q.Correct

theorem decoded_execution (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∃ p put, Execution bytes q v p put := by
  obtain ⟨p,put,schema,shape,helper,adapter,recursive⟩ := connected source
  have bound := bounded shape
  have rows := call_rows (q := q) (seen.raw.symm ▸ valid)
  refine ⟨p,put,schema,shape,seen,helper,adapter,recursive,q.callBlock.terms q,?_,?_,
    Shape.correct bound ((matches_iff source seen).mp valid)⟩
  · rw [← call_site,← Block.disjointRows]
    exact fun _ mem => rows _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))
  · intro ρ s k src xs start len idx slots cursor early root size live
    exact Block.bound_pairs bound rows start len idx slots cursor early root size live

theorem released (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∀ t, CoreBytes.Projected bytes decode t → t.Correct := by
  intro t read
  cases source.unique read
  obtain ⟨_,_,run⟩ := decoded_execution source seen valid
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

end Makoto.S1.Cross

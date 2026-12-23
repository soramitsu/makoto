import WovenValid
import WovenFlow

/-! Sufficient and necessary conditions for both calls, including the
live read in between, with their exact inventory and execution. -/
namespace Makoto.S1.Woven
open Projection Windows
open Forest (callSites binding)

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory} {p : Schema.Program}

theorem matches_iff (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.rows ↔ q.Safe := by
  rw [← seen.raw,Shape.valid_iff (projected source).1]

structure Execution (bytes : CoreBytes.Bytes) (q : Shape) (v : Inventory)
    (p : Schema.Program) : Prop where
  schema : CoreBytes.Projected bytes Schema.decode p
  shape : interpret p = some q
  decoded : (p.fns[6]?).bind caller = some q
  flow : ∃ body, Parsed p q body
  inventory : Matches q v
  sites : Connected q p
  ordered : v.rows.map Row.id = WideMix.helperIds q.n ++ controlIds ++
      ((callSites p).take 2).flatMap (fun s => callIds (s.site,binding p s)) ++
      ["main::fill#s" ++ toString (19+q.n) ++ ".bounds.1"] ++
      ((callSites p).drop 2).flatMap (fun s => callIds (s.site,binding p s))
  count : v.rows.length = 7*q.n+15
  correct : CorrectRun q (replay p q)

theorem decoded_execution (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∃ p, Execution bytes q v p := by
  obtain ⟨_,p,schema,shape,sites⟩ := projected source
  refine ⟨p,schema,shape,decoded_caller shape,parsed shape,seen,sites,sites.order seen,seen.count,?_⟩
  rw [replay_eq sites]
  exact Shape.correct ((matches_iff source seen).mp valid) _ shape

theorem released (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∀ t, CoreBytes.Projected bytes decode t → t.Correct := by
  intro t read
  cases source.unique read
  exact Shape.correct ((matches_iff source seen).mp valid)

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

end Makoto.S1.Woven

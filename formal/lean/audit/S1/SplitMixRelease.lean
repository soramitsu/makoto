import SplitMixReplay
import SplitMixValid
import ForestOrder

/-! Relate the complete ordered inventory for both functions to the
arithmetic proof and execution of the actual mixed plans. -/
namespace Makoto.S1.SplitMix
open Projection Windows
open Forest (State Roots)

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory} {p : Schema.Program}

theorem matches_iff (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.rows ↔ q.Safe := by
  rw [← seen.raw,Shape.valid_iff (projected source).1]

def controlIds : List String :=
  ((List.range 6).map fun j => "main::fill#s" ++ toString j ++ ".overflow.1") ++
  ["main::fill#s7.invariant_entry.1","main::fill#s7.invariant_preserved.1",
   "main::fill#s7.termination.1","main::fill#s9.overflow.1",
   "main::fill#s12.invariant_entry.1","main::fill#s12.invariant_preserved.1",
   "main::fill#s12.termination.1","main::fill#s14.overflow.1","main::fill#s16.overflow.1"]

theorem Connected.order (link : Connected p) (seen : Matches q v) :
    v.rows.map Row.id = Forest.helperIds ++ controlIds ++
      (Forest.callSites p).flatMap (fun s => Forest.callIds (s.site,Forest.binding p s)) := by
  have eq := congrArg (List.flatMap Forest.callIds) link
  simp only [List.flatMap_map] at eq
  rw [← seen.raw,eq]
  rfl

structure Execution (bytes : CoreBytes.Bytes) (q : Shape) (v : Inventory)
    (p : Schema.Program) : Prop where
  schema : CoreBytes.Projected bytes Schema.decode p
  shape : interpret p = some q
  inventory : Matches q v
  sites : Connected p
  endpoints : ∃ fill body, p.fns[6]? = some fill ∧ fill.body = some body ∧ EndpointFlow q.u q.v body
  ordered : v.rows.map Row.id = Forest.helperIds ++ controlIds ++
    (Forest.callSites p).flatMap (fun s => Forest.callIds (s.site,Forest.binding p s))
  replayed : replay p = run
  correct : q.Correct

theorem decoded_execution (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∃ p, Execution bytes q v p := by
  obtain ⟨bound,p,schema,shape,sites⟩ := projected source
  exact ⟨p,schema,shape,seen,sites,endpoint_flow shape,sites.order seen,replay_eq shape sites,
    Shape.correct bound ((matches_iff source seen).mp valid)⟩

theorem Execution.initial (h : Execution bytes q v p) : CorrectRun q (replay p) := by
  rw [h.replayed]
  exact h.correct

theorem released (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∀ t, CoreBytes.Projected bytes decode t → t.Correct := by
  intro t read
  cases source.unique read
  obtain ⟨_,exec⟩ := decoded_execution source seen valid
  exact exec.correct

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

end Makoto.S1.SplitMix

import MultiFrameReplay
import MultiFrameValid
import ForestOrder

/-! Recover all 66 identities, both snapshot contracts and the behavior of
the actual allocator and mixed helper from accepted Core and rows. -/
namespace Makoto.S1.MultiFrame
open Projection Windows

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory} {p : Schema.Program}

theorem matches_iff (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.rows ↔ q.Safe := by
  rw [← seen.raw,Shape.valid_iff (projected source).1]

def loopIds (site : Nat) :=
  let key := "main::fill#s" ++ toString site ++ "."
  let wf := fun (k : Nat) => key ++ "spec_wf." ++ toString k
  let start := key ++ "invariant_entry."
  let back := key ++ "invariant_preserved."
  [start ++ "1",wf 1,wf 2,start ++ "2",wf 3,wf 4,start ++ "3",wf 5,wf 6,wf 7,wf 8,
   back ++ "1",wf 9,wf 10,back ++ "2",wf 11,wf 12,back ++ "3",key ++ "termination.1",
   "main::fill#s" ++ toString (site+2) ++ ".overflow.1"]

def controlIds : List String :=
  ["main::fill#d.spec_wf.1","main::fill#d.spec_wf.2","main::fill#d.spec_wf.3",
   "main::fill#d.spec_wf.4"] ++ loopIds 1 ++ loopIds 6 ++
  ["main::fill#s10.overflow.1","main::fill#s11.overflow.1"]

theorem Connected.order (link : Connected p q) (seen : Matches q v) :
    v.rows.map Row.id = Forest.helperIds ++ controlIds ++
      (Forest.callSites p).flatMap (fun s => Forest.callIds (s.site,Forest.binding p s)) ++
      ["main::fill#s24.postcondition.1","main::fill#s24.postcondition.2"] := by
  have eq := congrArg (List.flatMap Forest.callIds) link
  simp only [List.flatMap_map] at eq
  rw [← seen.raw,eq]
  rfl

structure Execution (bytes : CoreBytes.Bytes) (q : Shape) (v : Inventory)
    (p : Schema.Program) : Prop where
  schema : CoreBytes.Projected bytes Schema.decode p
  shape : interpret p = some q
  inventory : Matches q v
  sites : Connected p q
  snapshot : ∃ fill, p.fns[6]? = some fill ∧ Snapshot q fill
  ordered : v.rows.map Row.id = Forest.helperIds ++ controlIds ++
    (Forest.callSites p).flatMap (fun s => Forest.callIds (s.site,Forest.binding p s)) ++
      ["main::fill#s24.postcondition.1","main::fill#s24.postcondition.2"]
  replayed : replay p q = run q
  correct : q.Correct

theorem decoded_execution (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∃ p, Execution bytes q v p := by
  obtain ⟨bound,p,schema,shape,sites⟩ := projected source
  exact ⟨p,schema,shape,seen,sites,snapshot_flow shape,sites.order seen,
    replay_eq shape sites,
    Shape.correct bound ((matches_iff source seen).mp valid)⟩

theorem Execution.initial (h : Execution bytes q v p) : CorrectRun q (replay p q) := by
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

end Makoto.S1.MultiFrame

import ScatterMixValid
import ScatterMixReplay

/-! The ordinary plan determines the number and order of all disjoint
claims. Emit no disjoint claim for loans from different roots. -/
namespace Makoto.S1.ScatterMix
open Projection Windows
open WideMix (helperRow)
open Forest (callSites binding)

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory} {p : Schema.Program}

theorem matches_iff (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.rows ↔ q.Safe := by
  rw [← seen.raw,Shape.valid_iff (projected source).1]

def helperIds (n : Nat) := (List.range n).map fun j =>
  let s := if j = 0 then 0 else if j = 1 then 2 else 2*j+1
  "main::put#s" ++ toString s ++ ".bounds.1"

def callIds (site : Nat × Option Mixed.Plan) : List String :=
  match site.2 with
  | none => []
  | some call =>
    if call.id = 5 then
      let js := call.loans.map Loans.Loan.formal
      js.flatMap (fun j =>
        let stem := "main::fill#s" ++ toString (j+2)
        [stem ++ ".bounds.1",stem ++ ".bounds.2"]) ++
      (pairSites call.loans).zipIdx.map (fun t =>
        "main::fill#s" ++ toString site.1 ++ ".disjoint." ++ toString (t.2+1)) ++
      js.map (fun j => "main::fill#s" ++ toString site.1 ++ ".precondition." ++ toString (j+1))
    else []

theorem Connected.order (link : Connected p q) (seen : Matches q v) :
    v.rows.map Row.id = helperIds q.n ++
      (callSites p).flatMap (fun s => callIds (s.site,binding p s)) := by
  have eq := congrArg (List.flatMap callIds) link
  simp only [List.flatMap_map] at eq
  rw [← seen.raw,eq]
  simp [Shape.goals,helperRow,helperIds,plans,callIds,plan,loan,Forest.allocPlan,Function.comp_def,
    Shape.pre,Shape.rangeRows,Shape.pairRows,Shape.pairs,ArrayCall.numbered,List.zipIdx_map,row,List.map_flatMap,List.append_assoc,String.append_assoc,
    show Nat.repr 1 = "1" by rfl,show Nat.repr 2 = "2" by rfl]

theorem Matches.count (seen : Matches q v) : v.rows.length = 4*q.n + q.pairs.length := by
  have len (js : List Nat) : (js.flatMap q.rangeRows).length = 2*js.length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
        show (q.rangeRows j).length = 2 from rfl]
      omega
  rw [← seen.raw]
  simp only [Shape.goals,List.length_append,List.length_map,List.length_range,len,Shape.pairRows,
    ArrayCall.numbered,List.length_zipIdx]
  omega

structure Execution (bytes : CoreBytes.Bytes) (q : Shape) (v : Inventory)
    (p : Schema.Program) : Prop where
  schema : CoreBytes.Projected bytes Schema.decode p
  shape : interpret p = some q
  inventory : Matches q v
  sites : Connected p q
  ordered : v.rows.map Row.id = helperIds q.n ++
    (callSites p).flatMap (fun s => callIds (s.site,binding p s))
  correct : CorrectRun q (replay p)

theorem decoded_execution (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∃ p, Execution bytes q v p := by
  obtain ⟨_,p,schema,shape,sites⟩ := projected source
  exact ⟨p,schema,shape,seen,sites,sites.order seen,
    Shape.correct ((matches_iff source seen).mp valid) _ shape⟩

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

end Makoto.S1.ScatterMix

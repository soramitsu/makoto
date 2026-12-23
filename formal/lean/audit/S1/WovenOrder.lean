import WovenDecode
import WovenGoals
import SignedTreeOrder

/-! Recover the check identifiers from actual call sites and formal
order. The live bounds check separates the two groups. -/
namespace Makoto.S1.Woven
open Projection
open Cross (Vars Facts)
open Forest (callSites binding)

def ids (site : Nat) (js : List Nat) :=
  js.flatMap (fun j =>
    let stem := "main::fill#s" ++ toString (site-js.length+j)
    [stem ++ ".bounds.1",stem ++ ".bounds.2"]) ++
  js.map (fun j => "main::fill#s" ++ toString site ++ ".precondition." ++ toString (j+1))

def callIds (s : Nat × Option Mixed.Plan) : List String :=
  match s.2 with
  | some plan => if plan.id == 5 then ids s.1 (plan.loans.map Loans.Loan.formal) else []
  | none => []

def controlIds := SignedTree.loopIds 0 [false,true] ++ SignedTree.overflowIds 10 6

variable {q : Shape} {p : Schema.Program} {v : Inventory}

theorem site_order (a : Site) (vs : Vars) (hs : Facts) :
    (a.rows vs hs).map Row.id = ids (a.s.site+2+a.n) (List.range a.n) := by
  simp [Site.rows,Site.pair,Site.pre,ids,row,Function.comp_def,
    List.map_flatMap,String.append_assoc,show Nat.repr 1 = "1" by rfl,show Nat.repr 2 = "2" by rfl]

theorem Connected.order (link : Connected q p) (seen : Matches q v) :
    v.rows.map Row.id = WideMix.helperIds q.n ++ controlIds ++
      ((callSites p).take 2).flatMap (fun s => callIds (s.site,binding p s)) ++
      ["main::fill#s" ++ toString (19+q.n) ++ ".bounds.1"] ++
      ((callSites p).drop 2).flatMap (fun s => callIds (s.site,binding p s)) := by
  have fst := congrArg (fun xs => (xs.take 2).flatMap callIds) link
  have snd := congrArg (fun xs => (xs.drop 2).flatMap callIds) link
  simp only [← List.map_take,← List.map_drop,List.flatMap_map] at fst snd
  rw [← seen.raw,fst,snd]
  have helper : ((List.range q.n).map (WideMix.helperRow q.n)).map Row.id =
      WideMix.helperIds q.n := by
    simp [WideMix.helperIds,WideMix.helperRow,row,Function.comp_def,
      String.append_assoc,show Nat.repr 1 = "1" by rfl]
  simp only [Shape.goals,Dispatch.Cut.block,Shape.compute,SignedTree.prepend,Shape.calls,
    Forest.Piece.seq,Site.block,Shape.read,Shape.branch,Forest.Cursor.join,List.map_append,
    List.map_cons,List.map_nil,helper,site_order,List.append_assoc,List.cons_append,List.nil_append]
  simp only [Shape.plans,pair,List.map_nil,List.cons_append,
    List.nil_append,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    List.flatMap_cons,List.flatMap_nil,callIds,Forest.allocPlan,ScatterMix.plan,
    List.map_map,Function.comp_def,ScatterMix.loan,List.map_id_fun',List.append_nil,List.nil_append,
    show (5 == 5) = true by decide,show (8 == 5) = false by decide,if_true,Bool.false_eq_true,if_false]
  rw [show q.before.next.site = 19+q.n by rfl, show q.later.s.site = 23+q.n by
    change 19+q.n+2+2 = _; omega]
  have live (i : Nat) : "main::" ++ "fill" ++ "#s" ++ toString i ++ "." ++ "bounds" ++ "." ++
      toString 1 = "main::fill#s" ++ toString i ++ ".bounds.1" := by
    rw [show "main::" ++ "fill" ++ "#s" = "main::fill#s" by rfl]
    simp only [String.append_assoc]
    rfl
  simp only [row,live]
  rfl

theorem Matches.count (seen : Matches q v) : v.rows.length = 7*q.n+15 := by
  have width (a : Site) (vs : Vars) (hs : Facts) : (a.rows vs hs).length = 3*a.n := by
    have len (js : List Nat) : (js.flatMap (a.pair vs hs)).length = 2*js.length := by
      induction js with
      | nil => rfl
      | cons j js ih =>
        rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
          show (a.pair vs hs j).length = 2 from rfl]
        omega
    simp only [Site.rows,List.length_append,List.length_map,List.length_range,len]
    omega
  rw [← seen.raw]
  simp only [Shape.goals,Dispatch.Cut.block,Shape.compute,SignedTree.prepend,Shape.calls,
    Forest.Piece.seq,Site.block,Shape.read,Shape.branch,Forest.Cursor.join,List.length_append,
    List.length_cons,List.length_nil,List.length_map,List.length_range,width]
  change _ = 7*q.n+15
  rw [show q.before.n = q.n from rfl,show q.later.n = q.n from rfl]
  omega

end Makoto.S1.Woven

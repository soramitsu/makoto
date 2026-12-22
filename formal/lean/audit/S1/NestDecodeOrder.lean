import NestDecode
import NestGoals
import ForestOrder

/-! Only the statement counts matter for the ID list. Six Core sites
per nesting level precede the checked reads and the four collected
calls. A disjunction places its constant arm before the second pair. -/
namespace Makoto.S1.Nest
open Projection
open Forest (callSites binding exclusiveAt helperIds callIds planIds)

private def atSite (i : Nat) (kind : String) (j := 1) :=
  "main::fill#s" ++ toString i ++ "." ++ kind ++ "." ++ toString j

private def moreIds (site : Nat) : Option Extra → List String
  | none => []
  | some e =>
    let j := site + e.rhsOffset
    [atSite j "overflow",atSite (j+1) "bounds",atSite (j+3) "overflow",atSite (j+4) "bounds"]

def controls (extra : Option Extra) : Nat → List Layer → List String
  | d,[] =>
    [atSite (d*6+1) "overflow",atSite (d*6+2) "bounds",
     atSite (d*6+4) "overflow",atSite (d*6+5) "bounds"] ++ moreIds (d*6+1) extra
  | d,_::ds =>
    [atSite (d*6+2) "invariant_entry",atSite (d*6+2) "invariant_preserved",
     atSite (d*6+2) "termination",atSite (d*6+4) "overflow",atSite (d*6+6) "overflow"] ++
      controls extra (d+1) ds

def Shape.controlIds (q : Shape) := controls q.extra 0 q.layers
def Shape.postIds (q : Shape) :=
  (List.range q.posts.length).map fun j =>
    atSite (q.layers.length*6+33+q.extraSites) "postcondition" (j+1)

private theorem call_order (s : Forest.Cursor) (r i j : Nat) (g : Grid.Call)
    (vs : Cross.Vars) (hs : Cross.Facts) (dst : Nat) :
    (g.rows s r i j vs hs).map Row.id = callIds (s.site+11,some (g.plan dst)) := by
  rfl

theorem Scope.steps_order (q : Shape) (s : Scope) (layers : List Layer)
    (depth : s.depth + layers.length = q.layers.length) :
    (steps q s layers).map Row.id = controls q.extra s.depth layers ++ planIds q.plans := by
  induction layers generalizing s with
  | nil =>
    have reads : (s.guardRows q).map Row.id = controls q.extra s.depth [] := by
      rw [guardRows,List.map_append,controls]
      unfold moreRows
      cases q.extra <;> rfl
    have left : (s.firstCursor q).site+11 = 20+6*q.layers.length+q.extraSites := by
      change s.depth*6+1+8+q.extraSites+11 = _
      simp only [List.length_nil] at depth
      omega
    have right : (s.otherCursor q).site+11 = 32+6*q.layers.length+q.extraSites := by
      change s.depth*6+1+8+q.extraSites+12+11 = _
      simp only [List.length_nil] at depth
      omega
    simp only [steps,leaf,List.map_append]
    rw [reads,call_order _ _ _ _ _ _ _ (q.sizes.length+11+4*q.layers.length+q.extraSlots),
      call_order _ _ _ _ _ _ _ (q.sizes.length+25+4*q.layers.length+q.extraSlots),left,right]
    rfl
  | cons d ds ih =>
    have next : (s.push q d).depth + ds.length = q.layers.length := by
      change s.depth+1+ds.length = _
      simp only [List.length_cons] at depth
      omega
    rw [steps,List.map_append,ih _ next,controls,List.append_assoc]
    rfl

theorem Shape.core_order (q : Shape) :
    q.core.map Row.id = helperIds ++ (q.controlIds ++ planIds q.plans) := by
  rw [core,List.map_append,Scope.steps_order q q.initialScope q.layers (Nat.zero_add _)]
  rfl

theorem Shape.exit_order (q : Shape) : q.exit.map Row.id = q.postIds := by
  apply List.ext_getElem <;> simp [exit,Forest.posts,postIds,row,atSite]

theorem Shape.order (q : Shape) :
    q.goals.map Row.id = helperIds ++ (q.controlIds ++ planIds q.plans) ++ q.postIds := by
  rw [Shape.goals,List.map_append,q.core_order,q.exit_order]

variable {p : Schema.Program} {q : Shape}

theorem Connected.order {v : Inventory} (link : Connected p q) (seen : Matches q v) :
    v.rows.map Row.id = helperIds ++ (q.controlIds ++
      (callSites p).flatMap (fun s => callIds (s.site,binding p s))) ++ q.postIds := by
  have eq := congrArg (List.flatMap callIds) link
  simp only [List.flatMap_map] at eq
  rw [← seen.raw,q.order]
  exact congrArg (fun ids => helperIds ++ (q.controlIds ++ ids) ++ q.postIds) eq.symm

theorem Connected.cuts_eq (link : Connected p q) :
    q.cuts = (List.range q.sizes.length).filter
      (fun i => (callSites p).any fun s => exclusiveAt i (s.site,binding p s)) := by
  unfold Shape.cuts
  apply congrArg (fun f => (List.range q.sizes.length).filter f)
  funext i
  have eq := congrArg (fun xs => xs.any (exclusiveAt i)) link
  simpa [List.any_map,Shape.plans,exclusiveAt,Forest.allocPlan,Grid.Call.plan,Grid.Call.writes,
    Bool.or_assoc] using eq.symm

end Makoto.S1.Nest

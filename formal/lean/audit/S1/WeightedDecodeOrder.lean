import WeightedDecode
import WeightedGoals
import ForestOrder

/-! Connect the ordered rules to two independent walks over the Core
body. The first collects loop, overflow and bounds sites. The second
collects allocator and mixed helper bindings in branch order. -/
namespace Makoto.S1.Weighted
open Projection
open Forest (callSites binding exclusiveAt helperIds callIds planIds)

private def atSite (i : Nat) (kind : String) (j := 1) :=
  "main::fill#s" ++ toString i ++ "." ++ kind ++ "." ++ toString j

def Check.ids : Check → List String
  | .loop i =>
    [atSite i "invariant_entry",atSite i "invariant_preserved",atSite i "termination"]
  | .overflow i => [atSite i "overflow"]
  | .bounds i => [atSite i "bounds"]

def Shape.controlIds (q : Shape) := (controls q.guard 0 q.layers).flatMap Check.ids
def Shape.postIds (q : Shape) :=
  (List.range q.posts.length).map fun j =>
    atSite (q.layers.length*9+26+q.guard.sites) "postcondition" (j+1)

theorem Guard.rows_order (s : Scope) (g : Guard) (r site t : Nat) (vs : Cross.Vars)
    (hs : Cross.Facts) :
    (g.rows s r site t vs hs).map Row.id = (g.checksAt site).flatMap Check.ids := by
  induction g generalizing r site t vs hs with
  | cmp => rfl
  | neg a ih => rw [rows,checksAt,ih]
  | join e a b left right =>
    rw [rows,checksAt,List.map_append,List.flatMap_append,left,right]

private theorem call_order (s : Forest.Cursor) (r i j : Nat) (g : Grid.Call)
    (vs : Cross.Vars) (hs : Cross.Facts) (dst : Nat) :
    (g.rows s r i j vs hs).map Row.id = callIds (s.site+11,some (g.plan dst)) := by
  rfl

theorem Scope.steps_order (q : Shape) (s : Scope) (layers : List Layer)
    (depth : s.depth + layers.length = q.layers.length) :
    (steps q s layers).map Row.id =
      (controls q.guard s.depth layers).flatMap Check.ids ++ planIds q.plans := by
  induction layers generalizing s with
  | nil =>
    have left : (s.firstCursor q).site+11 = 13+9*q.layers.length+q.guard.sites := by
      change s.depth*9+1+1+q.guard.sites+11 = _
      simp only [List.length_nil] at depth
      omega
    have right : (s.otherCursor q).site+11 = 25+9*q.layers.length+q.guard.sites := by
      change s.depth*9+1+1+q.guard.sites+12+11 = _
      simp only [List.length_nil] at depth
      omega
    simp only [steps,leaf,guardRows,List.map_append]
    rw [Guard.rows_order,call_order _ _ _ _ _ _ _ (q.sizes.length+4+7*q.layers.length+q.guard.slots),
      call_order _ _ _ _ _ _ _ (q.sizes.length+18+7*q.layers.length+q.guard.slots),left,right]
    rfl
  | cons d ds ih =>
    have next : (s.push q d).depth + ds.length = q.layers.length := by
      change s.depth+1+ds.length = _
      simp only [List.length_cons] at depth
      omega
    rw [steps,List.map_append,ih _ next,controls,List.flatMap_append,List.append_assoc]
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
  have eq := congrArg (List.flatMap callIds) link.1
  simp only [List.flatMap_map] at eq
  rw [← seen.raw,q.order]
  exact congrArg (fun ids => helperIds ++ (q.controlIds ++ ids) ++ q.postIds) eq.symm

theorem Connected.control_order {v : Inventory} (link : Connected p q) (seen : Matches q v) :
    v.rows.map Row.id = helperIds ++ ((controlSites p).flatMap Check.ids ++
      (callSites p).flatMap (fun s => callIds (s.site,binding p s))) ++ q.postIds := by
  rw [link.2]
  exact link.order seen

theorem Connected.cuts_eq (link : Connected p q) :
    q.cuts = (List.range q.sizes.length).filter
      (fun i => (callSites p).any fun s => exclusiveAt i (s.site,binding p s)) := by
  unfold Shape.cuts
  apply congrArg (fun f => (List.range q.sizes.length).filter f)
  funext i
  have eq := congrArg (fun xs => xs.any (exclusiveAt i)) link.1
  simpa [List.any_map,Shape.plans,exclusiveAt,Forest.allocPlan,Grid.Call.plan,Grid.Call.writes,
    Bool.or_assoc] using eq.symm

end Makoto.S1.Weighted

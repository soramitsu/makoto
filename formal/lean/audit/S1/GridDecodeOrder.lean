import GridDecode
import GridGoals
import ForestOrder

/-! Recover IDs from the two countdowns, the checked guard and the
calls in Core traversal order. Each loop cuts exactly the roots with
an exclusive loan, including those written by just one arm. -/
namespace Makoto.S1.Grid
open Projection
open Forest (callSites binding exclusiveAt helperIds callIds planIds)

def controlIds :=
  ["main::fill#s1.invariant_entry.1","main::fill#s1.invariant_preserved.1",
   "main::fill#s1.termination.1","main::fill#s3.overflow.1",
   "main::fill#s6.invariant_entry.1","main::fill#s6.invariant_preserved.1",
   "main::fill#s6.termination.1","main::fill#s8.overflow.1",
   "main::fill#s10.overflow.1","main::fill#s11.bounds.1"]

def Shape.postIds (q : Shape) :=
  (List.range q.posts.length).map fun j => "main::fill#s39.postcondition." ++ toString (j+1)

theorem Shape.core_order (q : Shape) :
    q.core.map Row.id = helperIds ++ (controlIds ++ planIds q.plans) := by
  rfl

theorem Shape.exit_order (q : Shape) : q.exit.map Row.id = q.postIds := by
  apply List.ext_getElem <;> simp [exit,Forest.posts,postIds,row]
  intro _ _
  rfl

theorem Shape.order (q : Shape) :
    q.goals.map Row.id = helperIds ++ (controlIds ++ planIds q.plans) ++ q.postIds := by
  rw [Shape.goals,List.map_append,q.core_order,q.exit_order]

variable {p : Schema.Program} {q : Shape}

theorem Connected.order {v : Inventory} (link : Connected p q) (seen : Matches q v) :
    v.rows.map Row.id = helperIds ++ (controlIds ++
      (callSites p).flatMap (fun s => callIds (s.site,binding p s))) ++ q.postIds := by
  have eq := congrArg (List.flatMap callIds) link
  simp only [List.flatMap_map] at eq
  rw [← seen.raw,q.order]
  exact congrArg (fun ids => helperIds ++ (controlIds ++ ids) ++ q.postIds) eq.symm

theorem Connected.cuts_eq (link : Connected p q) :
    q.cuts = (List.range q.sizes.length).filter
      (fun i => (callSites p).any fun s => exclusiveAt i (s.site,binding p s)) := by
  unfold Shape.cuts
  apply congrArg (fun f => (List.range q.sizes.length).filter f)
  funext i
  have eq := congrArg (fun xs => xs.any (exclusiveAt i)) link
  simpa [List.any_map,Shape.plans,exclusiveAt,Forest.allocPlan,Call.plan,Call.writes,
    Bool.or_assoc] using eq.symm

end Makoto.S1.Grid

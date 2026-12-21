import DispatchDecode
import DispatchGoals
import ForestOrder

/-! The position of a continuation depends on the entire nested body.
Recover the identities of all generated obligations from statement
sites, retaining the actual order of loops and calls. -/
namespace Makoto.S1.Dispatch
open Projection
open Forest (Cursor Piece callSites binding exclusiveAt helperIds)

private def atSite (i : Nat) (kind : String) (j := 1) :=
  "main::fill#s" ++ toString i ++ "." ++ kind ++ "." ++ toString j

def Check.ids : Check → List String
  | .loop i =>
    [atSite i "invariant_entry",atSite i "invariant_preserved",atSite i "termination"]
  | .overflow i => [atSite i "overflow"]
  | .bounds i => [atSite i "bounds"]
  | .range i => [atSite i "bounds",atSite i "bounds" 2]
  | .helper i => [atSite i "precondition",atSite i "precondition" 2,atSite i "precondition" 3]

theorem Code.next_site (c : Code) (ns : List Nat) (i d : Nat) (s : Cursor) :
    (c.gen ns i d s).next.site = s.site + c.sites := by
  induction c generalizing i d s with
  | done => rfl
  | call _ _ ih => simp only [gen,Piece.seq,ih,Cursor.step,sites,Nat.add_assoc]
  | loop _ _ _ _ a b =>
    simp only [gen,Piece.seq,b,Cut.outside,a,Cut.inside,sites,Nat.add_assoc]

  | branch _ _ _ _ _ _ a b h =>
    simp only [gen,Piece.seq,h,Cursor.join,Forest.merge,b,a,load,Cursor.enter,sites,← Nat.add_assoc]

theorem Code.order (c : Code) (ns : List Nat) (i d : Nat) (s : Cursor)
    (vs : Cross.Vars) (hs : Cross.Facts) :
    ((c.gen ns i d s).emit vs hs).map Row.id = (c.checksAt s.site).flatMap Check.ids := by
  induction c generalizing i d s vs hs with
  | done => rfl
  | call g more ih =>
    simp only [gen,Piece.seq,Cursor.single,List.map_append,ih,checksAt,List.flatMap_append]
    rfl
  | loop _ _ _ _ a b =>
    simp only [gen,Piece.seq,Cut.block,List.map_append,a,b,Cut.outside,next_site,
      Cut.inside,checksAt,List.flatMap_append,List.append_assoc]
    rfl

  | branch _ _ _ _ _ _ a b h =>
    simp only [gen,Piece.seq,List.map_append,Cursor.join,a,b,h,Forest.merge,next_site,
      load,Cursor.enter,checksAt,List.flatMap_append,List.append_assoc]
    rfl

def Shape.postIds (q : Shape) :=
  (List.range q.posts.length).map fun j => atSite q.code.sites "postcondition" (j+1)

theorem Shape.exit_order (q : Shape) : q.exit.map Row.id = q.postIds := by
  apply List.ext_getElem <;>
    simp [exit,Forest.posts,postIds,row,atSite,piece,Code.next_site,startCursor]

theorem Shape.order (q : Shape) :
    q.goals.map Row.id = helperIds ++ (q.code.checksAt 0).flatMap Check.ids ++ q.postIds := by
  rw [goals,List.map_append,List.map_append,q.exit_order]
  unfold piece
  rw [Code.order]
  rfl

variable {p : Schema.Program} {q : Shape}

theorem Connected.order {v : Inventory} (link : Connected p q) (seen : Matches q v) :
    v.rows.map Row.id = helperIds ++ (bodySites p).flatMap Check.ids ++ q.postIds := by
  rw [← seen.raw,q.order,link.2]

theorem Code.writes_eq (c : Code) (n dst site i : Nat) :
    c.writes i = (c.plans n dst site).any (fun a => exclusiveAt i (a.1,some a.2)) := by
  induction c generalizing dst site with
  | done => rfl
  | call g more ih =>
    rw [writes,ih (dst+14) (site+12)]
    simp [plans,exclusiveAt,Forest.allocPlan,Forest.Call.plan,Bool.or_assoc]
  | loop _ _ _ _ a b =>
    simp only [writes,plans,List.any_append,← a,← b]

  | branch _ _ _ _ _ _ a b h =>
    simp only [writes,plans,List.any_append,← a,← b,← h,Bool.or_assoc]

theorem Connected.cuts_eq (link : Connected p q) :
    cuts q.sizes.length q.code = (List.range q.sizes.length).filter
      (fun i => (callSites p).any fun s => exclusiveAt i (s.site,binding p s)) := by
  unfold cuts
  apply congrArg (fun f => (List.range q.sizes.length).filter f)
  funext i
  have eq := congrArg (fun xs => xs.any (exclusiveAt i)) link.1
  simp only [Shape.plans,List.any_map] at eq
  exact (q.code.writes_eq q.sizes.length (q.sizes.length+3) 0 i).trans eq.symm

end Makoto.S1.Dispatch

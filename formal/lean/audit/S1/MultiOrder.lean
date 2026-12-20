import MultiGoals
import MultiDecode

/-! An independent enumeration of the actual Core calls accounts for
all bounds IDs, in order, even below a guard and after a skipped arm. -/
namespace Makoto.S1.Multi
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

variable {p : Schema.Program} {q : Shape} {v : Inventory}

def boundsIds (rows : List Row) :=
  rows.filterMap fun r => if r.kind == "bounds" then some r.id else none

def callIds (s : Nat × Option Mixed.Plan) : List String :=
  match s.2 with
  | some plan => if plan.id == 5 then
      ["main::fill#s" ++ toString (s.1-2) ++ ".bounds.1",
       "main::fill#s" ++ toString (s.1-1) ++ ".bounds.1"]
    else []
  | none => []

theorem bounds_append (a b : List Row) :
    boundsIds (a ++ b) = boundsIds a ++ boundsIds b := by
  simp [boundsIds]

theorem Code.cursor (c : Code) (s : Cursor) (i : Nat) :
    (c.gen i s).next.site = s.site + c.sites ∧
      (c.gen i s).next.temp = s.temp + c.temps := by
  induction c generalizing s with
  | done => exact ⟨rfl,rfl⟩
  | call rev fixed more ih =>
    simp only [gen,Piece.seq,(ih _).1,(ih _).2,Cursor.single,sites,temps,Nat.add_assoc,and_self]
  | guard cap yes more inside ih =>
    simp only [gen,Piece.seq,(ih _).1,(ih _).2,Cursor.choose,(inside _).1,(inside _).2,
      Cursor.enter,sites,temps,Nat.add_assoc,and_self]

def planIds (cs : List (Nat × Mixed.Plan)) : List String :=
  cs.flatMap fun c => callIds (c.1,some c.2)

theorem Code.order (c : Code) (i offset : Nat) (s : Cursor) (vs : Vars) (hs : Facts) :
    boundsIds ((c.gen i s).emit vs hs) = planIds (c.calls (offset+s.temp) s.site) := by
  induction c generalizing s vs hs with
  | done => rfl
  | call rev fixed more ih =>
    rw [gen,calls]
    simp only [Piece.seq,bounds_append,ih]
    rw [show offset+(s.single i rev fixed).next.temp = offset+s.temp+2 by
      simp [Cursor.single,Nat.add_assoc]]
    simp [Cursor.single,boundsIds,row,callIds,planIds,putPlan,String.append_assoc,show Nat.repr 1 = "1" by rfl]
  | guard cap yes more inside ih =>
    let b := yes.gen i s.enter
    let a := s.choose i cap b
    have eq : a.next.site = s.site+2+yes.sites := (yes.cursor s.enter i).1
    have tmp : offset+a.next.temp = offset+s.temp+1+yes.temps := by
      change offset+(yes.gen i s.enter).next.temp = _
      rw [(yes.cursor s.enter i).2]
      simp [Cursor.enter,Nat.add_assoc]
    rw [gen,calls]
    simp only [Piece.seq,bounds_append,ih]
    rw [eq,tmp]
    unfold Cursor.choose
    simp only [inside,planIds,List.flatMap_append]
    rw [show offset+s.enter.temp = offset+s.temp+1 by simp [Cursor.enter,Nat.add_assoc]]
    rfl

theorem Shape.order (q : Shape) : boundsIds q.goals = planIds q.calls := by
  unfold Shape.goals Shape.calls
  cases q.form with
  | branch l =>
    simp only [bounds_append]
    rw [Code.order _ 2 4]
    exact List.append_nil _ |>.trans (congrArg planIds (List.append_nil _).symm)
  | loop l v d =>
    simp only [bounds_append]
    rw [Code.order _ 10 5]
    exact List.append_nil _ |>.trans (congrArg planIds (List.append_nil _).symm)
  | recur l d =>
    simp only [bounds_append]
    rw [Code.order _ 5 5]
    simp only [planIds,List.flatMap_append]
    simp only [List.append_assoc]
    change planIds (q.code.calls 6 3) ++ ([] ++ []) = planIds (q.code.calls 6 3) ++ []
    rfl

theorem Connected.order (link : Connected p q) (seen : Matches q v) :
    boundsIds v.rows = (callSites p).flatMap (fun s => callIds (s.site,Mixed.atCall p s)) := by
  have eq := congrArg (List.flatMap callIds) link
  simp only [List.flatMap_map] at eq
  rw [← seen.raw,q.order]
  exact eq.symm

end Makoto.S1.Multi

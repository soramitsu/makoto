import ChainOuter
import ChainDecode

/-! Account for the ordered bounds and precondition IDs using the call
statements collected independently of the symbolic obligation cursor. -/
namespace Makoto.S1.Chain
open Projection

def accessIds (rows : List Row) : List String :=
  rows.filterMap fun r =>
    if r.kind == "bounds" || r.kind == "precondition" then some r.id else none

def helperIds := ["main::put#s0.bounds.1","main::put#s1.bounds.1","main::put#s4.bounds.1"]

private def checks (i : Nat) :=
  ["main::fill#s" ++ toString i ++ ".bounds.1","main::fill#s" ++ toString i ++ ".bounds.2"]

private def pre (i j : Nat) :=
  "main::fill#s" ++ toString i ++ "." ++ "precondition" ++ "." ++ toString j

def callIds (s : Nat × Option Mixed.Plan) : List String :=
  match s.2 with
  | some plan =>
    match plan.id with
    | 5 => checks (s.1-3) ++ checks (s.1-2) ++ checks (s.1-1) ++ [pre s.1 1,pre s.1 2,pre s.1 3]
    | 6 => [pre s.1 1]
    | _ => []
  | none => []

def planIds (cs : List (Nat × Mixed.Plan)) : List String :=
  cs.flatMap fun c => callIds (c.1,some c.2)

theorem access_append (a b : List Row) :
    accessIds (a ++ b) = accessIds a ++ accessIds b := by simp [accessIds]

theorem Cursor.order (s : Cursor) (g : Call) (vs : Cross.Vars) (hs : Cross.Facts) (dst : Nat) :
    accessIds (s.rows g vs hs) = callIds (s.site+5,some (g.plan dst)) := by
  simp [rows,tests,accessIds,row,callIds,Call.plan,checks,pre,String.append_assoc,
    show Nat.repr 1 = "1" by rfl,show Nat.repr 2 = "2" by rfl,show Nat.repr 3 = "3" by rfl]

theorem emit_order (cs : List Call) (s : Cursor) (vs : Cross.Vars) (hs : Cross.Facts) (dst : Nat) :
    accessIds (emit s cs vs hs) = planIds (plans cs dst s.site) := by
  induction cs generalizing s vs hs dst with
  | nil => rfl
  | cons g gs ih =>
    rw [emit,access_append,s.order g vs hs dst,ih _ _ _ (dst+8)]
    rfl

theorem last_site (s : Cursor) (cs : List Call) : (s.last cs).site = s.site + 6*cs.length := by
  induction cs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change ((s.next g).last gs).site = _
    rw [ih]
    simp only [List.length_cons,Cursor.next,Nat.mul_add,Nat.mul_one]
    omega

theorem Shape.order (q : Shape) : accessIds q.goals = helperIds ++ planIds q.plans := by
  rw [Shape.goals,access_append,show accessIds helper = helperIds by rfl]
  congr 1
  unfold Shape.caller Shape.plans
  cases q.form with
  | branch l =>
    simp only [access_append,List.append_nil]
    rw [emit_order _ _ _ _ 6]
    exact List.append_nil _
  | loop l v d =>
    simp only [access_append,List.append_nil]
    rw [emit_order _ _ _ _ 8]
    exact List.append_nil _
  | recur l d =>
    simp only [access_append]
    rw [emit_order _ _ _ _ 7,last_site]
    simp only [planIds,List.flatMap_append,List.append_assoc]
    rfl

theorem Connected.order {p : Schema.Program} {q : Shape} {v : Inventory}
    (link : Connected p q) (seen : Matches q v) :
    accessIds v.rows = helperIds ++ (callSites p).flatMap (fun s => callIds (s.site,binding p s)) := by
  have eq := congrArg (List.flatMap callIds) link
  simp only [List.flatMap_map] at eq
  rw [← seen.raw,q.order]
  exact congrArg (helperIds ++ ·) eq.symm

end Makoto.S1.Chain

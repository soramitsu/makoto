import SignedTreeGoals
import SignedTreeDecode
import ForestOrder

/-! The decoded loop spine determines the control rows. Signed
operations and casts precede allocation. Only the helper contributes
range and precondition rows, in argument order. -/
namespace Makoto.S1.SignedTree
open Projection
open Cross (Vars Facts)

private def siteId (j : Nat) (kind : String) (k := 1) :=
  "main::fill#s" ++ toString j ++ "." ++ kind ++ "." ++ toString k

def callIds (s : Nat × Option Mixed.Plan) : List String :=
  match s.2 with
  | some plan =>
    if plan.id = 5 then
      [siteId (s.1-3) "bounds",siteId (s.1-3) "bounds" 2,
       siteId (s.1-2) "bounds",siteId (s.1-2) "bounds" 2,
       siteId (s.1-1) "bounds",siteId (s.1-1) "bounds" 2,
       siteId s.1 "precondition",siteId s.1 "precondition" 2,siteId s.1 "precondition" 3]
    else []
  | none => []

def overflowIds (i : Nat) : Nat → List String
  | 0 => []
  | n+1 => siteId i "overflow" :: overflowIds (i+1) n

def opIds (i : Nat) : List Op → List String
  | [] => []
  | o::ops => siteId i o.kind :: opIds (i+1) ops

def loopIds (d : Nat) : List Bool → List String
  | [] => []
  | _::bs =>
    [siteId (5*d+1) "invariant_entry",siteId (5*d+1) "invariant_preserved",
      siteId (5*d+1) "termination",siteId (5*d+3) "overflow"] ++ loopIds (d+1) bs

variable {q : Shape} {v : Inventory} {p : Schema.Program}

theorem cast_order (q : Shape) (j n : Nat) (vs : Vars) (hs : Facts) :
    ((q.casts j n).emit vs hs).map Row.id =
      overflowIds (5*q.loops.length+q.ops.length+j) n ++ callIds (q.site+5,some q.plan) := by
  induction n generalizing j vs hs with
  | zero =>
    simp [Shape.casts,Shape.call,Shape.ranges,Shape.pair,callIds,Shape.plan,siteId,row,overflowIds]
  | succ n ih =>
    simp only [Shape.casts,prepend,List.map_cons,overflowIds,List.cons_append,ih]
    rfl

theorem op_order (q : Shape) (i : Nat) (ops : List Op) (vs : Vars) (hs : Facts) :
    ((q.opsBlock i ops).emit vs hs).map Row.id =
      opIds (5*q.loops.length+i) ops ++
      (overflowIds (5*q.loops.length+q.ops.length) 6 ++ callIds (q.site+5,some q.plan)) := by
  induction ops generalizing i vs hs with
  | nil => exact cast_order q 0 6 vs hs
  | cons o ops ih =>
    simp only [Shape.opsBlock,prepend,List.map_cons,opIds,
      List.cons_append,ih]
    rfl

theorem nest_order (q : Shape) (d : Nat) (bs : List Bool) (vs : Vars) (hs : Facts) :
    ((q.nest d bs).emit vs hs).map Row.id = loopIds d bs ++
      (opIds (5*q.loops.length) q.ops ++
        (overflowIds (5*q.loops.length+q.ops.length) 6 ++ callIds (q.site+5,some q.plan))) := by
  induction bs generalizing d vs hs with
  | nil => exact op_order q 0 q.ops vs hs
  | cons b bs ih =>
    simp only [Shape.nest,Dispatch.Cut.block,List.map_append,loopIds,ih,List.append_assoc]
    rfl

def Shape.controlIds (q : Shape) := loopIds 0 q.loops ++
  opIds (5*q.loops.length) q.ops ++ overflowIds (5*q.loops.length+q.ops.length) 6

theorem Connected.order (link : Connected q p) (seen : Matches q v) :
    v.rows.map Row.id = Forest.helperIds ++ q.controlIds ++
      (Forest.callSites p).flatMap (fun s => callIds (s.site,Forest.binding p s)) := by
  have eq := congrArg (List.flatMap callIds) link
  simp only [List.flatMap_map] at eq
  rw [← seen.raw,Shape.goals,List.map_append,nest_order,eq]
  simp only [Shape.controlIds,List.append_assoc]
  rfl

end Makoto.S1.SignedTree

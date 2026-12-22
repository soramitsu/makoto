import ForestFlow
import ForestDecode

/-! Recover the entire identity list from the outer control and the
independently collected Core calls. Each helper has six additions and
three range checks immediately before it. The two arms of a branch
occupy consecutive intervals, even when one arm will not execute. -/
namespace Makoto.S1.Forest
open Projection

def helperIds := ["main::put#s0.bounds.1","main::put#s1.bounds.1","main::put#s4.bounds.1"]

def Form.controlIds : Form → List String
  | .straight _ => []
  | .loop .. => ["main::fill#s1.invariant_entry.1","main::fill#s1.invariant_preserved.1",
    "main::fill#s1.termination.1","main::fill#s3.overflow.1"]
  | .recur _ => ["main::fill#s2.overflow.1"]

private def atSite (i : Nat) (kind : String) (j := 1) :=
  "main::fill#s" ++ toString i ++ "." ++ kind ++ "." ++ toString j

private def checks (j : Nat) :=
  [atSite j "overflow",atSite (j+1) "overflow",atSite (j+2) "bounds",atSite (j+2) "bounds" 2]

def callIds (s : Nat × Option Mixed.Plan) : List String :=
  match s.2 with
  | some plan =>
    match plan.id with
    | 5 => checks (s.1-9) ++ checks (s.1-6) ++ checks (s.1-3) ++
      [atSite s.1 "precondition",atSite s.1 "precondition" 2,atSite s.1 "precondition" 3]
    | 6 => [atSite s.1 "precondition",atSite s.1 "termination"]
    | _ => []
  | none => []

def planIds (cs : List (Nat × Mixed.Plan)) : List String :=
  cs.flatMap fun c => callIds (c.1,some c.2)

theorem Cursor.order (s : Cursor) (n i : Nat) (g : Call) (vs : Cross.Vars) (hs : Cross.Facts)
    (dst : Nat) :
    (s.rows n i g vs hs).map Row.id = callIds (s.site+11,some (g.plan dst)) := by
  simp [rows,Arg.rows,row,callIds,Call.plan,checks,atSite,Nat.add_assoc]

theorem Code.next_site (c : Code) (n i : Nat) (s : Cursor) :
    (c.gen n i s).next.site = s.site + c.sites := by
  induction c generalizing s with
  | done => simp [gen,sites]
  | call g more ih =>
    simp only [gen,Piece.seq,ih,Cursor.step,sites,Nat.add_assoc]
  | branch _ y z more a b d =>
    simp only [gen,Piece.seq,Cursor.join,merge,d,b,a,Cursor.enter,sites,Nat.add_assoc]

theorem Code.order (c : Code) (n i : Nat) (s : Cursor) (vs : Cross.Vars) (hs : Cross.Facts)
    (dst : Nat) :
    ((c.gen n i s).emit vs hs).map Row.id = planIds (c.plans n dst s.site) := by
  induction c generalizing s vs hs dst with
  | done => rfl
  | call g more ih =>
    simp only [gen,Piece.seq,Cursor.single,List.map_append]
    rw [s.order n i g _ _ dst,ih _ _ _ (dst+14)]
    rfl
  | branch t y z more a b d =>
    simp only [gen,Piece.seq,Cursor.join,List.map_append]
    rw [a _ _ _ (dst+1),b _ _ _ (dst+1+y.slots),d _ _ _ (dst+1+y.slots+z.slots)]
    simp only [plans,merge,next_site,Cursor.enter,planIds,List.flatMap_append]

theorem Shape.core_order (q : Shape) :
    q.core.map Row.id = helperIds ++ (q.form.controlIds ++ planIds q.plans) := by
  rw [Shape.core,List.map_append,show Chain.helper.map Row.id = helperIds by rfl]
  congr 1
  unfold Shape.caller Shape.plans
  cases q.form with
  | straight l =>
    exact q.code.order _ _ _ _ _ (q.sizes.length+2)
  | loop l v =>
    simp only [List.map_append]
    rw [q.code.order _ _ _ _ _ (q.sizes.length+5)]
    rfl
  | recur l =>
    simp only [List.map_append]
    rw [q.code.order _ _ _ _ _ (q.sizes.length+4),Code.next_site]
    simp only [planIds,List.flatMap_append,List.append_assoc]
    rfl

-- Number the postconditions at the return site. The recursive caller
-- has one extra call after the last statement of the guarded block.
def Shape.postIds (q : Shape) :=
  let last := match q.form with
    | .straight _ => q.code.sites
    | .loop .. => 5+q.code.sites
    | .recur _ => 3+q.code.sites+1
  (List.range q.posts.length).map fun j => atSite last "postcondition" (j+1)

private theorem posts_order (ps : List (Nat × Nat)) (site : Nat) (rs : Nat → Nat)
    (vs : Cross.Vars) (hs : Cross.Facts) :
    (posts ps site rs vs hs).map Row.id =
      (List.range ps.length).map (fun j => atSite site "postcondition" (j+1)) := by
  apply List.ext_getElem <;> simp [posts,row,atSite]

theorem Shape.exit_order (q : Shape) : q.exit.map Row.id = q.postIds := by
  unfold Shape.exit Shape.postIds
  cases q.form <;> simp only [posts_order,Code.next_site,start,loop,recur,Nat.zero_add]

theorem Shape.order (q : Shape) :
    q.goals.map Row.id = helperIds ++ (q.form.controlIds ++ planIds q.plans) ++ q.postIds := by
  rw [Shape.goals,List.map_append,q.core_order,q.exit_order]

theorem Connected.order {p : Schema.Program} {q : Shape} {v : Inventory}
    (link : Connected p q) (seen : Matches q v) :
    v.rows.map Row.id = helperIds ++ (q.form.controlIds ++
      (callSites p).flatMap (fun s => callIds (s.site,binding p s))) ++ q.postIds := by
  have eq := congrArg (List.flatMap callIds) link
  simp only [List.flatMap_map] at eq
  rw [← seen.raw,q.order]
  exact congrArg (fun ids => helperIds ++ (q.form.controlIds ++ ids) ++ q.postIds) eq.symm

-- Inspect the decoded argument modes independently of the symbolic
-- cursor. A shared-only root is absent, even if it is read repeatedly.
def exclusiveAt (i : Nat) : Nat × Option Mixed.Plan → Bool
  | (_,some plan) => plan.loans.any fun loan => loan.exclusive && loan.place.root == i
  | _ => false

theorem Code.writes_eq (c : Code) (n dst site i : Nat) :
    c.writes i = (c.plans n dst site).any (fun a => exclusiveAt i (a.1,some a.2)) := by
  induction c generalizing dst site with
  | done => rfl
  | call g more ih =>
    rw [writes,ih (dst+14) (site+12)]
    simp [plans,exclusiveAt,allocPlan,Call.plan,Bool.or_assoc]
  | branch _ y z more a b d =>
    simp only [writes,plans,List.any_append,← a,← b,← d]

theorem Connected.cuts_eq {p : Schema.Program} {q : Shape} {l v : Nat}
    (link : Connected p q) (form : q.form = .loop l v) :
    cuts q.sizes.length q.code = (List.range q.sizes.length).filter
      (fun i => (callSites p).any fun s => exclusiveAt i (s.site,binding p s)) := by
  unfold cuts
  apply congrArg (fun f => (List.range q.sizes.length).filter f)
  funext i
  have eq := congrArg (fun xs => xs.any (exclusiveAt i)) link
  simp only [Shape.plans,form,List.any_map] at eq
  exact (q.code.writes_eq q.sizes.length (q.sizes.length+5) 5 i).trans eq.symm

end Makoto.S1.Forest

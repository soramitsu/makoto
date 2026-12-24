import CounterGoalOps

/-! Generate the outer loop goals, nested exits and call contracts.
    At a continue use the invariant and variant of the actual target
    loop. At a break merge the two possible exits under a fresh flag. -/
namespace Makoto.S1.Counter.Goals
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

structure Header where
  inv : Schema.Spec
  measure : Schema.Spec
  before : Term

def preserved (d : Fn) (s : Cursor) (site : Nat) (outer : Header) : Option (List Goal) := do
  let assertion ← s.formula outer.inv
  let after ← s.formula outer.measure
  let smaller := both (le (num 0) outer.before) (lt after outer.before)
  return [d.goal s site "invariant_preserved" 1 assertion,
    d.goal (s.assume assertion) site "termination" 1 smaller]

def modified (ss : List Schema.Stmt) : List Nat :=
  ss.flatMap fun stmt => match stmt.kind with
    | .Assign q _ => [q.localId]
    | .Call _ _ args _ => args.filterMap fun arg => match arg with
      | .Mut q => some q.localId
      | _ => none
    | _ => []

def forget (d : Fn) (s : Cursor) (writes : List Nat) : Option Cursor :=
  (List.range d.f.locals.length).foldlM (fun (u : Cursor) i => do
    if writes.contains i then return (← u.define d i).1
    return u) s

structure Loop where
  entry : Goal
  header : Header
  tested : Cursor
  condition : Term
  body : List Schema.Stmt

def prepare (d : Fn) (s : Cursor) (stmt : Schema.Stmt) (writes : List Nat) :
    Option Loop := do
  let .While head test [clause] [variant] body false := stmt.kind | none
  let entry := d.goal s stmt.site "invariant_entry" 1 (← s.formula clause.prop)
  let arbitrary ← forget d s writes
  let initial := arbitrary.assume (← arbitrary.formula clause.prop)
  let header : Header := ⟨clause.prop,variant,← initial.formula variant⟩
  let ([],tested) ← straight d initial head | none
  return ⟨entry,header,tested,← tested.term test,body⟩

def guarded (test : Term) (facts : List Term) := facts.map (implies test)

def Cursor.implications (s : Cursor) (test : Term) (first : Nat) : Cursor :=
  {s with ctx := {s.ctx with hyps := s.ctx.hyps.take (first+1) ++ guarded test (s.ctx.hyps.drop (first+1))}}

def joinExit (d : Fn) (site root : Nat) (loop : Loop) (branch : Cursor) : Option Cursor := do
  let base := loop.tested
  let added := branch.ctx.hyps.drop base.ctx.hyps.length
  let (tagged,exitCode) := branch.bind ("ex" ++ toString site) plainInt none false
  let left := equal exitCode (num 0)
  let right := equal exitCode (num 1)
  let hyps := base.ctx.hyps ++ [either left right,implies left (equal loop.condition (flag false))] ++
    guarded right added
  let merged := {tagged with ctx := {tagged.ctx with hyps}}
  let (joined,final) ← merged.define d root none false
  let x ← base.current root
  let y ← branch.current root
  return (joined.assume (implies left (equal final x))).assume (implies right (equal final y))

def inner (d : Fn) (s : Cursor) (outer : Header) (stmt : Schema.Stmt) : Option Work := do
  let .While _ _ _ _ [_,⟨.If _ [call,_] _,_,_⟩] _ := stmt.kind | none
  let [root] := modified [call] | none
  let head ← prepare d s stmt [root]
  let [test,⟨.If cond [send,⟨.Break 0,_,_⟩] [⟨.Continue 1,site,_⟩],_,_⟩] := head.body | none
  let yes := head.tested.assume (equal head.condition (flag true))
  let ([],checked) ← step d yes test | none
  let split ← checked.term cond
  let ([],branch) ← step d (checked.assume (equal split (flag true))) send | none
  let back ← preserved d (checked.assume (equal split (flag false))) site outer
  return (head.entry :: back,← joinExit d stmt.site root head branch)

def tail (d : Fn) (outer : Header) :
    Nat → Cursor → List Schema.Stmt → Option Work
  | 0,_,_ => none
  | _+1,s,[] => some ([],s)
  | n+1,s,⟨.If cond yes [⟨.Continue 0,site,_⟩],_,_⟩::rest => do
    let test ← s.term cond
    let premise := equal test (flag true)
    let (body,t) ← tail d outer n (s.assume premise) yes
    let otherwise ← preserved d (s.assume (equal test (flag false))) site outer
    let (more,u) ← tail d outer n (t.implications premise s.ctx.hyps.length) rest
    return (body ++ otherwise ++ more,u)
  | n+1,s,x::rest => do
    let (body,t) ← match x.kind with
      | .While .. => inner d s outer x
      | _ => step d s x
    let (more,u) ← tail d outer n t rest
    return (body ++ more,u)

def loopTest (x : Schema.Stmt) :=
  match x.kind with | .While .. => true | _ => false

def countGoals (d : Fn) (fuel : Nat) (s : Cursor) (code : List Schema.Stmt) :
    Option (List Goal) := do
  let before := code.takeWhile fun x => !loopTest x
  let outer::exitPart := code.drop before.length | none
  let .While _ _ _ _ body _ := outer.kind | none
  let (early,t) ← straight d s before
  let head ← prepare d t outer (modified body)
  let running := head.tested.assume (equal head.condition (flag true))
  let (bodyGoals,after) ← tail d head.header fuel running head.body
  let back ← preserved d after outer.site head.header
  let exhausted := head.tested.assume (equal head.condition (flag false))
  let (last,_) ← straight d {exhausted with fresh := after.fresh} exitPart
  return early ++ [head.entry] ++ back ++ bodyGoals ++ last

theorem order {d : Fn} {s : Cursor} {site : Nat} {outer : Header} {gs : List Goal}
    (ok : preserved d s site outer = some gs) :
    ∃ test after, s.formula outer.inv = some test ∧ s.formula outer.measure = some after ∧
      gs = [d.goal s site "invariant_preserved" 1 test,
        d.goal (s.assume test) site "termination" 1
          (both (le (num 0) outer.before) (lt after outer.before))] := by
  simp only [preserved,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,read,_,target,rfl⟩ := ok
  exact ⟨_,_,read,target,rfl⟩

#print axioms order
end Makoto.S1.Counter.Goals

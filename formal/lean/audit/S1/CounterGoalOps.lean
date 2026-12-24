import CounterGoalScope

/-! Read bounds, disjointness, preconditions, postconditions and byte
    updates from the original instruction and caller/callee local maps.
    The selector is chosen before looking at any serialized evidence. -/
namespace Makoto.S1.Counter.Goals
open NativeProof EvidenceSource
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

abbrev Work := List Goal × Cursor

def selector (d : Fn) (s : Cursor) (q : Schema.Place) (x : Term) : Selector :=
  if s.alias q.localId then .congruence else
  match d.ty q.localId with
  | some (.Slice _) => .direct
  | some (.Array ..) => if s.prior.contains x.text then .direct else .bounds
  | _ => .bounds

def bounds (d : Fn) (s : Cursor) (site slot : Nat) (index : Schema.Operand)
    (q : Schema.Place) : Option Work := do
  let base ← s.read d q
  let pos ← s.term index
  let claim := lt pos (size base)
  let row := d.goal s site "bounds" 1 claim (selector d s q base)
  let (t,x) ← s.define d slot (some pos)
  return ([row],{t.assume (lt x (size base)) with prior := base.text :: t.prior})

def interval (d : Fn) (s : Cursor) (site : Nat) (q : Schema.Place)
    (lo hi : Schema.Operand) (i j : Nat) : Option Work := do
  let base ← s.read d q
  let x ← s.term lo
  let y ← s.term hi
  let l := d.goal s site "bounds" 1 (le x y)
  let r := d.goal s site "bounds" 2 (le y (size base)) (selector d s q base)
  let (t,a) ← s.define d i (some x)
  let (u,b) ← t.define d j (some y)
  return ([l,r],(u.assume (le a b)).assume (le b (size base)))

def argument (d : Fn) (s : Cursor) : Schema.Arg → Option Term
  | .Value arg => s.term arg
  | .Mut place | .Shared place => s.read d place
  | _ => none

def separation (s : Cursor) : List Schema.Proj → List Schema.Proj → Option (Option Term)
  | .Field i::left,.Field j::right => if i = j then separation s left right else some none
  | [.Range lo hi],[.Index i] => do
    let x ← s.current i
    return some (either (lt x (← s.current lo)) (le (← s.current hi) x))
  | [.Index i],[.Index j] => return some (bin "ne" "≠" (← s.current i) (← s.current j))
  | _,_ => none

def place : Schema.Arg → Option Schema.Place
  | .Mut q | .Shared q => some q
  | _ => none

def disjoint (s : Cursor) (args : List Schema.Arg) : Option (List Term) := do
  let refs := args.filterMap place
  let pairs := refs.zipIdx.flatMap fun (x,i) => (refs.drop (i+1)).map (x,·)
  let clauses ← pairs.mapM fun (a,b) => do
    if a.localId != b.localId then return none
    separation s a.proj b.proj
  return clauses.filterMap id

def preconditions (d : Fn) (s : Cursor) (site : Nat) (callee : Schema.Func)
    (actual : List Term) : Option (List Goal) :=
  callee.requires.zipIdx.mapM fun (c,j) => do
    let term ← spec (fun i => actual[i]?) none 32 c.prop
    let prepared := (Loans.Nested.Borrow.positive c).isSome
    return d.goal s site "precondition" (j+1) term .direct prepared

def writeback (d : Fn) (s : Cursor) (site : Nat) (callee : Schema.Func)
    (actual : List Term) (dst : Option Nat) (i : Nat) : Option Cursor := do
  let (t,result) ← match dst with
    | none => some (s,none)
    | some j => do
      let (t,r) := s.bind ("cr" ++ toString site) (← d.layout j) none true
      pure (t,some r)
  let (t,written) := t.bind ("cw" ++ toString site ++ "_0") (← d.layout i) none true
  let t ← match (← d.ty i) with
    | .Array .. => do pure (t.assume (equal (size written) (size (← s.current i))))
    | .Struct _ => some t
    | _ => none
  let u ← callee.ensures.foldlM (fun (b : Cursor) c => do
    return b.assume (← spec (fun j => actual[j]?) result 32 c.prop)) t
  let (u,_) ← u.define d i (some written) false true
  match dst with
  | some j => return (← u.define d j result false).1
  | none => return u

def invoke (d : Fn) (s : Cursor) (site : Nat) (dst : Option Nat)
    (id : Nat) (args : List Schema.Arg) : Option Work := do
  let callee ← d.p.fns[id]?
  guard (callee.params.length == args.length)
  let actual ← args.mapM (argument d s)
  let sep ← disjoint s args
  let claims := sep.zipIdx.map fun (x,i) => d.goal s site "disjoint" (i+1) x
  let req ← preconditions d s site callee actual
  let mutables : List Schema.Place := args.filterMap fun a => match a with | .Mut q => some q | _ => none
  let endState ← match mutables with
    | [⟨i,[]⟩] => writeback d s site callee actual dst i
    | _ => some s
  return (claims ++ req,endState)

def letValue (d : Fn) (s : Cursor) (site i : Nat) (rv : Schema.Rvalue) : Option Work := do
  let (term,overflow) ← match rv with
    | .Use arg => do pure (← s.term arg,false)
    | .Load q => do pure (← s.read d q,false)
    | .Binary .Gt a b => do pure (boolOf (gt (← s.term a) (← s.term b)),false)
    | .Binary .Add a b => do pure (add (← s.term a) (← s.term b),true)
    | .Binary .Sub a b => do pure (sub (← s.term a) (← s.term b),true)
    | _ => none
  let claims ← if overflow then do
      let valid ← (← d.layout i).valid 0 term
      pure [d.goal s site "overflow" 1 valid]
    else pure []
  return (claims,(← s.define d i (some term)).1)

def step (d : Fn) (s : Cursor) (x : Schema.Stmt) : Option Work := do
  match x.kind with
  | .BoundsCheck i arg q => bounds d s x.site i arg q
  | .RangeCheck q a b i j => interval d s x.site q a b i j
  | .Let i rv => letValue d s x.site i rv
  | .Assign q y => return ([],← s.replace d q (← s.term y))
  | .Call dst (.Fn i) args [] => invoke d s x.site dst i args
  | .Return none =>
    guard d.f.ensures.isEmpty
    return ([],s)
  | .Return (some arg) =>
    let returned ← s.term arg
    let claims ← d.f.ensures.zipIdx.mapM fun (c,i) => do
      let body ← spec s.current (some returned) 32 c.prop
      return d.goal s x.site "postcondition" (i+1) body
    return (claims,s)
  | _ => none

def straight (d : Fn) (start : Cursor) (ss : List Schema.Stmt) : Option Work :=
  ss.foldlM (fun (acc : Work) x => do
    let (items,t) ← step d acc.2 x
    return (acc.1 ++ items,t)) ([],start)

theorem boundAt {d : Fn} {s t : Cursor} {site i : Nat} {arg : Schema.Operand}
    {q : Schema.Place} {goals : List Goal}
    (ok : bounds d s site i arg q = some (goals,t)) :
    ∃ base index, s.read d q = some base ∧ s.term arg = some index ∧
      goals = [d.goal s site "bounds" 1 (lt index (size base)) (selector d s q base)] := by
  simp only [bounds,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,a,_,b,_,_,h,_⟩ := ok
  exact ⟨_,_,a,b,h.symm⟩

#print axioms boundAt
end Makoto.S1.Counter.Goals
